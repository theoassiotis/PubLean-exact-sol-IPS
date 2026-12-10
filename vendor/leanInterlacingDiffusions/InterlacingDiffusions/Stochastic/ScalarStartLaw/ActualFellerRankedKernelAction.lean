module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerKernelProjection
public import InterlacingDiffusions.Kernel.RankedLiveCompactMeasureExt

/-! The actual forward action of a positive-time source kernel on a
physical compact test is the implemented block test. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory CompactlySupported
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

set_option quotPrecheck false
local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd
local notation "mhat" => scalarScaleDensity a b c k

theorem integral_ranked_actualFellerBlockKernel_eq_test
    {nx ny m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny)
    (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))) (hw : IsClosed weak)
    (hW : ∀ z, z ∈ weakChamber m ↔ rankedTerminalPairEquiv r z ∈ weak)
    (hY : ∀ z ∈ weak, Monotone z.2)
    {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    {K : Set (Fin m → ℝ)} (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
    (f : C_c((Fin m → ℝ), ℝ)) (hfK : tsupport f ⊆ K)
    {t : ℝ} (ht : 0 < t) (z : interlacingLiveSet weak I I) :
    let rank (i : Fin nx) (j : Fin ny) :=
      flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
    let q (u : (Fin nx → ℝ) × (Fin ny → ℝ)) := diffusionBlockDensity rank
      (p t.toNNReal) (F.absorbedRealCDF t.toNNReal) (phat t.toNNReal) mhat z.val.1 u.1 z.val.2 u.2
    Integrable q (terminalInterlacingVolume weak I) →
    (∀ᵐ u ∂terminalInterlacingVolume weak I, 0 ≤ q u) →
    (∫ u, rankedLiveCompactFunction r f u
      ∂actualFellerBlockKernel F G R hNull hc hk weak rank hw t.toNNReal z) =
    actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f t 0 (Sum.elim z.val.1 z.val.2) := by
  intro rank q hInt hPos
  rw [actualFellerBlockKernel_apply F G R hNull hc hk weak rank hw hv hl hu (Real.toNNReal_pos.mpr ht) z]
  have hL := integral_rankedLiveCompactFunction_withDensity_eq_terminal r hw R.isOpen q hInt hPos f
  have hR := actualRankedCompactFellerBlockTest_eq_pair_integral F G R hNull hc hk r hK hKI
    weak hW hY f hfK t 0 (Sum.elim z.val.1 z.val.2)
  exact hL.trans (by simpa only [q,rank,sub_zero,Sum.elim_inl,Sum.elim_inr] using hR.symm)


theorem integral_ranked_actualUnequalFellerBlockKernel_eq_test {n : ℕ}
    {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerSigma a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    {K : Set (Fin (2*n+1) → ℝ)} (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I (2*n+1))
    (f : C_c((Fin (2*n+1) → ℝ), ℝ)) (hfK : tsupport f ⊆ K)
    {t : ℝ} (ht : 0 < t) (z : interlacingLiveSet {z | unequalInterlaces z.1 z.2} I I) :
    (∫ u, rankedLiveCompactFunction (unequalFlowRankEquiv n) f u
      ∂actualUnequalFellerBlockKernel F G R hNull hc hk t.toNNReal z) =
    actualRankedCompactFellerBlockTest F G R hNull hc hk
      (unequalFlowRankEquiv n) hKI f t 0 (Sum.elim z.val.1 z.val.2) := by
  obtain ⟨_,hInt,hPos,_,_⟩ := actual_absorbedUnequalDensity_terminal_marginal_of_nonregularBC
    F G R hNull hc hk hv hl hu (Real.toNNReal_pos.mpr ht) z.val.1 z.val.2
    z.property.2.2.1 z.property.2.2.2 z.property.1
  have h := integral_ranked_actualFellerBlockKernel_eq_test F G R hNull hc hk
    (unequalFlowRankEquiv n) {z | unequalInterlaces z.1 z.2} (isClosed_unequalInterlacing n)
    mem_weakChamber_iff_rankedTerminalUnequal (fun _ h => monotone_unequalInterlaces_Y h)
    hv (Or.inl hl) hu hK hKI f hfK ht z
  simp only [unequalFlowRankEquiv_symm_val,unequalFlowRankShift_upperRight] at h
  rw [actualUnequalFellerBlockKernel]
  apply h
  · simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity] using hInt
  · simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity] using hPos

theorem integral_ranked_actualEqualFellerBlockKernel_eq_test {n : ℕ}
    {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerN a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    {K : Set (Fin (2*n) → ℝ)} (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I (2*n))
    (f : C_c((Fin (2*n) → ℝ), ℝ)) (hfK : tsupport f ⊆ K)
    {t : ℝ} (ht : 0 < t) (z : interlacingLiveSet {z | equalInterlaces z.1 z.2} I I) :
    (∫ u, rankedLiveCompactFunction (equalFlowRankEquiv n) f u
      ∂actualEqualFellerBlockKernel F G R hNull hc hk t.toNNReal z) =
    actualRankedCompactFellerBlockTest F G R hNull hc hk
      (equalFlowRankEquiv n) hKI f t 0 (Sum.elim z.val.1 z.val.2) := by
  obtain ⟨_,hInt,hPos,_,_⟩ := actual_absorbedEqualDensity_terminal_marginal_of_nonregularBC
    F G R hNull hc hk hv hl hu (Real.toNNReal_pos.mpr ht) z.val.1 z.val.2
    z.property.2.2.1 z.property.2.2.2 z.property.1
  have h := integral_ranked_actualFellerBlockKernel_eq_test F G R hNull hc hk
    (equalFlowRankEquiv n) {z | equalInterlaces z.1 z.2} (isClosed_equalInterlacing n)
    mem_weakChamber_iff_rankedTerminalEqual (fun _ h => monotone_equalInterlaces_Y h)
    hv (Or.inr hl) hu hK hKI f hfK ht z
  simp only [equalFlowRankEquiv_symm_val,equalFlowRankShift_upperRight] at h
  rw [actualEqualFellerBlockKernel]
  apply h
  · simpa only [BlockFormula.equalDensity_eq_diffusionBlockDensity] using hInt
  · simpa only [BlockFormula.equalDensity_eq_diffusionBlockDensity] using hPos

end InterlacingDiffusions.Stochastic.ScalarStartLaw
