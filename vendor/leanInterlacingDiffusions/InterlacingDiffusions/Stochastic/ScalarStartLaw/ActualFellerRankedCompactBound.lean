module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerRankedCompactTest
public import InterlacingDiffusions.Kernel.TerminalDensityTestBounds

/-! The uniform compact terminal-test bound from the actual determinant
submass and the exact rank-to-pair volume equivalence. -/

@[expose] public section
noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped CompactlySupported ENNReal NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k

/-- The existing compact actual test is the integral of the literal
pair-variable density against the merged-rank test. -/
theorem actualRankedCompactFellerBlockTest_eq_pair_integral {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {K : Set (Fin m → ℝ)}
    (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
    (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ)))
    (hWeak : ∀ z, z ∈ weakChamber m ↔ rankedTerminalPairEquiv r z ∈ weak)
    (hY : ∀ w ∈ weak, Monotone w.2)
    (f : (Fin m → ℝ) → ℝ) (hfK : tsupport f ⊆ K)
    (θ s : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) :
    let S := fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
    actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f θ s w =
      ∫ z, diffusionBlockDensity S (p (θ-s).toNNReal) (F.absorbedRealCDF (θ-s).toNNReal)
        (phat (θ-s).toNNReal) mhat (fun i => w (.inl i)) z.1 (fun j => w (.inr j)) z.2 *
        f ((rankedTerminalPairEquiv r).symm z) ∂terminalInterlacingVolume weak I := by
  rw [actualRankedCompactFellerBlockTest_eq_ranked_integral F G R hNull hc hk r hK hKI f hfK]
  let e := rankedTerminalPairEquiv r
  let μ := Measure.pi (fun _ : Fin m => (volume : Measure ℝ))
  let S := fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
  let d (z : (Fin nx → ℝ) × (Fin ny → ℝ)) :=
    diffusionBlockDensity S (p (θ-s).toNNReal) (F.absorbedRealCDF (θ-s).toNNReal)
      (phat (θ-s).toNNReal) mhat (fun i => w (.inl i)) z.1 (fun j => w (.inr j)) z.2
  let g (z : Fin m → ℝ) := f z * d (e z)
  have hEq : (fun z => f z * diffusionBlockDensity S (p (θ-s).toNNReal)
      (F.absorbedRealCDF (θ-s).toNNReal) (phat (θ-s).toNNReal) mhat
      (fun i => w (.inl i)) (fun i => z (r.symm (.inl i)))
      (fun j => w (.inr j)) (fun j => z (r.symm (.inr j)))) = g := by
    funext z
    dsimp only [g, d]
    rw [show (e z).1 = fun i => z (r.symm (.inl i)) by
      funext i
      exact rankedTerminalPairEquiv_fst_apply r z i,
      show (e z).2 = fun i => z (r.symm (.inr i)) by
        funext i
        exact rankedTerminalPairEquiv_snd_apply r z i]
  rw [hEq]
  change (∫ z, g z ∂μ.restrict (weakChamber m)) =
    ∫ z, d z * f (e.symm z) ∂terminalInterlacingVolume weak I
  let ν := μ.restrict (weakChamber m ∩ scalarInteriorProduct I m)
  have hZero {z : Fin m → ℝ} (hz : z ∉ scalarInteriorProduct I m) : g z = 0 := by
    have hf0 : f z = 0 := Function.notMem_support.mp
      (fun hf => hz (hKI (hfK (subset_tsupport f hf))))
    simp only [g,hf0,zero_mul]
  calc
    _ = ∫ z in scalarInteriorProduct I m, g z ∂μ.restrict (weakChamber m) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ => hZero).symm
    _ = ∫ z in weakChamber m ∩ scalarInteriorProduct I m, g z ∂μ := by
      rw [Measure.restrict_restrict (measurableSet_scalarInteriorProduct R.isOpen.measurableSet m),
        inter_comm]
    _ = ∫ z, d (e z) * f (e.symm (e z)) ∂ν := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      simp [g,mul_comm]
    _ = ∫ z, d z * f (e.symm z) ∂ν.map e :=
      (integral_map_equiv (μ := ν) e (fun z => d z * f (e.symm z))).symm
    _ = _ := by
      rw [show ν.map e = terminalInterlacingVolume weak I from
        map_rankedTerminalPairEquiv_restrict_terminalVolume r I weak hWeak hY]

/-- A uniform positive-time bound for the compact actual test. The bound
is just the supremum norm of the signed test. -/
theorem norm_actualRankedCompactFellerBlockTest_le_of_submass {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {K : Set (Fin m → ℝ)}
    (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
    (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ)))
    (hWeak : ∀ z, z ∈ weakChamber m ↔ rankedTerminalPairEquiv r z ∈ weak)
    (hY : ∀ w ∈ weak, Monotone w.2)
    (f : C_c((Fin m → ℝ), ℝ)) (hfK : tsupport f ⊆ K)
    (θ s : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) :
    let S := fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
    let μ := terminalInterlacingVolume weak I
    let d := fun z : (Fin nx → ℝ) × (Fin ny → ℝ) =>
      diffusionBlockDensity S (p (θ-s).toNNReal) (F.absorbedRealCDF (θ-s).toNNReal)
        (phat (θ-s).toNNReal) mhat (fun i => w (.inl i)) z.1 (fun j => w (.inr j)) z.2
    Integrable d μ → (∀ᵐ z ∂μ, 0 ≤ d z) → (∫ z, d z ∂μ) ≤ 1 →
    ‖actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f θ s w‖ ≤
      ‖f.toBoundedContinuousFunction‖ := by
  intro S μ d hd hn hm
  rw [actualRankedCompactFellerBlockTest_eq_pair_integral F G R hNull hc hk r hK hKI
    weak hWeak hY f hfK θ s w]
  let e := rankedTerminalPairEquiv r
  have hMeas : Measurable (fun z => f (e.symm z)) := f.continuous.measurable.comp e.symm.measurable
  exact (integrable_mul_and_norm_integral_le_of_terminal_submass μ d hd hn hm
    (fun z => f (e.symm z)) hMeas.aestronglyMeasurable (norm_nonneg f.toBoundedContinuousFunction)
    (Eventually.of_forall fun z => f.toBoundedContinuousFunction.norm_coe_le_norm (e.symm z))).2.2

end InterlacingDiffusions.Stochastic.ScalarStartLaw
