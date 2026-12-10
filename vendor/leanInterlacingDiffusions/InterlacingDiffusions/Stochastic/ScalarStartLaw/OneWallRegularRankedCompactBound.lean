module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRankedCompactAction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularTerminalMarginal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerRankedCompactBound

/-! Compact terminal-test bounds for the actual continued one-wall block density. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option quotPrecheck false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory CompactlySupported
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (u v : I)

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "mhat" => scalarScaleDensity a b c k

theorem actualRankedRegularBlockTest_eq_ranked_integral {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {K : Set (Fin m → ℝ)}
    (hK : IsCompact K)
    (f : (Fin m → ℝ) → ℝ) (hfK : tsupport f ⊆ K)
    (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) :
    let S := fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
    F.actualRankedRegularBlockTest G R D hNull hc hk L hb hρ hNoise u v r (K := K) f t w =
      ∫ z in weakChamber m, f z * diffusionBlockDensity S (p t.toNNReal u v)
        (F.absorbedRealCDF t.toNNReal) (phat t.toNNReal) mhat
        (fun i => w (.inl i)) (fun i => z (r.symm (.inl i)))
        (fun j => w (.inr j)) (fun j => z (r.symm (.inr j)))
        ∂Measure.pi (fun _ : Fin m => (volume : Measure ℝ)) := by
  let μ := (Measure.pi (fun _ : Fin m => (volume : Measure ℝ))).restrict (weakChamber m)
  let S := fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
  let g (z : Fin m → ℝ) := f z * diffusionBlockDensity S (p t.toNNReal u v)
    (F.absorbedRealCDF t.toNNReal) (phat t.toNNReal) mhat
    (fun i => w (.inl i)) (fun i => z (r.symm (.inl i)))
    (fun j => w (.inr j)) (fun j => z (r.symm (.inr j)))
  change (∫ z : K, g z.val ∂μ.comap Subtype.val) = ∫ z, g z ∂μ
  rw [integral_subtype_comap hK.measurableSet]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hf0 : f z = 0 := Function.notMem_support.mp
    (fun h => hz (hfK (subset_tsupport f h)))
  simp [g,hf0]

/-- The existing compact actual test is the integral of the literal
pair-variable density against the merged-rank test. -/
theorem actualRankedRegularBlockTest_eq_pair_integral {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {K : Set (Fin m → ℝ)}
    (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
    (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ)))
    (hWeak : ∀ z, z ∈ weakChamber m ↔ rankedTerminalPairEquiv r z ∈ weak)
    (hY : ∀ w ∈ weak, Monotone w.2)
    (f : (Fin m → ℝ) → ℝ) (hfK : tsupport f ⊆ K)
    (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) :
    let S := fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
    F.actualRankedRegularBlockTest G R D hNull hc hk L hb hρ hNoise u v r (K := K) f t w =
      ∫ z, diffusionBlockDensity S (p t.toNNReal u v) (F.absorbedRealCDF t.toNNReal)
        (phat t.toNNReal) mhat (fun i => w (.inl i)) z.1 (fun j => w (.inr j)) z.2 *
        f ((rankedTerminalPairEquiv r).symm z) ∂terminalInterlacingVolume weak I := by
  rw [F.actualRankedRegularBlockTest_eq_ranked_integral G R D hNull hc hk L hb hρ hNoise u v r hK f hfK]
  let e := rankedTerminalPairEquiv r
  let μ := Measure.pi (fun _ : Fin m => (volume : Measure ℝ))
  let S := fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
  let d (z : (Fin nx → ℝ) × (Fin ny → ℝ)) :=
    diffusionBlockDensity S (p t.toNNReal u v) (F.absorbedRealCDF t.toNNReal)
      (phat t.toNNReal) mhat (fun i => w (.inl i)) z.1 (fun j => w (.inr j)) z.2
  let g (z : Fin m → ℝ) := f z * d (e z)
  have hEq : (fun z => f z * diffusionBlockDensity S (p t.toNNReal u v)
      (F.absorbedRealCDF t.toNNReal) (phat t.toNNReal) mhat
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
theorem norm_actualRankedRegularBlockTest_le_of_submass {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {K : Set (Fin m → ℝ)}
    (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
    (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ)))
    (hWeak : ∀ z, z ∈ weakChamber m ↔ rankedTerminalPairEquiv r z ∈ weak)
    (hY : ∀ w ∈ weak, Monotone w.2)
    (f : C_c((Fin m → ℝ), ℝ)) (hfK : tsupport f ⊆ K)
    (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) :
    let S := fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
    let μ := terminalInterlacingVolume weak I
    let d := fun z : (Fin nx → ℝ) × (Fin ny → ℝ) =>
      diffusionBlockDensity S (p t.toNNReal u v) (F.absorbedRealCDF t.toNNReal)
        (phat t.toNNReal) mhat (fun i => w (.inl i)) z.1 (fun j => w (.inr j)) z.2
    Integrable d μ → (∀ᵐ z ∂μ, 0 ≤ d z) → (∫ z, d z ∂μ) ≤ 1 →
    ‖F.actualRankedRegularBlockTest G R D hNull hc hk L hb hρ hNoise u v r (K := K) f t w‖ ≤
      ‖f.toBoundedContinuousFunction‖ := by
  intro S μ d hd hn hm
  rw [F.actualRankedRegularBlockTest_eq_pair_integral G R D hNull hc hk L hb hρ hNoise u v r hK hKI
    weak hWeak hY f hfK t w]
  let e := rankedTerminalPairEquiv r
  have hMeas : Measurable (fun z => f (e.symm z)) := f.continuous.measurable.comp e.symm.measurable
  exact (integrable_mul_and_norm_integral_le_of_terminal_submass μ d hd hn hm
    (fun z => f (e.symm z)) hMeas.aestronglyMeasurable (norm_nonneg f.toBoundedContinuousFunction)
    (Eventually.of_forall fun z => f.toBoundedContinuousFunction.norm_coe_le_norm (e.symm z))).2.2

/-- The literal unequal compact action has the supremum-norm bound,
with the source terminal fibre sign retained explicitly. -/
theorem norm_actualRankedRegularUnequalBlockTest_le_of_fibre_nonneg {n : ℕ}
    (q₀ : I) (huv : u.val < v.val)
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤)
    {K : Set (Fin (2*n+1) → ℝ)} (hK : IsCompact K)
    (hKI : K ⊆ scalarInteriorProduct I (2*n+1))
    (f : C_c((Fin (2*n+1) → ℝ), ℝ)) (hfK : tsupport f ⊆ K)
    {t : ℝ} (ht : 0 < t) (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ j, y j ∈ I)
    (hStart : unequalInterlaces x y)
    (hFibreSign : ∀ z ∈ interiorStrictChamber I n,
      ∀ᵐ xp ∂((Measure.pi (fun _ : Fin (n+1) => volume.restrict I)).restrict (inverseFibre z)),
        0 ≤ BlockFormula.unequalDensity (p t.toNNReal u v) (F.absorbedRealCDF t.toNNReal)
          (phat t.toNNReal) mhat x xp y z) :
    ‖F.actualRankedRegularBlockTest G R D hNull hc hk L hb hρ hNoise u v
      (unequalFlowRankEquiv n) (K := K) f t (Sum.elim x y)‖ ≤
      ‖f.toBoundedContinuousFunction‖ := by
  obtain ⟨_,hInt,hNonneg,_,hMass⟩ :=
    F.actualOneWallUnequalDensity_terminal_marginal_of_nonneg G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hSigma (Real.toNNReal_pos.mpr ht) x y hx hy hStart hFibreSign
  apply F.norm_actualRankedRegularBlockTest_le_of_submass G R D hNull hc hk L hb hρ hNoise
    u v (unequalFlowRankEquiv n) hK hKI {z | unequalInterlaces z.1 z.2}
    mem_weakChamber_iff_rankedTerminalUnequal (fun _ hz => monotone_unequalInterlaces_Y hz)
    f hfK t (Sum.elim x y)
  all_goals
    simp only [Sum.elim_inl,Sum.elim_inr,unequalFlowRankEquiv_symm_val,
      unequalFlowRankShift_upperRight]
    simp only [BlockFormula.unequalDensity_eq_diffusionBlockDensity] at hInt hNonneg hMass
  · exact hInt
  · exact hNonneg
  · exact hMass

section UpperWall
variable {Wu : ScalarOneWallExhaustion I false wall}
  (Fu : OneWallLifetimeKernelFamily a b Wu hB ℱ hBa hind)

/-- The upper reflecting wall equal-rank action has the same bound,
under its literal source fibre sign. -/
theorem norm_actualRankedRegularUpperEqualBlockTest_le_of_fibre_nonneg {n : ℕ}
    (q₀ : I) (huv : u.val < v.val)
    (hEnd : scalarFellerLowerSigma a b I c k q₀ = ⊤ ∨ scalarFellerLowerN a b I c k q₀ = ⊤)
    {K : Set (Fin (2*n) → ℝ)} (hK : IsCompact K)
    (hKI : K ⊆ scalarInteriorProduct I (2*n))
    (f : C_c((Fin (2*n) → ℝ), ℝ)) (hfK : tsupport f ⊆ K)
    {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ j, y j ∈ I)
    (hStart : equalInterlaces x y)
    (hFibreSign : ∀ z ∈ interiorStrictChamber I n,
      ∀ᵐ xp ∂((Measure.pi (fun _ : Fin n => volume.restrict I)).restrict (equalInverseFibre z)),
        0 ≤ BlockFormula.equalDensity
          (Fu.averagedDensity G hNull R D L hb hρ hNoise hc hk t.toNNReal u v)
          (Fu.absorbedRealCDF t.toNNReal) (phat t.toNNReal) mhat x xp y z) :
    ‖Fu.actualRankedRegularBlockTest G R D hNull hc hk L hb hρ hNoise u v
      (equalFlowRankEquiv n) (K := K) f t (Sum.elim x y)‖ ≤
      ‖f.toBoundedContinuousFunction‖ := by
  obtain ⟨_,hInt,hNonneg,_,hMass⟩ :=
    Fu.actualUpperWallEqualDensity_terminal_marginal_of_nonneg G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd (Real.toNNReal_pos.mpr ht) x y hx hy hStart hFibreSign
  apply Fu.norm_actualRankedRegularBlockTest_le_of_submass G R D hNull hc hk L hb hρ hNoise
    u v (equalFlowRankEquiv n) hK hKI {z | equalInterlaces z.1 z.2}
    mem_weakChamber_iff_rankedTerminalEqual (fun _ hz => monotone_equalInterlaces_Y hz)
    f hfK t (Sum.elim x y)
  all_goals
    simp only [Sum.elim_inl,Sum.elim_inr,equalFlowRankEquiv_symm_val,
      equalFlowRankShift_upperRight]
    simp only [BlockFormula.equalDensity_eq_diffusionBlockDensity] at hInt hNonneg hMass
  · exact hInt
  · exact hNonneg
  · exact hMass

end UpperWall

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
