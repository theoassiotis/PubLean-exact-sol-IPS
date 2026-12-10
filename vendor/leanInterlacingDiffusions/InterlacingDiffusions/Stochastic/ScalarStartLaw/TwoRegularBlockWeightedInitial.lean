module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockSignClosedTerminal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedDensityBackward
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualUnequalWeightedIntertwiningMeasure

/-! Initial-fibre projection for the actual two-wall unequal determinant.
The finite-interval calculus includes both physical reflecting endpoints. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u)

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "p" => F.reflectedLebesgueDensity hlu hNull Lb hb R
local notation "Q" => F.reflectedClosedRealCDF hlu
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)
local notation "phat" => actualLifetimeRegularDensity G Rd hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c 1

private theorem twoRegular_initialIntervals {a₀ a₁ : ℝ} (ha₀ : a₀ ∈ J) (ha₁ : a₁ ∈ J) :
    Icc a₀ a₁ ⊆ J ∧ Ioo a₀ a₁ ⊆ I :=
  ⟨Icc_subset_Icc ha₀.1 ha₁.2, Ioo_subset_Ioo ha₀.1 ha₁.2⟩

private theorem reflectedLebesgueDensity_start_deriv_integrableOn_Icc
    {t : ℝ≥0} (ht : 0 < t) (xp : I) {a₀ a₁ : ℝ}
    (hClosed : Icc a₀ a₁ ⊆ J) (hOpen : Ioo a₀ a₁ ⊆ I) :
    IntegrableOn (deriv (fun z => p t z xp.val)) (Icc a₀ a₁) volume := by
  obtain ⟨K,_,_⟩ := F.exists_reflectedLebesgueDensity_even_jointC12 hlu hNull Lb hb R
  let g (z : ℝ) := (K.jets xp).space (t : ℝ) z 1
  let e (z : ℝ) : ℝ × ℝ := (t,z)
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hEven : J ⊆ Ioo (2*l-u) (2*u-l) := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hIn (z : ℝ) (hz : z ∈ Icc a₀ a₁) :
      e z ∈ Ioi (0 : ℝ) ×ˢ Ioo (2*l-u) (2*u-l) :=
    ⟨NNReal.coe_pos.mpr ht,hEven (hClosed hz)⟩
  have hG : ContinuousOn g (Icc a₀ a₁) :=
    ((K.jets xp).continuous_space.comp he.continuousOn hIn).clm_apply continuousOn_const
  have hAe : ∀ᵐ z ∂(volume : Measure ℝ).restrict (Icc a₀ a₁), z ∈ Ioo a₀ a₁ := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := a₀) (b := a₁))]
    exact ae_restrict_mem measurableSet_Ioo
  refine (hG.integrableOn_compact isCompact_Icc).congr_fun_ae ?_
  filter_upwards [hAe] with z hz
  have hzI := hOpen hz
  have hDeriv := ((K.jets xp).hasFDerivAt_space (t : ℝ) z
    (hIn z (Ioo_subset_Icc_self hz))).hasDerivAt
  have hActual : HasDerivAt (fun z => p t z xp.val) (g z) z := by
    refine hDeriv.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hzI] with v hv
    simpa only [Real.toNNReal_coe] using
      (twoWallNeumannEven_eq_of_mem (fun r w => p r.toNNReal w xp.val)
        (t := (t : ℝ)) (Ioo_subset_Icc_self hv)).symm
  exact hActual.deriv.symm

/-- The finite-interval source primitive data, allowing either physical
reflector as an endpoint of a fibre interval. -/
private theorem actualTwoRegularProjectionLocalData {nx ny : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (xp : Fin nx → ℝ) (yp L U : Fin ny → ℝ)
    (hxp : ∀ j, xp j ∈ I) (hyp : ∀ j, yp j ∈ I)
    (horder : ∀ i, L i ≤ U i)
    (hClosed : ∀ i, Icc (L i) (U i) ⊆ J) (hOpen : ∀ i, Ioo (L i) (U i) ⊆ I) :
    DiffusionProjectionLocalData (p t) (Q t) (phat t) mhat xp yp L U where
  ordered := horder
  speed_ne_zero _ z _ := (scalarScaleDensity_pos a b c one_pos z).ne'
  p_cont i j := by
    let g (z : ℝ) : ℝ × ℝ × ℝ := (t,z,xp j)
    have hg : Continuous g := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    simpa only [g,Function.comp_def,Real.toNNReal_coe] using
      (F.reflectedLebesgueDensity_continuousOn_positive hlu hNull Lb hb R).comp hg.continuousOn
        (s := Icc (L i) (U i)) (fun _ _ => ⟨NNReal.coe_pos.mpr ht,mem_univ _,hxp j⟩)
  p_diff i j z hz := (F.reflectedLebesgueDensity_start_hasDerivAt hlu hNull Lb hb R G hc hkhat ht
    ⟨z,hOpen i hz⟩ ⟨xp j,hxp j⟩).differentiableAt
  p_deriv_integrable i j := F.reflectedLebesgueDensity_start_deriv_integrableOn_Icc
    hlu hNull Lb hb R ht ⟨xp j,hxp j⟩ (hClosed i) (hOpen i)
  F_cont _ j := ((F.continuous_reflectedRealCDF hlu hNull Lb hb ht (yp j)).comp
    (continuous_projIcc : Continuous (projIcc l u hlu.le))).continuousOn
  F_deriv i j z hz := F.reflectedClosedRealCDF_start_hasDerivAt hlu G hNull hc hkhat ht
    ⟨z,hOpen i hz⟩ ⟨yp j,hyp j⟩
  reverse_integrable _ j :=
    (((actualLifetimeRegularDensity_properties G Rd hNull hc hkhat ht).1 ⟨yp j,hyp j⟩).1).integrableOn
  speed_symm i j z hz := by
    by_cases hZ : z ∈ I
    · simpa only [mul_comm] using twoRegular_dualDensity_source_speed_symmetry hNull G hc ht
        ⟨z,hZ⟩ ⟨yp j,hyp j⟩
    · simp [actualLifetimeRegularDensity, lifetimeHalfTimeLebesgueDensity, scalarSpeedWeight,
        halfTimeRieszDensity, actualLifetimeRieszRow, hZ]

/-- Equation (25) for the actual two-wall unequal determinant, including
initial upper configurations at the physical reflectors. -/
theorem integral_actualTwoRegular_weighted_unequalDensity {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (x xp : Fin (n + 1) → ℝ) (yp : Fin n → ℝ)
    (hx : ∀ i, x i ∈ J) (hxp : ∀ j, xp j ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hOrder : Monotone x) :
    let d := fun y : Fin n → ℝ => (∏ i, mhat (y i)) *
      BlockFormula.unequalDensity (p t) (Q t) (phat t) mhat x xp y yp
    IntegrableOn d (fibre x) volume ∧
      (∫ y in fibre x, d y) = (∏ j, mhat (yp j)) * determinantKernel (p t) x xp := by
  have hIntervals (i : Fin n) := twoRegular_initialIntervals (hx i.castSucc) (hx i.succ)
  let h := F.actualTwoRegularProjectionLocalData hlu hNull Lb hb R G hc ht xp yp
    (lower x) (upper x) hxp hyp (fun i => hOrder i.castSucc_lt_succ.le)
    (fun i => (hIntervals i).1) (fun i => (hIntervals i).2)
  refine ⟨?_, BlockFormula.integral_weighted_unequalDensity (p t) (Q t) (phat t) mhat x xp yp h⟩
  simpa only [fibre, BlockFormula.unequalDensity_eq_diffusionBlockDensity] using
    integrableOn_weighted_diffusionBlockDensity_rectangle
      (fun i j => if i.val ≤ j.val then 1 else 0) (p t) (Q t) (phat t) mhat
      x xp yp (lower x) (upper x) h.integrable_lowerRows

/-- Lebesgue-almost every point of a physical initial fibre has strict
lower ordering and is strictly inside both physical endpoints. -/
theorem ae_strictInterior_twoRegular_fibre {n : ℕ} (x : Fin (n+1) → ℝ)
    (hx : ∀ i, x i ∈ J) (hOrder : Monotone x) :
    ∀ᵐ y ∂((volume : Measure (Fin n → ℝ)).restrict (fibre x)), y ∈ interiorStrictChamber I n := by
  rw [Measure.restrict_congr_set (strictFibre_ae_eq_fibre x).symm]
  filter_upwards [ae_restrict_mem (measurableSet_strictFibre x)] with y hy
  exact ⟨strictMono_of_mem_strictFibre hOrder hy,fun i =>
    (twoRegular_initialIntervals (hx i.castSucc) (hx i.succ)).2 (hy i)⟩

/-- Equation (27) for the actual two-wall unequal density. Integrability
and strict positivity of both true speed-weighted normalizers are explicit. -/
theorem integral_actualTwoRegular_normalized_unequalDensity {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (lambda : ℝ) (hhat : (Fin n → ℝ) → ℝ)
    (x xp : Fin (n + 1) → ℝ) (yp : Fin n → ℝ)
    (hx : ∀ i, x i ∈ J) (hxp : ∀ j, xp j ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hOrder : Monotone x) (hPos : ∀ y ∈ interiorStrictChamber I n, 0 < hhat y)
    (hHx : IntegrableOn (fun y : Fin n → ℝ => (∏ i, mhat (y i)) * hhat y) (fibre x) volume ∧
      0 < diffusionProjectionNormalizer mhat hhat x)
    (hHxp : IntegrableOn (fun y : Fin n → ℝ => (∏ i, mhat (y i)) * hhat y) (fibre xp) volume ∧
      0 < diffusionProjectionNormalizer mhat hhat xp) :
    let rate := Real.exp (-lambda * (t : ℝ))
    let H := diffusionProjectionNormalizer mhat hhat
    let q := fun y => BlockFormula.unequalDensity (p t) (Q t) (phat t) mhat x xp y yp
    let d := fun y => (((∏ i, mhat (y i)) * hhat y) / H x) *
      ((rate * hhat yp / hhat y) * q y)
    IntegrableOn d (fibre x) volume ∧ (∫ y in fibre x, d y) =
      ((rate * H xp / H x) * determinantKernel (p t) x xp) *
        (((∏ j, mhat (yp j)) * hhat yp) / H xp) := by
  have hIntervals (i : Fin n) := twoRegular_initialIntervals (hx i.castSucc) (hx i.succ)
  let h := F.actualTwoRegularProjectionLocalData hlu hNull Lb hb R G hc ht xp yp
    (lower x) (upper x) hxp hyp (fun i => hOrder i.castSucc_lt_succ.le)
    (fun i => (hIntervals i).1) (fun i => (hIntervals i).2)
  have hh := (ae_strictInterior_twoRegular_fibre x hx hOrder).mono (fun y hy => (hPos y hy).ne')
  exact BlockFormula.integral_normalized_weighted_unequalDensity (p t) (Q t) (phat t) mhat
    hhat (Real.exp (-lambda * (t : ℝ))) x xp yp h hh hHx hHxp

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
