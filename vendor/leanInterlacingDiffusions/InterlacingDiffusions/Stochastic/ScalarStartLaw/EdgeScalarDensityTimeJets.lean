module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarTimeDerivatives
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityTime

/-! The exact higher time derivatives of the actual scalar density at a
positive anchor. The fixed Riesz rows leave only the genuine norm
derivative of the speed-L² semigroup to differentiate. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology InnerProductSpace

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)

local notation "H" => Lp ℂ 2 (scalarSpeedMeasure a b I anchor scale)
local notation "T" => (fun t : ℝ => actualLifetimeL2Operator F R
  (fun N _ hN => hNull N hN) hanchor hscale (Real.toNNReal t))
local notation "p" => actualLifetimeRegularDensityReal F R hNull hanchor hscale
local notation "q" => actualKernelL2Riesz F R hNull hanchor hscale
local notation "m" => scalarSpeedDensity a b anchor scale

/-- Arbitrary finite time derivatives of the scalar Lebesgue density
agree at every pair of interior points with the fixed-anchor operator
formula. -/
theorem actualLifetimeRegularDensityReal_iteratedDeriv_eq_anchor
    (n : ℕ) {s : ℝ≥0} (hs : 0 < s) {t : ℝ} (hst : 2*(s : ℝ) < t) (x y : I) :
    iteratedDeriv n (fun r => p r x.val y.val) t =
      m y.val * (inner ℂ (q s x) (iteratedDeriv n T (t-2*(s : ℝ)) (q s y))).re := by
  induction n generalizing t with
  | zero =>
      simpa only [iteratedDeriv_zero] using
        actualLifetimeRegularDensityReal_eq_anchor F R hNull hanchor hscale hs hst.le x y
  | succ n ih =>
      rw [iteratedDeriv_succ]
      let L : (H →L[ℂ] H) →L[ℝ] ℝ :=
        Complex.reCLM.comp (((innerSL ℂ (q s x)).comp
          (ContinuousLinearMap.apply ℂ H (q s y))).restrictScalars ℝ)
      have hT := (actualLifetimeL2Operator_iteratedDeriv_differentiableAt F R
        (fun N _ hN => hNull N hN) hanchor hscale n (sub_pos.mpr hst)).hasDerivAt
      have hShift := hT.scomp_of_eq t ((hasDerivAt_id t).sub_const (2*(s : ℝ))) rfl
      simp only [one_smul] at hShift
      have h := ((L.hasFDerivAt (x := iteratedDeriv n T (t-2*(s : ℝ)))).comp_hasDerivAt
        t hShift).const_mul (m y.val)
      have he : iteratedDeriv n (fun r => p r x.val y.val) =ᶠ[𝓝 t]
          (fun r => m y.val * L (iteratedDeriv n T (r-2*(s : ℝ)))) := by
        filter_upwards [Ioi_mem_nhds hst] with r hr
        exact ih hr
      simpa only [iteratedDeriv_succ,L,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.apply_apply,
        innerSL_apply_apply,Complex.reCLM_apply] using (h.congr_of_eventuallyEq he).deriv

end InterlacingDiffusions.Stochastic.ScalarStartLaw
