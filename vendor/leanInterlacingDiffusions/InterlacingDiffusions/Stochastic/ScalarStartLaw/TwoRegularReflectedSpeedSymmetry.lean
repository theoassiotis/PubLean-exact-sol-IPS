module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryLifetime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryCompactReflectedEstimates

/-! The actual two-wall reflected transitions satisfy speed symmetry,
by the two Neumann resolvent conditions and uniqueness of time moments. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction Interval
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)

local notation "m" => scalarSpeedDensity a b ((l+u)/2) 1

/-- The actual scalar reflected transition action on bounded continuous
terminal tests, extended in the starting variable by the interval projection. -/
def reflectedAction (g : ℝ →ᵇ ℝ) (t x : ℝ) : ℝ :=
  ∫ y : Icc l u, g y.val ∂F.reflectedTimeLaw hlu t.toNNReal (projIcc l u hlu.le x)

private theorem reflectedAction_eq_integral (g : ℝ →ᵇ ℝ) (t x : ℝ) :
    F.reflectedAction hlu g t x =
      ∫ ω, g ((F.reflected (projIcc l u hlu.le x)).path t.toNNReal ω) ∂P := by
  let z := projIcc l u hlu.le x
  change ∫ y : Icc l u, g y.val ∂F.reflectedTimeLaw hlu t.toNNReal z = _
  rw [← integral_map_of_stronglyMeasurable continuous_subtype_val.measurable g.continuous.stronglyMeasurable,
    F.map_reflectedTimeLaw_coe hlu]
  exact integral_map_of_stronglyMeasurable
    (((F.reflected z).path_adapted t.toNNReal).mono (ℱ.le _)).measurable g.continuous.stronglyMeasurable

theorem reflectedAction_continuous_time (g : ℝ →ᵇ ℝ) (x : ℝ) :
    Continuous (fun t => F.reflectedAction hlu g t x) := by
  let Z := (F.reflected (projIcc l u hlu.le x)).path
  have hL : l - 1 < l := by linarith
  have hU : u < u + 1 := by linarith
  have hc : ∀ᵐ ω ∂P, Continuous (fun s : ℝ => g (Z s.toNNReal ω)) :=
    ((F.reflected (projIcc l u hlu.le x)).path_regular E.regular (mem_univ _) hL hlu hU
      (subset_univ _)).mono fun ω ho => g.continuous.comp (ho.1.comp continuous_real_toNNReal)
  simp_rw [F.reflectedAction_eq_integral hlu]
  rw [continuous_iff_continuousAt]
  intro t
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
    (Eventually.of_forall fun s => (g.continuous.measurable.comp
      (((F.reflected (projIcc l u hlu.le x)).path_adapted s.toNNReal).mono
        (ℱ.le _)).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => g.norm_coe_le_norm _)
    (integrable_const _) (hc.mono fun _ h => h.continuousAt)

theorem reflectedAction_norm_le (g : ℝ →ᵇ ℝ) (t x : ℝ) :
    ‖F.reflectedAction hlu g t x‖ ≤ ‖g‖ := by
  rw [F.reflectedAction_eq_integral hlu]
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := P) (Eventually.of_forall fun _ => g.norm_coe_le_norm _)

variable (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))

include hNull hb in
theorem reflectedAction_measurable (g : ℝ →ᵇ ℝ) :
    Measurable (uncurry (F.reflectedAction hlu g)) := by
  apply measurable_uncurry_of_continuous_of_measurable (F.reflectedAction_continuous_time hlu g)
  intro t
  let K := F.reflectedTimeKernel hlu hNull Lb hb t.toNNReal
  have he : StronglyMeasurable (fun x : Icc l u => ∫ y : Icc l u, g y.val ∂K x) :=
    (g.continuous.comp continuous_subtype_val).stronglyMeasurable.integral_kernel
  exact he.measurable.comp continuous_projIcc.measurable

private theorem reflectedAction_timeIntegral (g : ℝ →ᵇ ℝ) {rate x : ℝ}
    (hRate : 0 < rate) (hx : x ∈ Icc l u) :
    (∫ t, F.reflectedAction hlu g t x ∂scalarResolventTimeMeasure rate) =
      compactReflectedOccupationExpectation F.reflected rate g x := by
  let Z := (F.reflected ⟨x,hx⟩).path
  have hL : l - 1 < l := by linarith
  have hU : u < u + 1 := by linarith
  have hC := ((F.reflected ⟨x,hx⟩).path_regular E.regular (mem_univ _) hL hlu hU
    (subset_univ _)).mono fun _ h => h.1
  obtain ⟨Y,_,hYm,hYX⟩ := LinearTraceOccupation.exists_joint_measurable_continuous_modification
    Z (fun t => ((F.reflected ⟨x,hx⟩).path_adapted t).mono (ℱ.le _)) hC
  let η := scalarResolventTimeMeasure rate
  let _ : IsFiniteMeasure η := scalarResolventTimeMeasure_isFinite hRate
  have hMeas : Measurable (fun q : ℝ × Ω => g (Y q.1.toNNReal q.2)) :=
    g.continuous.measurable.comp (hYm.measurable.comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  have hi : Integrable (uncurry (fun t ω => g (Y t.toNNReal ω))) (η.prod P) :=
    (integrable_const ‖g‖).mono' hMeas.aestronglyMeasurable
      (Eventually.of_forall fun _ => g.norm_coe_le_norm _)
  calc
    _ = ∫ t, (∫ ω, g (Y t.toNNReal ω) ∂P) ∂η := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change F.reflectedAction hlu g t x = ∫ ω, g (Y t.toNNReal ω) ∂P
        rw [F.reflectedAction_eq_integral hlu,projIcc_of_mem hlu.le hx]
        exact integral_congr_ae (hYX.mono fun _ he => congrArg g (he t.toNNReal).symm)
    _ = ∫ ω, (∫ t, g (Y t.toNNReal ω) ∂η) ∂P := integral_integral_swap hi
    _ = _ := by
      rw [compactReflectedOccupationExpectation,dite_eq_left hx]
      apply integral_congr_ae
      filter_upwards [hYX] with ω hω
      simp only [ScalarCompactReflectedScaleFamily.reflectedDiscountOccupation,scalarDiscountOccupation,
        le_top,ite_true]
      rw [integral_scalarResolventTimeMeasure]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => congrArg (fun z => Real.exp (-rate*t) * g z) (hω t.toNNReal)

/-- The actual discounted reflected action has an original-coefficient
Poisson profile on the closed interval with both ordinary Neumann
conditions. The profile is twice continuously differentiable through
the physical endpoints. -/
theorem exists_reflectedAction_neumannProfile (g : ℝ →ᵇ ℝ) {rate : ℝ} (hRate : 0 < rate) :
    ∃ v : ℝ → ℝ, ContDiffOn ℝ 2 v (Ioo (l-1) (u+1)) ∧
      deriv v l = 0 ∧ deriv v u = 0 ∧
      ∀ x ∈ Icc l u,
        (∫ t, F.reflectedAction hlu g t x ∂scalarResolventTimeMeasure rate) = v x ∧
        rate * v x - scalarDiffusionGenerator a b v x = g x := by
  have hL : l - 1 < l := by linarith
  have hU : u < u + 1 := by linarith
  obtain ⟨v,hv,hEq,hvL,hvU⟩ := E.regular.exists_compact_neumann_poisson
    hL hlu hU (subset_univ _) hRate g g.continuous.continuousOn
  refine ⟨v,hv,hvL,hvU,?_⟩
  intro x hx
  refine ⟨?_,?_⟩
  · rw [F.reflectedAction_timeIntegral hlu g hRate hx,compactReflectedOccupationExpectation,dite_eq_left hx]
    exact ((F.reflected ⟨x,hx⟩).reflectedDiscountOccupation_eq_poisson E.regular
      (mem_univ _) hL hlu hU (subset_univ _) hx hRate v g hv g.continuous.continuousOn
      hEq hvL hvU).2
  · have he := hEq x hx
    unfold scalarDiffusionGenerator at he ⊢
    rwa [E.diffusion_eq hx,E.drift_eq hx] at he

private def reflectedBilinear (f g : ℝ →ᵇ ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ioc l u, m x * f x * F.reflectedAction hlu g t x

include hlu in
private theorem speedDensity_source_eq (E₀ : ScalarTwoRegularExtension a b l u) {x : ℝ}
    (hx : x ∈ Icc l u) :
    scalarSpeedDensity E₀.diffusion E₀.drift ((l+u)/2) 1 x = m x := by
  have hc : (l+u)/2 ∈ Icc l u := ⟨by linarith,by linarith⟩
  rw [scalarSpeedDensity,scalarSpeedDensity,E₀.diffusion_eq hx,E₀.scaleDensity_eq hc hx]

include hlu in
private theorem weightedTest_integrable (E₀ : ScalarTwoRegularExtension a b l u) (f : ℝ →ᵇ ℝ) :
    IntegrableOn (fun x => m x * f x) (Ioc l u) := by
  have hC := (E₀.regular.speedDensity_continuousOn (mem_univ ((l+u)/2))
    (show (0 : ℝ) < 1 by norm_num)).mul f.continuous.continuousOn
  exact (((hC.mono (subset_univ (Icc l u))).congr
    (fun x hx => by
      change m x * f x = scalarSpeedDensity E₀.diffusion E₀.drift ((l+u)/2) 1 x * f x
      rw [speedDensity_source_eq hlu E₀ hx])).integrableOn_Icc).mono_set
    Ioc_subset_Icc_self

include hNull hb in
private theorem reflectedBilinear_continuous (f g : ℝ →ᵇ ℝ) :
    Continuous (F.reflectedBilinear hlu f g) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖m x * f x‖ * ‖g‖)
  · exact Eventually.of_forall fun s => (weightedTest_integrable hlu E f).aestronglyMeasurable.mul
      (((F.reflectedAction_measurable hlu hNull Lb hb g).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  · exact Eventually.of_forall fun s => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (F.reflectedAction_norm_le hlu g s x) (norm_nonneg _)
  · exact (weightedTest_integrable hlu E f).norm.mul_const _
  · exact Eventually.of_forall fun x =>
      ((F.reflectedAction_continuous_time hlu g x).continuousAt (x := t)).const_mul (m x * f x)

include hNull hb in
private theorem reflectedBilinear_timeIntegral (f g : ℝ →ᵇ ℝ) {rate : ℝ} (hRate : 0 < rate) :
    (∫ t, F.reflectedBilinear hlu f g t ∂scalarResolventTimeMeasure rate) =
      ∫ x in l..u, m x * f x * compactReflectedOccupationExpectation F.reflected rate g x := by
  let η := scalarResolventTimeMeasure rate
  let _ : IsFiniteMeasure η := scalarResolventTimeMeasure_isFinite hRate
  let μ := volume.restrict (Ioc l u)
  have hi : Integrable (uncurry (fun x t => m x * f x * F.reflectedAction hlu g t x)) (μ.prod η) :=
    ((weightedTest_integrable hlu E f).comp_fst η).mul_bdd
      ((F.reflectedAction_measurable hlu hNull Lb hb g).comp measurable_swap).aestronglyMeasurable
      (Eventually.of_forall fun q => F.reflectedAction_norm_le hlu g q.2 q.1)
  simp only [reflectedBilinear,intervalIntegral.integral_of_le hlu.le]
  change _ = ∫ x, (m x * f x) * compactReflectedOccupationExpectation F.reflected rate g x ∂μ
  calc
    _ = ∫ x, (∫ t, (m x * f x) * F.reflectedAction hlu g t x ∂η) ∂μ :=
      (integral_integral_swap hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc l u) measurableSet_Ioc] with x hx
      rw [integral_const_mul,F.reflectedAction_timeIntegral hlu g hRate (Ioc_subset_Icc_self hx)]

include hNull hb in
/-- The actual reflecting transition at every positive time is symmetric
against the original speed density on the compact physical interval. -/
theorem reflectedAction_speed_symmetry (f g : ℝ →ᵇ ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x in l..u, m x * f x * F.reflectedAction hlu g t x) =
      ∫ x in l..u, m x * g x * F.reflectedAction hlu f t x := by
  let p := F.reflectedBilinear hlu f g
  let q := F.reflectedBilinear hlu g f
  have hpc := F.reflectedBilinear_continuous hlu hNull Lb hb f g
  have hqc := F.reflectedBilinear_continuous hlu hNull Lb hb g f
  let Cfg := (∫ x in Ioc l u, ‖m x * f x‖) * ‖g‖
  let Cgf := (∫ x in Ioc l u, ‖m x * g x‖) * ‖f‖
  have hbound (f g : ℝ →ᵇ ℝ) (s : ℝ) :
      ‖F.reflectedBilinear hlu f g s‖ ≤ (∫ x in Ioc l u, ‖m x * f x‖) * ‖g‖ := by
    rw [reflectedBilinear,← integral_mul_const]
    apply norm_integral_le_of_norm_le ((weightedTest_integrable hlu E f).norm.mul_const _)
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (F.reflectedAction_norm_le hlu g s x) (norm_nonneg _)
  rw [intervalIntegral.integral_of_le hlu.le,intervalIntegral.integral_of_le hlu.le]
  change p t = q t
  apply LifetimeScalarKernelFamily.eq_of_signed_timeIntegral_moments hpc.measurable hqc.measurable (C := max Cfg Cgf)
    (fun s => (hbound f g s).trans (le_max_left _ _))
    (fun s => (hbound g f s).trans (le_max_right _ _)) _ ht
    (hpc.continuousWithinAt) (hqc.continuousWithinAt)
  intro j
  rw [F.reflectedBilinear_timeIntegral hlu hNull Lb hb f g (by positivity),
    F.reflectedBilinear_timeIntegral hlu hNull Lb hb g f (by positivity)]
  have hL : l - 1 < l := by linarith
  have hU : u < u + 1 := by linarith
  have hMid : (l + u) / 2 ∈ Ioo (l-1) (u+1) := ⟨by linarith,by linarith⟩
  have hs := compactReflectedOccupationExpectation_speed_symmetry F.reflected E.regular
    hMid hL hlu hU (subset_univ _) (show (0 : ℝ) < 1 by norm_num)
    (show 0 < (j : ℝ) + 1 by positivity) f g f.continuous.continuousOn g.continuous.continuousOn
  rw [intervalIntegral.integral_of_le hlu.le,intervalIntegral.integral_of_le hlu.le] at hs ⊢
  have hSpeed (x : ℝ) (hx : x ∈ Ioc l u) :
      scalarSpeedDensity E.diffusion E.drift ((l+u)/2) 1 x = m x :=
    speedDensity_source_eq hlu E (Ioc_subset_Icc_self hx)
  refine (setIntegral_congr_fun measurableSet_Ioc (fun x hx => by rw [hSpeed x hx])).symm.trans
    (hs.trans (setIntegral_congr_fun measurableSet_Ioc (fun x hx => by rw [hSpeed x hx])))

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
