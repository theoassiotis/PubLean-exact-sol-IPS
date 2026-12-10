module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedL2
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedAction
public import InterlacingDiffusions.Analysis.DiscountedSemigroupGraph
public import InterlacingDiffusions.Analysis.L2BoundedIntegral

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))

local notation "I" => Ioo l u
local notation "speed" => scalarSpeedMeasure a b I ((l+u)/2) 1
local notation "H" => Lp ℂ 2 speed
local notation "S" => F.reflectedL2Operator hlu hNull Lb hb
local notation "K" => F.ambientReflectedTimeKernel hlu hNull Lb hb

private theorem reflectedL2Operator_ae_bounded_real_action
    (g : ℝ →ᵇ ℝ) (f : H) (hf : (fun x => f x) =ᵐ[speed] fun x => (g x : ℂ))
    (t : ℝ≥0) :
    (fun x => S t f x) =ᵐ[speed] fun x => (F.reflectedAction hlu g t x : ℂ) := by
  let hM := F.ambientReflectedTimeKernel_mass_le_one hlu hNull Lb hb t
  let hRev := F.ambientReflectedTimeKernel_speed_swap hlu hNull Lb hb t
  have hCast : Measurable (fun x => (g x : ℂ)) := Complex.continuous_ofReal.measurable.comp
    g.continuous.measurable
  refine (kernelL2Operator_apply_ae speed (K t) hM hRev f).trans
    ((ae_kernel_action_congr speed (K t) hRev (Lp.stronglyMeasurable f).measurable hCast hf).trans ?_)
  exact ae_of_all _ fun x => by
    change (∫ y, (g y : ℂ) ∂K t x) = (F.reflectedAction hlu g t x : ℂ)
    rw [integral_complex_ofReal]
    exact congrArg Complex.ofReal (F.integral_ambientReflectedTimeKernel hlu hNull Lb hb g t x)

variable (R : ScalarDiffusionRegularOn a b (Ioo l u))

include R in
/-- Identify the normalized discounted speed-L² Bochner average with the
actual classical Neumann profile and its source generator. -/
theorem reflectedL2Operator_graph_pair_ae (g : ℝ →ᵇ ℝ) (f : H)
    (hf : (fun x => f x) =ᵐ[speed] fun x => (g x : ℂ))
    (t : ℝ≥0) {rate : ℝ} (hRate : 0 < rate) :
    let U : H := rate • ∫ r in Ioi (0 : ℝ),
      Real.exp (-rate*r) • (S (r.toNNReal+t) f)
    ∃ v : ℝ → ℝ, ContDiffOn ℝ 2 v (Ioo (l-1) (u+1)) ∧
      deriv v l = 0 ∧ deriv v u = 0 ∧
      (∀ x ∈ Icc l u,
        v x = rate * (∫ r, F.reflectedAction hlu g
          ((r.toNNReal+t : ℝ≥0) : ℝ) x ∂scalarResolventTimeMeasure rate) ∧
        scalarDiffusionGenerator a b v x = rate * (v x - F.reflectedAction hlu g t x)) ∧
      ((fun x => U x) =ᵐ[speed] fun x => (v x : ℂ)) ∧
      ((fun x => (rate • (U - S t f) : H) x) =ᵐ[speed]
        fun x => (scalarDiffusionGenerator a b v x : ℂ)) := by
  let : IsFiniteMeasure speed := twoRegular_speed_measure_isFinite hlu E
  let ν := scalarResolventTimeMeasure rate
  let : IsFiniteMeasure ν := scalarResolventTimeMeasure_isFinite hRate
  let V (r : ℝ) : H := S (r.toNNReal+t) f
  let A (r x : ℝ) : ℂ := (F.reflectedAction hlu g ((r.toNNReal+t : ℝ≥0) : ℝ) x : ℂ)
  let U : H := rate • ∫ r in Ioi (0 : ℝ), Real.exp (-rate*r) • V r
  change ∃ v : ℝ → ℝ, ContDiffOn ℝ 2 v (Ioo (l-1) (u+1)) ∧
    deriv v l = 0 ∧ deriv v u = 0 ∧
      (∀ x ∈ Icc l u,
        v x = rate * (∫ r, F.reflectedAction hlu g
          ((r.toNNReal+t : ℝ≥0) : ℝ) x ∂scalarResolventTimeMeasure rate) ∧
        scalarDiffusionGenerator a b v x = rate * (v x - F.reflectedAction hlu g t x)) ∧
    ((fun x => U x) =ᵐ[speed] fun x => (v x : ℂ)) ∧
    ((fun x => (rate • (U - S t f) : H) x) =ᵐ[speed]
      fun x => (scalarDiffusionGenerator a b v x : ℂ))
  have hV (r : ℝ) : ‖V r‖ ≤ ‖f‖ := by
    have h := kernelL2Operator_opNorm_le speed (K (r.toNNReal+t))
      (F.ambientReflectedTimeKernel_mass_le_one hlu hNull Lb hb _) (F.ambientReflectedTimeKernel_speed_swap hlu hNull Lb hb _)
    change ‖S (r.toNNReal+t)‖ ≤ 1 at h
    exact ((S (r.toNNReal+t)).le_opNorm f).trans <|
      by simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg f)
  have hVCont : Continuous V :=
    (F.reflectedL2Operator_stronglyContinuous hlu hNull Lb hb R f).comp
      (continuous_real_toNNReal.add continuous_const)
  have hVi : Integrable V ν := (integrable_const ‖f‖).mono' hVCont.aestronglyMeasurable (ae_of_all _ hV)
  have hACont : Continuous (Function.uncurry A) := Complex.continuous_ofReal.comp <|
    (F.reflectedAction_continuous_ambient hlu hNull Lb hb g).comp
      ((continuous_real_toNNReal.comp continuous_fst).add continuous_const |>.prodMk continuous_snd)
  have hAB (r x : ℝ) : ‖A r x‖ ≤ ‖g‖ := by
    dsimp only [A]
    rw [Complex.norm_real]
    exact F.reflectedAction_norm_le hlu g _ _
  have hVae (r : ℝ) : (fun x => V r x) =ᵐ[speed] A r :=
    F.reflectedL2Operator_ae_bounded_real_action hlu hNull Lb hb g f hf (r.toNNReal+t)
  let J : H := ∫ r, V r ∂ν
  have hJ : (fun x => J x) =ᵐ[speed] fun x => ∫ r, A r x ∂ν := by
    have hRowM : Measurable (fun x => ∫ r, A r x ∂ν) :=
      hACont.stronglyMeasurable.integral_prod_left.measurable
    have hRowB (x : ℝ) : ‖∫ r, A r x ∂ν‖ ≤ ‖g‖ * ν.real univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ fun r => hAB r x)
    let hRow : MemLp (fun x => ∫ r, A r x ∂ν) 2 speed :=
      (memLp_top_of_bound hRowM.aestronglyMeasurable _ (ae_of_all _ hRowB)).mono_exponent le_top
    let j := hRow.toLp _
    have hJj : J = j := Analysis.l2_integral_eq_of_bounded_representatives ν speed
      V hVi A hACont.measurable hAB hVae j hRow.coeFn_toLp
    exact hJj.symm ▸ hRow.coeFn_toLp
  have hUJ : U = rate • J := by
    change rate • (∫ r in Ioi (0 : ℝ), Real.exp (-rate*r) • V r) = rate • J
    apply congrArg (fun w : H => rate • w)
    change _ = ∫ r, V r ∂ν
    simp only [ν, scalarResolventTimeMeasure]
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  obtain ⟨v, hv, hL, hR, hp⟩ := F.exists_reflectedAction_normalizedProfile hlu hNull Lb hb g t hRate
  have hSupport : ∀ᵐ x ∂speed, x ∈ I :=
    ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := (l+u)/2) (k := 1) R)
  have hUae : (fun x => U x) =ᵐ[speed] fun x => (v x : ℂ) := by
    rw [hUJ]
    filter_upwards [Lp.coeFn_smul rate J, hJ, hSupport] with x hx hJx hxi
    have hP := (hp x (Ioo_subset_Icc_self hxi)).1
    change (rate • J : H) x = (v x : ℂ)
    rw [hx, Pi.smul_apply, hJx, hP]
    rw [show (∫ r, A r x ∂ν) =
      Complex.ofReal (∫ r, F.reflectedAction hlu g ((r.toNNReal+t : ℝ≥0) : ℝ) x ∂ν)
      from integral_complex_ofReal]
    simp [ν]
  refine ⟨v, hv, hL, hR, hp, hUae, ?_⟩
  filter_upwards [Lp.coeFn_smul rate (U - S t f), Lp.coeFn_sub U (S t f), hUae,
    F.reflectedL2Operator_ae_bounded_real_action hlu hNull Lb hb g f hf t, hSupport] with x hx hSub hVx htx hxi
  have hP := (hp x (Ioo_subset_Icc_self hxi)).2
  rw [hx, Pi.smul_apply, hSub, Pi.sub_apply, hVx, htx, hP]
  simp

include R in
/-- The actual discounted speed-L² averages and their generator
increments converge as the inverse rate tends to zero. -/
theorem reflectedL2Operator_tendsto_graph (f : H)
    (t : ℝ≥0) (ht : 0 < t) :
    let S₀ := fun q : ℝ => S q.toNNReal
    let U (ε : ℝ) : H := ε⁻¹ • ∫ r in Ioi (0 : ℝ),
      Real.exp (-(ε⁻¹*r)) • (S (r.toNNReal+t) f)
    Tendsto (fun ε : ℝ => (U ε, ε⁻¹ • (U ε - S t f))) (𝓝[>] 0)
      (𝓝 (S t f, (deriv S₀ t) f)) := by
  let S₀ := fun q : ℝ => S q.toNNReal
  let v := fun q : ℝ => S₀ q f
  let U (ε : ℝ) : H := ε⁻¹ • ∫ r in Ioi (0 : ℝ),
    Real.exp (-(ε⁻¹*r)) • (S (r.toNNReal+t) f)
  change Tendsto (fun ε : ℝ => (U ε, ε⁻¹ • (U ε - S t f))) (𝓝[>] 0)
    (𝓝 (S t f, (deriv S₀ t) f))
  have hv : Continuous v :=
    (F.reflectedL2Operator_stronglyContinuous hlu hNull Lb hb R f).comp continuous_real_toNNReal
  have hvB (q : ℝ) : ‖v q‖ ≤ ‖f‖ := by
    have h := kernelL2Operator_opNorm_le speed (K q.toNNReal)
      (F.ambientReflectedTimeKernel_mass_le_one hlu hNull Lb hb _)
      (F.ambientReflectedTimeKernel_speed_swap hlu hNull Lb hb _)
    change ‖S q.toNNReal‖ ≤ 1 at h
    exact ((S q.toNNReal).le_opNorm f).trans <|
      by simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg f)
  let ev : (H →L[ℂ] H) →L[ℝ] H := (ContinuousLinearMap.apply ℂ H f).restrictScalars ℝ
  have hOp := F.reflectedL2Operator_hasDerivAt hlu hNull Lb hb R (NNReal.coe_pos.mpr ht)
  have hD : HasDerivAt v ((deriv S₀ t) f) t := ev.hasFDerivAt.comp_hasDerivAt _ hOp
  have htEval : v t = S t f := by simp [v, S₀]
  have h := Analysis.tendsto_normalizedDiscountedAverage_graph hv hD hvB
  rw [htEval] at h
  refine h.congr ?_
  intro ε
  have hU : (ε⁻¹ • ∫ r in Ioi (0 : ℝ), Real.exp (-(ε⁻¹*r)) • v ((t : ℝ)+r)) = U ε := by
    apply congrArg (fun w : H => ε⁻¹ • w)
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hAdd : ((t : ℝ)+r).toNNReal = r.toNNReal+t := by
      apply NNReal.eq
      rw [NNReal.coe_add, Real.coe_toNNReal _ (le_of_lt hr),
        Real.coe_toNNReal _ (add_nonneg t.coe_nonneg (le_of_lt hr)), add_comm]
    simp only [v, S₀, hAdd]
  simp only [hU]

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
