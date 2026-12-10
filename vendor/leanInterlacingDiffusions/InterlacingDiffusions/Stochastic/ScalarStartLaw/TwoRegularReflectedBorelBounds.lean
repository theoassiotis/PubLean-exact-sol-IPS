module

public import InterlacingDiffusions.Analysis.FiniteRowL2Approximation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedEvaluationBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestrictedKernelL2Evaluation

/-! The physical two-wall scalar transition satisfies speed-L² evaluation
bounds on bounded Borel tests, including starts at both true walls. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open Analysis ScalarStartLaw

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

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "speed" => scalarSpeedMeasure a b I ((l+u)/2) 1
local notation "H" => Lp ℂ 2 speed
local notation "S" => F.reflectedL2Operator hlu hNull Lb hb
local notation "K" => F.ambientReflectedTimeKernel hlu hNull Lb hb

include R in
/-- Values and starting-point increments of actual bounded Borel test
integrals are controlled by the speed-L² norm of the input. -/
theorem exists_ambientReflectedTimeKernel_borel_bounds_uniform :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ (t : ℝ≥0), 0 < t →
      ∀ (f : H) (g : ℝ → ℝ), Measurable g → (∃ B₀ : ℝ, ∀ y, ‖g y‖ ≤ B₀) →
      ((fun y => f y) =ᵐ[speed] fun y => (g y : ℂ)) →
      let M := C + D/(t : ℝ)
      (∀ x ∈ J, ‖∫ y, g y ∂K t x‖ ≤ M * ‖f‖) ∧
      ∀ x ∈ J, ∀ z ∈ J, ‖(∫ y, g y ∂K t z) - ∫ y, g y ∂K t x‖ ≤ M * ‖f‖ * ‖z-x‖ := by
  let _ : IsFiniteMeasure speed := twoRegular_speed_measure_isFinite hlu E
  obtain ⟨C, D, hC, hD, hTest⟩ :=
    F.reflectedAction_speed_L2_value_increment hlu hNull Lb hb R
  refine ⟨C, D, hC, hD, ?_⟩
  intro t ht f g hg hBound hf
  let M := C + D/(t : ℝ)
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hM' : C + D * ‖deriv (fun q : ℝ => S q.toNNReal) t‖ ≤ M := by
    dsimp [M]
    rw [div_eq_mul_one_div D]
    exact add_le_add (le_refl C) (mul_le_mul_of_nonneg_left
      (F.reflectedL2Operator_deriv_norm_le_one_div hlu hNull Lb hb R ht') hD)
  obtain ⟨Cg, hCg⟩ := hBound
  let fℝ : Lp ℝ 2 speed := Complex.reCLM.compLp f
  have hfℝ : (fun y => fℝ y) =ᵐ[speed] g :=
    (Complex.reCLM.coeFn_compLp' f).trans (hf.mono fun y hy => by simpa using congrArg Complex.re hy)
  have hReNorm : ‖Complex.reCLM‖ ≤ 1 :=
    Complex.reCLM.opNorm_le_bound zero_le_one fun z => by simpa using Complex.abs_re_le_norm z
  have hℝnorm : ‖fℝ‖ ≤ ‖f‖ := (Complex.reCLM.norm_compLp_le f).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hReNorm (norm_nonneg f)
  have hCastNorm : ‖Complex.ofRealCLM‖ ≤ 1 :=
    Complex.ofRealCLM.opNorm_le_bound zero_le_one fun y => by simp only [Complex.ofRealCLM_apply,
      Complex.norm_real, one_mul, le_refl]
  have hPair (x z : ℝ) (hx : x ∈ J) (hz : z ∈ J) :=
    finite_rows_bounds_of_boundedContinuous speed (K t x) (K t z) M ‖x-z‖
      (fun q => by
        let qR := BoundedContinuousFunction.toLp 2 speed ℝ q
        let qC : H := Complex.ofRealCLM.compLp qR
        have hRep : (fun y => qC y) =ᵐ[speed] fun y => (q y : ℂ) :=
          (Complex.ofRealCLM.coeFn_compLp' qR).trans
            ((BoundedContinuousFunction.coeFn_toLp 2 speed ℝ q).mono fun _ hy => congrArg Complex.ofReal hy)
        have hQC : ‖qC‖ ≤ ‖qR‖ := (Complex.ofRealCLM.norm_compLp_le qR).trans <| by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hCastNorm (norm_nonneg qR)
        obtain ⟨hV, hInc⟩ := hTest t ht q qC hRep
        have hNorm := (mul_le_mul_of_nonneg_right hM' (norm_nonneg qC)).trans
          (mul_le_mul_of_nonneg_left hQC hM)
        simp_rw [F.integral_ambientReflectedTimeKernel hlu hNull Lb hb]
        exact ⟨(hV x hx).trans hNorm, (hInc x hx z hz).trans
          (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))⟩)
      g hg hCg fℝ hfℝ
  have hNorm := mul_le_mul_of_nonneg_left hℝnorm hM
  refine ⟨fun x hx => (hPair x x hx hx).1.trans hNorm, fun x hx z hz => ?_⟩
  exact (hPair z x hz hx).2.trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))

include R in
theorem exists_ambientReflectedTimeKernel_borel_bounds {t : ℝ≥0} (ht : 0 < t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : H) (g : ℝ → ℝ), Measurable g →
      (∃ C : ℝ, ∀ y, ‖g y‖ ≤ C) →
      ((fun y => f y) =ᵐ[speed] fun y => (g y : ℂ)) →
      (∀ x ∈ J, ‖∫ y, g y ∂K t x‖ ≤ M * ‖f‖) ∧
      ∀ x ∈ J, ∀ z ∈ J, ‖(∫ y, g y ∂K t z) - ∫ y, g y ∂K t x‖ ≤ M * ‖f‖ * ‖z-x‖ := by
  obtain ⟨C, D, hC, hD, h⟩ := F.exists_ambientReflectedTimeKernel_borel_bounds_uniform hlu hNull Lb hb R
  exact ⟨C + D/(t : ℝ), add_nonneg hC (div_nonneg hD t.coe_nonneg), h t ht⟩

include R in
/-- Each positive-time physical transition row is absolutely continuous
with respect to the original speed measure. -/
theorem ambientReflectedTimeKernel_absolutelyContinuous_of_mem {t : ℝ≥0} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ J) : K t x ≪ speed := by
  obtain ⟨M, _, hB⟩ := F.exists_ambientReflectedTimeKernel_borel_bounds hlu hNull Lb hb R ht
  refine Measure.AbsolutelyContinuous.mk fun A hA hνA => ?_
  let g := A.indicator (fun _ => (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator hA
  have hG (y : ℝ) : ‖g y‖ ≤ 1 := by
    by_cases hy : y ∈ A <;> simp [g, hy]
  have hAe : (fun y => (0 : H) y) =ᵐ[speed] fun y => (g y : ℂ) := by
    have hOutside : ∀ᵐ y ∂speed, y ∉ A := by
      apply ae_iff.mpr
      rw [show {y : ℝ | ¬ y ∉ A} = A from by ext y; simp]
      exact hνA
    filter_upwards [Lp.coeFn_zero ℂ 2 speed, hOutside] with y h0 hy
    rw [show (0 : H) y = 0 from h0, show g y = 0 from indicator_of_notMem hy _, Complex.ofReal_zero]
  have hZero := (hB 0 g hg ⟨1, hG⟩ hAe).1 x hx
  rw [show (∫ y, g y ∂K t x) = (K t x).real A from integral_indicator_one hA, norm_zero, mul_zero] at hZero
  exact (measureReal_eq_zero_iff (measure_ne_top (K t x) A)).mp
    (norm_eq_zero.mp (le_antisymm hZero (norm_nonneg _)))

theorem ambientReflectedTimeKernel_projIcc (t : ℝ≥0) (x : ℝ) :
    K t (projIcc l u hlu.le x) = K t x := by
  change (F.reflectedTimeLaw hlu t (projIcc l u hlu.le (projIcc l u hlu.le x))).map Subtype.val =
    (F.reflectedTimeLaw hlu t (projIcc l u hlu.le x)).map Subtype.val
  rw [projIcc_of_mem hlu.le (projIcc l u hlu.le x).property]

include R in
theorem ambientReflectedTimeKernel_absolutelyContinuous {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    K t x ≪ speed := by
  rw [← F.ambientReflectedTimeKernel_projIcc hlu hNull Lb hb t x]
  exact F.ambientReflectedTimeKernel_absolutelyContinuous_of_mem hlu hNull Lb hb R ht
    (projIcc l u hlu.le x).property

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
