import RepulsiveWeakLampertiCovariationConsumer
import IntrinsicScalarLampertiStoppedConsumer
import InterlacingDiffusions.Analysis.ScalarLamperti

/-! Exact unit-noise clocks for bounded stopped intrinsic coordinates with
an integrable repulsive drift from weakly ordered initial data. -/

open Set Filter Function MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ}

/-- On a compact stopped physical chart, the Lamperti residual has the
actual unit stopped diagonal clock and zero mixed clocks. The drift rate
is required to be integrable and bounded in accumulated absolute value. -/
theorem intrinsicAbsoluteDriftCap_lamperti_stopped_martingales
    {ι : Type*} [DecidableEq ι]
    (X M b : ι → ℝ≥0 → Ω → ℝ)
    {a d : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a d I)
    (ha : Continuous a)
    {c l u : ℝ} (hc : c ∈ I) (hlu : l ≤ u) (hseg : Icc l u ⊆ I)
    (hXa : ∀ i, StronglyAdapted F (X i)) (hXc : ∀ i ω, Continuous (X i · ω))
    (hbp : ∀ i, IsStronglyProgressive F (b i))
    (hbi : ∀ i, ∀ᵐ ω ∂μ, ∀ v w, IntervalIntegrable (fun r => b i r.toNNReal ω) volume v w)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (T K B Bx : ℝ≥0) (hτT : ∀ ω, τ ω ≤ T)
    (hRange : ∀ i ω t, X i t ω ∈ Icc l u)
    (hK : ∀ i, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (∫ r in Ioc (0 : ℝ) (t : ℝ), |b i r.toNNReal ω|) ≤ (K : ℝ))
    (hM : ∀ i, Martingale (M i) F μ)
    (hMb : ∀ i, ∀ᵐ ω ∂μ, ∀ t, ‖M i t ω‖ ≤ (B : ℝ))
    (hXb : ∀ i, ∀ᵐ ω ∂μ, ∀ t, ‖X i t ω‖ ≤ (Bx : ℝ))
    (hEq : ∀ i, ∀ᵐ ω ∂μ, ∀ t, X i t ω = X i 0 ω+
      (vandermondeTimePrimitive (b i) t ω+M i t ω))
    (hComp : ∀ i j, Martingale (fun t ω => M i t ω*M j t ω-
      if i=j then vandermondeTimePrimitive
        (vandermondeStoppedRate (X i) (fun z => 2*a z) 0 τ) t ω else 0) F μ) :
    let φ := scalarLampertiPrimitive a c
    let q (i : ι) := vandermondeStoppedRate (X i) (fun z => 2*a z) 0 τ
    let U (i : ι) (t : ℝ≥0) (ω : Ω) := φ (X i t ω)-φ (X i 0 ω)-
      vandermondeTimePrimitive (fun r ξ => deriv φ (X i r ξ)*b i r ξ) t ω-
      (1/2 : ℝ)*vandermondeTimePrimitive (fun r ξ => deriv (deriv φ) (X i r ξ)*q i r ξ) t ω
    (∀ i, Martingale (U i) F μ) ∧
      ∀ i j, Martingale (fun t ω => U i t ω*U j t ω-
        if i=j then ((min t (τ ω) : ℝ≥0) : ℝ) else 0) F μ := by
  intro φ q U
  obtain ⟨C₀,hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_const.mul ha).continuousOn
  let C : ℝ≥0 := ⟨max C₀ 0,le_max_right _ _⟩
  have hqb (i : ι) (t : ℝ≥0) (ω : Ω) : 0 ≤ q i t ω ∧ q i t ω ≤ (C : ℝ) := by
    by_cases h : 0 < t ∧ t ≤ τ ω
    · simp only [q,vandermondeStoppedRate,zero_add,tsub_zero,h]
      exact ⟨mul_nonneg (by norm_num) (R.positive _ (hseg (hRange i ω t))).le,
        (le_abs_self _).trans ((hC₀ _ (hRange i ω t)).trans (le_max_left _ _))⟩
    · simp only [q,vandermondeStoppedRate,zero_add,tsub_zero,h,ite_false,le_rfl,C.coe_nonneg,and_self]
  have hqp (i : ι) : IsStronglyProgressive F (q i) := by
    exact stronglyProgressive_stoppedRate_zero (hXa i) (hXc i) (continuous_const.mul ha).measurable hτ
  have hqm (i : ι) : Measurable (uncurry (q i)) := by
    exact measurable_stoppedRate_zero (hXa i) (hXc i) (continuous_const.mul ha).measurable hτ
  have hqi (i : ι) : ∀ ω v w, IntervalIntegrable (fun r => q i r.toNNReal ω) volume v w :=
    intervalIntegrable_bounded_progressive _ (hqm i) C (fun ω t => by
      rw [Real.norm_of_nonneg (hqb i t ω).1]; exact (hqb i t ω).2)
  have hqCap (i : ι) : ∀ ω t, T < t → q i t ω = 0 := by
    intro ω t ht
    have hNot : ¬ t ≤ τ ω := not_le_of_gt ((hτT ω).trans_lt ht)
    simp only [q,vandermondeStoppedRate,zero_add,tsub_zero,hNot,and_false,ite_false]
  have hQ (i : ι) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (∫ r in Ioc (0 : ℝ) (t : ℝ), |q i r.toNNReal ω|) ≤ ((C*T : ℝ≥0) : ℝ) := by
    have hv := HasBoundedMeshVariation.of_capped_rate (μ := μ) (q i) T C (hqi i)
      (fun ω t => by rw [Real.norm_of_nonneg (hqb i t ω).1]; exact (hqb i t ω).2) (hqCap i)
    filter_upwards [hv.norm_sub_le] with ω h t
    have hEq : (∫ r in Ioc (0 : ℝ) (t : ℝ), |q i r.toNNReal ω|) =
        vandermondeTimePrimitive (q i) t ω := by
      rw [vandermondeTimePrimitive,intervalIntegral.integral_of_le t.coe_nonneg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      exact abs_of_nonneg (hqb i r.toNNReal ω).1
    rw [hEq]
    have hp : 0 ≤ vandermondeTimePrimitive (q i) t ω := by
      unfold vandermondeTimePrimitive
      exact intervalIntegral.integral_nonneg t.coe_nonneg (fun r _ => (hqb i r.toNNReal ω).1)
    simpa only [vandermondeTimePrimitive_zero,sub_zero,Real.norm_of_nonneg hp] using h t
  obtain ⟨f,hf,hfS,⟨D,E,hf₁,hf₂⟩,hfe⟩ :=
    exists_scalar_C2_segment_extension R.isOpen (R.lampertiPrimitive_contDiffOn hc) hlu hseg
  obtain ⟨L,hf₀⟩ := continuous_compactSupport_real_bound f hf.continuous hfS
  have hloc (i : ι) (t : ℝ≥0) (ω : Ω) : f =ᶠ[𝓝 (X i t ω)] φ := hfe _ (hRange i ω t)
  let Z (i : ι) (t : ℝ≥0) (ω : Ω) := f (X i t ω)-f (X i 0 ω)-
    vandermondeTimePrimitive (fun r ξ => deriv f (X i r ξ)*b i r ξ) t ω-
    (1/2 : ℝ)*vandermondeTimePrimitive (fun r ξ => iteratedDeriv 2 f (X i r ξ)*q i r ξ) t ω
  have hDiag (i : ι) : Martingale (fun t => M i t*M i t-vandermondeTimePrimitive (q i) t) F μ := by
    have he : (fun t => M i t*M i t-vandermondeTimePrimitive (q i) t) =
        (fun t ω => M i t ω*M i t ω-if i=i then
          vandermondeTimePrimitive (vandermondeStoppedRate (X i) (fun z => 2*a z) 0 τ) t ω else 0) := by
      funext t ω
      simp only [Pi.mul_apply,Pi.sub_apply,ite_true,q]
    rw [he]
    exact hComp i i
  have hPack (i : ι) : ∃ H : BoundedIntrinsicTransform μ F,
      H.X = X i ∧ H.M = M i ∧ H.f = f ∧ H.U = Z i :=
    intrinsicAbsoluteDriftCap_transformData (hM i) (hDiag i)
      (hXa i) (hXc i) (vandermondeTimePrimitive_adapted (hbp i)) B Bx (hMb i) (hXb i)
      (hEq i) (q i) (b i) (hqp i) (hbp i) (ae_of_all _ fun _ _ => rfl)
      (ae_of_all _ (hqi i)) C (ae_of_all _ (fun ω t => hqb i t ω))
      (ae_of_all _ fun _ _ => rfl) (hbi i) K (C*T) (hK i) (hQ i) f hf L D E hf₀ hf₁ hf₂
  choose H hHX hHM hHf hHU using hPack
  have hZU (i : ι) : Z i = U i := by
    funext t ω
    have hFn (r : ℝ≥0) : f (X i r ω) = φ (X i r ω) := (hloc i r ω).self_of_nhds
    simp only [Z,U,hFn]
    congr 2
    · apply congrArg (fun v => vandermondeTimePrimitive v t ω)
      funext r ξ
      exact congrArg (· * b i r ξ) (hloc i r ξ).deriv_eq
    · apply congrArg (fun v => vandermondeTimePrimitive v t ω)
      funext r ξ
      have he : iteratedDeriv 2 f (X i r ξ) = deriv (deriv φ) (X i r ξ) := by
        rw [(hloc i r ξ).iteratedDeriv_eq 2]
        rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
      exact congrArg (· * q i r ξ) he
  refine ⟨fun i => ?_,fun i j => ?_⟩
  · have h := (H i).Umartingale
    rwa [hHU i,hZU i] at h
  · let γ (ω : Ω) (r : ℝ) := if i=j then q i r.toNNReal ω else 0
    let clock (t : ℝ≥0) (ω : Ω) := if i=j then ((min t (τ ω) : ℝ≥0) : ℝ) else 0
    let A (t : ℝ≥0) (ω : Ω) := if i=j then vandermondeTimePrimitive (q i) t ω else 0
    have hγi : ∀ᵐ ω ∂μ, ∀ v w, IntervalIntegrable (γ ω) volume v w := ae_of_all _ fun ω v w => by
      by_cases h : i=j
      · subst j
        simp only [γ,ite_true]; exact hqi i ω v w
      · simp only [γ,h,ite_false]; exact intervalIntegrable_const
    have hγb : ∀ᵐ ω ∂μ, ∀ r, ‖γ ω r‖ ≤ (C : ℝ) := ae_of_all _ fun ω r => by
      by_cases h : i=j
      · subst j
        simp only [γ,ite_true,Real.norm_of_nonneg (hqb i r.toNNReal ω).1]
        exact (hqb i r.toNNReal ω).2
      · simp only [γ,h,ite_false,norm_zero,C.coe_nonneg]
    have hAe : ∀ᵐ ω ∂μ, ∀ t, A t ω = timeIntegralPrimitive (γ ω) t := ae_of_all _ fun ω t => by
      by_cases h : i=j
      · simp only [A,γ,h,ite_true]
        exact intervalIntegral.integral_of_le t.coe_nonneg
      · simp [A,γ,h,timeIntegralPrimitive]
    have hcS : StronglyAdapted F clock := by
      by_cases h : i=j
      · simp only [clock,h,ite_true]
        intro t
        have hm := (hτ.min_const t).measurable_of_le (fun ω => min_le_right _ _) |>.untopD 0
        have ht : Measurable[F t] (fun ω => min t (τ ω)) := by
          simpa only [← WithTop.coe_min,WithTop.untopD_coe,min_comm] using hm
        exact (NNReal.continuous_coe.measurable.comp ht).stronglyMeasurable
      · simp only [clock,h,ite_false]
        exact fun _ => stronglyMeasurable_const
    have hcI (t : ℝ≥0) : Integrable (clock t) μ := by
      apply Integrable.of_bound ((hcS t).mono (F.le t)).aestronglyMeasurable (t : ℝ)
      apply ae_of_all
      intro ω
      by_cases h : i=j
      · simp only [clock,h,ite_true,Real.norm_of_nonneg (min t (τ ω)).coe_nonneg]
        exact NNReal.coe_le_coe.mpr (min_le_left _ _)
      · simp only [clock,h,ite_false,norm_zero,t.coe_nonneg]
    let weight (ω : Ω) (r : ℝ) := (H i).dPath r.toNNReal ω*(H j).dPath r.toNNReal ω*γ ω r
    have hw (ω : Ω) : Continuous (fun r : ℝ => (H i).dPath r.toNNReal ω*(H j).dPath r.toNNReal ω) := by
      have hd := hf.continuous_deriv (by norm_num)
      unfold BoundedIntrinsicTransform.dPath
      rw [hHf i,hHf j,hHX i,hHX j]
      exact (hd.comp ((hXc i ω).comp continuous_real_toNNReal)).mul
        (hd.comp ((hXc j ω).comp continuous_real_toNNReal))
    have hwI : ∀ᵐ ω ∂μ, ∀ v w, IntervalIntegrable (weight ω) volume v w := by
      filter_upwards [hγi] with ω hi v w
      exact (hi v w).continuousOn_mul (hw ω).continuousOn
    have hwE : ∀ᵐ ω ∂μ, ∀ t, clock t ω = timeIntegralPrimitive (weight ω) t := by
      apply ae_of_all
      intro ω t
      by_cases he : i=j
      · subst j
        simp only [clock,ite_true]
        have hRate (r : ℝ) : weight ω r = vandermondeStoppedRate (X i) (fun _ => 1) 0 τ r.toNNReal ω := by
          unfold weight BoundedIntrinsicTransform.dPath
          rw [hHX i,hHf i]
          by_cases h : 0 < r.toNNReal ∧ r.toNNReal ≤ τ ω
          · simp only [γ,ite_true,q,vandermondeStoppedRate,zero_add,tsub_zero,h,and_self,ite_true,← pow_two]
            rw [(hloc i r.toNNReal ω).deriv_eq]
            exact lamperti_deriv_sq_mul_two_a R hc (hseg (hRange i ω _))
          · simp only [γ,ite_true,q,vandermondeStoppedRate,zero_add,tsub_zero,h,ite_false,mul_zero]
        rw [funext hRate,← timePrimitive_eq_Ioc
          (vandermondeStoppedRate (X i) (fun _ => 1) 0 τ) t ω,stoppedTimePrimitive_at_zero]
        simp [vandermondeTimePrimitive]
      · simp [clock,he,weight,γ,timeIntegralPrimitive]
    have hRaw : Martingale (fun t => (H i).M t*(H j).M t-A t) F μ := by
      rw [hHM i,hHM j]
      exact hComp i j
    have ht := (H i).martingale_compensatedProduct (H j) A clock γ C hRaw hAe hγi hγb hcS hcI hwE hwI
    rw [hHU i,hHU j,hZU i,hZU j] at ht
    exact ht

#print axioms intrinsicAbsoluteDriftCap_lamperti_stopped_martingales
end ExactSolIPS
