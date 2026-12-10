import IntrinsicReflectedStopConsumer
import IntrinsicStieltjesShiftConsumer
import IntrinsicTransformCovariationConsumer

/-! Package the actual bounded stopped reflected residual. The transformed
finite-variation part retains its original signed Stieltjes clock. -/

open Filter Function MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Reflection
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {X M : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem HasBoundedMeshVariation.norm_sub_le {V : ℝ≥0 → Ω → ℝ} {D : ℝ≥0}
    (h : HasBoundedMeshVariation μ V D) : ∀ᵐ ω ∂μ, ∀ t, ‖V t ω-V 0 ω‖ ≤ (D:ℝ) := by
  filter_upwards [h] with ω hh t
  let q (n : ℕ) := if n=0 then (0:ℝ≥0) else t
  have hq : Monotone q := by
    intro i j hij
    by_cases hi : i=0
    · simp [q,hi]
    · have hj : j ≠ 0 := by omega
      simp [q,hi,hj]
  simpa only [q,Finset.range_one,Finset.sum_singleton,zero_add,one_ne_zero,ite_false,ite_true,
    Real.norm_eq_abs] using hh q hq 1

/-- Literal time primitive of the variance process. -/
theorem timePrimitive_eq_Ioc (g : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    vandermondeTimePrimitive g t ω = timeIntegralPrimitive (fun r => g r.toNNReal ω) t :=
  intervalIntegral.integral_of_le t.coe_nonneg

theorem intervalIntegrable_bounded_progressive
    (g : ℝ≥0 → Ω → ℝ) (hg : Measurable (uncurry g)) (B : ℝ≥0)
    (hB : ∀ ω t, ‖g t ω‖ ≤ (B:ℝ)) (ω : Ω) (s t : ℝ) :
    IntervalIntegrable (fun r => g r.toNNReal ω) volume s t := by
  have hm := hg.comp (measurable_real_toNNReal.prodMk (measurable_const (a := ω)))
  apply (intervalIntegrable_const (c := (B:ℝ))).mono_fun hm.aestronglyMeasurable
  exact ae_of_all _ fun r => by
    change ‖g r.toNNReal ω‖ ≤ ‖(B:ℝ)‖
    simpa only [Real.norm_of_nonneg B.coe_nonneg] using hB ω r.toNNReal

/-- Convert stopped reflected coordinate equations into the data for the
actual joint covariation formula. -/
theorem boundedIntrinsicStieltjes_transformData
    (q b : ℝ≥0 → Ω → ℝ)
    (hqp : IsStronglyProgressive F q) (hbp : IsStronglyProgressive F b)
    (hqm : Measurable (uncurry q)) (hbm : Measurable (uncurry b))
    (C Dr T : ℝ≥0)
    (hqb : ∀ t ω, 0 ≤ q t ω ∧ q t ω ≤ (C:ℝ))
    (hbb : ∀ ω t, ‖b t ω‖ ≤ (Dr:ℝ))
    (hCap : ∀ ω t, T < t → q t ω = 0 ∧ b t ω = 0)
    (hM : Martingale M F μ)
    (hComp : Martingale (fun t ω => M t ω*M t ω - vandermondeTimePrimitive q t ω) F μ)
    (hXa : StronglyAdapted F X) (hXc : ∀ ω, Continuous (X · ω))
    (B Bx : ℝ≥0) (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (B:ℝ))
    (hXb : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω‖ ≤ (Bx:ℝ))
    (kL kU : Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ ω, Continuous (kL ω)) (hkU : ∀ ω, Continuous (kU ω))
    (hKa : StronglyAdapted F (fun t ω => kL ω t-kU ω t))
    (K : ℝ≥0) (hkLb : ∀ ω t, kL ω t-kL ω 0 ≤ (K:ℝ))
    (hkUb : ∀ ω t, kU ω t-kU ω 0 ≤ (K:ℝ))
    (hXJ : ∀ᵐ ω ∂μ, ∀ t, X t ω = X 0 ω +
      ((vandermondeTimePrimitive b t ω+(kL ω t-kU ω t))+M t ω))
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (L D E : ℝ≥0)
    (hfb : ∀ z, ‖f z‖ ≤ (L:ℝ)) (hf₁ : ∀ z, ‖deriv f z‖ ≤ (D:ℝ))
    (hf₂ : ∀ z, ‖iteratedDeriv 2 f z‖ ≤ (E:ℝ)) (hf₀ : ∀ ω t, 0 ≤ deriv f (X t ω)) :
    let β (t : ℝ≥0) (ω : Ω) := deriv f (X t ω) * b t ω +
      (1/2 : ℝ)*iteratedDeriv 2 f (X t ω)*q t ω
    let S := signedStieltjesIntegral kL kU (fun t ω => deriv f (X t ω))
    ∃ H : BoundedIntrinsicTransform μ F, H.X = X ∧ H.M = M ∧ H.f = f ∧
      H.U = fun t ω => f (X t ω) - f (X 0 ω) - vandermondeTimePrimitive β t ω - S t ω := by
  intro β S
  let βb : ℝ≥0 := D*Dr+(1/2 : ℝ≥0)*E*C
  let J := vandermondeTimePrimitive b
  let Jβ := vandermondeTimePrimitive β
  let V (t : ℝ≥0) (ω : Ω) := J t ω + (kL ω t-kU ω t)
  let R (t : ℝ≥0) (ω : Ω) := -Jβ t ω - S t ω
  let U (t : ℝ≥0) (ω : Ω) := f (X t ω) - f (X 0 ω) - Jβ t ω - S t ω
  let w (t : ℝ≥0) (ω : Ω) := deriv f (X t ω)
  have hwc : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hw (ω : Ω) : Continuous (w · ω) := hwc.comp (hXc ω)
  have hXm : Measurable (uncurry X) := measurable_uncurry_of_continuous_of_measurable hXc
    (fun t => ((hXa t).mono (F.le t)).measurable)
  have hβm : Measurable (uncurry β) :=
    ((hwc.measurable.comp hXm).mul hbm).add
      ((measurable_const.mul ((hf.continuous_iteratedDeriv' 2).measurable.comp hXm)).mul hqm)
  have hβa : IsStronglyProgressive F β := integralGenerator_isStronglyProgressive hXa hXc hqp hbp f hf
  have hQ (ω : Ω) (t : ℝ≥0) : ‖q t ω‖ ≤ (C:ℝ) := by
    rw [Real.norm_of_nonneg (hqb t ω).1]; exact (hqb t ω).2
  have hβb (ω : Ω) (t : ℝ≥0) : ‖β t ω‖ ≤ (βb:ℝ) := by
    apply (norm_add_le _ _).trans
    simp only [βb,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,
      norm_mul,norm_div,norm_one,Real.norm_ofNat]
    exact add_le_add
      (mul_le_mul (hf₁ _) (hbb _ _) (norm_nonneg _) D.coe_nonneg)
      (mul_le_mul (mul_le_mul_of_nonneg_left (hf₂ _) (by norm_num)) (hQ _ _)
        (norm_nonneg _) (by positivity))
  have hβZ (ω : Ω) (t : ℝ≥0) (ht : T < t) : β t ω = 0 := by
    simp only [β,(hCap ω t ht).1,(hCap ω t ht).2,mul_zero,add_zero]
  have hJo : HasBoundedMeshVariation μ J (Dr*T) :=
    HasBoundedMeshVariation.of_capped_rate b T Dr (intervalIntegrable_bounded_progressive b hbm Dr hbb)
      hbb (fun ω t ht => (hCap ω t ht).2)
  have hJβo : HasBoundedMeshVariation μ Jβ (βb*T) :=
    HasBoundedMeshVariation.of_capped_rate β T βb
      (intervalIntegrable_bounded_progressive β hβm βb hβb) hβb hβZ
  have hKo : HasBoundedMeshVariation μ (fun t ω => kL ω t-kU ω t) (K+K) :=
    (HasBoundedMeshVariation.of_monotone (ae_of_all _ fun ω => ⟨(kL ω).mono,hkLb ω⟩)).add
      (HasBoundedMeshVariation.of_monotone (ae_of_all _ fun ω => ⟨(kU ω).mono,hkUb ω⟩)).neg
  have hSo : HasBoundedMeshVariation μ S (D*K+D*K) :=
    (HasBoundedMeshVariation.of_stieltjes_weight kL hkL w hw D K hf₀ (fun ω t => hf₁ _) hkLb).add
      (HasBoundedMeshVariation.of_stieltjes_weight kU hkU w hw D K hf₀ (fun ω t => hf₁ _) hkUb).neg
  have hRo : HasBoundedMeshVariation μ R (βb*T+(D*K+D*K)) := hJβo.neg.add hSo.neg
  have hU : Martingale U F μ := boundedIntrinsicStieltjes_martingale q b hqp hbp hqm hbm C Dr
    hqb (fun t ω => hbb ω t) hM hComp hXa hXc B Bx hMb hXb kL kU hkL hkU hKa (K+K)
    (ae_of_all _ fun ω t => by
      rw [NNReal.coe_add]
      exact add_le_add (hkLb ω t) (hkUb ω t))
    hXJ f hf D E hf₁ hf₂
  have hRa : StronglyAdapted F R :=
    (vandermondeTimePrimitive_adapted hβa).neg.sub
      (stronglyAdapted_signedStieltjesIntegral_of_continuous kL kU w hkL hkU hw
        (fun t => hwc.comp_stronglyMeasurable (hXa t)) hKa)
  have hRc (ω : Ω) : Continuous (R · ω) :=
    (vandermondeTimePrimitive_continuous
      (fun t => intervalIntegrable_bounded_progressive β hβm βb hβb ω 0 (t:ℝ))).neg.sub
      ((continuous_stieltjesPrimitive (kL ω) (hkL ω) (hw ω)).sub
        (continuous_stieltjesPrimitive (kU ω) (hkU ω) (hw ω)))
  have hR0 (ω : Ω) : R 0 ω = 0 := by
    change -vandermondeTimePrimitive β 0 ω -
      stieltjesNetPrimitive (kL ω) (kU ω) (w · ω) 0 = 0
    simp only [vandermondeTimePrimitive_zero,neg_zero,stieltjesNetPrimitive,
      stieltjesPrimitive_zero,sub_zero]
  have hUB : ∀ᵐ ω ∂μ, ∀ t, ‖U t ω‖ ≤ ((L+L+(βb*T+(D*K+D*K)) : ℝ≥0):ℝ) := by
    filter_upwards [hRo.norm_sub_le] with ω hh t
    have hEq : U t ω = f (X t ω) - f (X 0 ω) + R t ω := by unfold U R; ring
    rw [hEq,NNReal.coe_add,NNReal.coe_add]
    have hR := hh t
    rw [hR0,sub_zero] at hR
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hfb _) (hfb _))) hR)
  refine ⟨{
    X := X
    M := M
    V := V
    U := U
    R := R
    initial := X 0
    initialTransformed := fun ω => -f (X 0 ω)
    Xadapted := hXa
    Vadapted := (vandermondeTimePrimitive_adapted hbp).add hKa
    Radapted := hRa
    Xcontinuous := ae_of_all _ hXc
    Vcontinuous := ae_of_all _ fun ω => (vandermondeTimePrimitive_continuous
      (fun t => intervalIntegrable_bounded_progressive b hbm Dr hbb ω 0 (t:ℝ))).add ((hkL ω).sub (hkU ω))
    Rcontinuous := ae_of_all _ hRc
    Mmartingale := hM
    Umartingale := hU
    Xbound := Bx
    Mbound := B
    Ubound := L+L+(βb*T+(D*K+D*K))
    XVbound := Dr*T+(K+K)
    URbound := βb*T+(D*K+D*K)
    Xbounded := hXb
    Mbounded := hMb
    Ubounded := hUB
    Vvariation := hJo.add hKo
    Rvariation := hRo
    equation := hXJ
    f := f
    smooth := hf
    fBound := L
    firstBound := D
    secondBound := E
    fBounded := hfb
    firstBounded := hf₁
    secondBounded := hf₂
    transformEquation := ae_of_all _ fun ω t => by
      unfold U R
      ring
    C := C
    clock := vandermondeTimePrimitive q
    rate := fun ω r => q r.toNNReal ω
    clockEquation := ae_of_all _ fun ω t => timePrimitive_eq_Ioc q t ω
    rateIntegrable := ae_of_all _ (intervalIntegrable_bounded_progressive q hqm C hQ)
    rateBounded := ae_of_all _ fun ω r => hqb r.toNNReal ω
    clockMartingale := hComp
    },rfl,rfl,rfl,rfl⟩

#print axioms boundedIntrinsicStieltjes_transformData

end ExactSolIPS
