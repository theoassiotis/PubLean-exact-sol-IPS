import RepulsiveWeakLampertiTransformConsumer
import IntrinsicTransformCovariationConsumer
import IntrinsicReflectedTransformDataConsumer

/-! Bounded transformation data for a stopped integrable repulsive drift.
The existing mixed covariation theorem applies directly to this package. -/

open Set Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExactSolIPS

/-- The accumulated cap for a bounded continuous weight times a drift. -/
theorem absolute_weightedPrimitive_le_of_absolute_cap
    (b : ℝ → ℝ) (hi : ∀ u v, IntervalIntegrable b volume u v)
    (w : ℝ≥0 → ℝ) (hw : Continuous w) (K D : ℝ≥0)
    (hK : ∀ t : ℝ≥0, (∫ r in Ioc (0 : ℝ) (t : ℝ), |b r|) ≤ (K : ℝ))
    (hD : ∀ t, ‖w t‖ ≤ (D : ℝ)) (t : ℝ≥0) :
    (∫ r in Ioc (0 : ℝ) (t : ℝ), |w r.toNNReal*b r|) ≤ (D : ℝ)*(K : ℝ) := by
  have hProd := (hi 0 t).continuousOn_mul (hw.comp continuous_real_toNNReal).continuousOn
  rw [← intervalIntegral.integral_of_le t.coe_nonneg]
  calc
    _ ≤ ∫ r in (0 : ℝ)..(t : ℝ), (D : ℝ)*|b r| :=
      intervalIntegral.integral_mono_on t.coe_nonneg hProd.abs ((hi 0 t).abs.const_mul _)
        (fun r _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hD _) (abs_nonneg _))
    _ = (D : ℝ)*(∫ r in Ioc (0 : ℝ) (t : ℝ), |b r|) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le t.coe_nonneg]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hK t) D.coe_nonneg

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {X M A J : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- Nonnegative constant multiplication preserves a mesh variation cap. -/
theorem HasBoundedMeshVariation.const_mul_nonneg {V : ℝ≥0 → Ω → ℝ} {K : ℝ≥0}
    (hV : HasBoundedMeshVariation μ V K) (c : ℝ≥0) :
    HasBoundedMeshVariation μ (fun t ω => (c : ℝ)*V t ω) (c*K) := by
  filter_upwards [hV] with ω h q hq n
  simp only [← mul_sub,abs_mul,abs_of_nonneg c.coe_nonneg,← Finset.mul_sum,NNReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (h q hq n) c.coe_nonneg

/-- Package actual intrinsic transforms for the joint covariance proof
using accumulated absolute drift and variance caps. -/
theorem intrinsicAbsoluteDriftCap_transformData
    (hM : Martingale M F μ) (hComp : Martingale (fun u => M u*M u-A u) F μ)
    (hXa : StronglyAdapted F X) (hXc : ∀ ω, Continuous (X · ω))
    (hJa : StronglyAdapted F J)
    (B Bx : ℝ≥0)
    (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (B : ℝ))
    (hXb : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω‖ ≤ (Bx : ℝ))
    {initial : Ω → ℝ}
    (hXJ : ∀ᵐ ω ∂μ, ∀ t, X t ω = initial ω+(J t ω+M t ω))
    (q b : ℝ≥0 → Ω → ℝ)
    (hqp : IsStronglyProgressive F q) (hbp : IsStronglyProgressive F b)
    (hA : ∀ᵐ ω ∂μ, ∀ t, A t ω = vandermondeTimePrimitive q t ω)
    (hi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (fun r => q r.toNNReal ω) volume u v)
    (C : ℝ≥0) (hcb : ∀ᵐ ω ∂μ, ∀ u, 0 ≤ q u ω ∧ q u ω ≤ (C : ℝ))
    (hJ : ∀ᵐ ω ∂μ, ∀ t, J t ω = vandermondeTimePrimitive b t ω)
    (hdi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (fun r => b r.toNNReal ω) volume u v)
    (K Q : ℝ≥0)
    (hK : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (∫ r in Ioc (0 : ℝ) (t : ℝ), |b r.toNNReal ω|) ≤ (K : ℝ))
    (hQ : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (∫ r in Ioc (0 : ℝ) (t : ℝ), |q r.toNNReal ω|) ≤ (Q : ℝ))
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (L D E : ℝ≥0)
    (hf₀ : ∀ x, ‖f x‖ ≤ (L : ℝ))
    (hf' : ∀ x, ‖deriv f x‖ ≤ (D : ℝ))
    (hf'' : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (E : ℝ)) :
    ∃ H : BoundedIntrinsicTransform μ F, H.X = X ∧ H.M = M ∧ H.f = f ∧
      H.U = fun t ω => f (X t ω)-f (X 0 ω)-
        vandermondeTimePrimitive (fun r ξ => deriv f (X r ξ)*b r ξ) t ω-
        (1/2 : ℝ)*vandermondeTimePrimitive (fun r ξ => iteratedDeriv 2 f (X r ξ)*q r ξ) t ω := by
  let V (t : ℝ≥0) (ω : Ω) := vandermondeTimePrimitive (fun r ξ => deriv f (X r ξ)*b r ξ) t ω
  let Z (t : ℝ≥0) (ω : Ω) := vandermondeTimePrimitive (fun r ξ => iteratedDeriv 2 f (X r ξ)*q r ξ) t ω
  let R (t : ℝ≥0) (ω : Ω) := -V t ω-(1/2 : ℝ)*Z t ω
  let U (t : ℝ≥0) (ω : Ω) := f (X t ω)-f (X 0 ω)-V t ω-(1/2 : ℝ)*Z t ω
  let K' : ℝ≥0 := D*K+(1/2 : ℝ≥0)*(E*Q)
  have hFirst : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hSecond : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  have hPrim (g : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
      vandermondeTimePrimitive g t ω = timeIntegralPrimitive (fun r => g r.toNNReal ω) t :=
    intervalIntegral.integral_of_le t.coe_nonneg
  have hVInt : ∀ᵐ ω ∂μ, ∀ u v,
      IntervalIntegrable (fun r => deriv f (X r.toNNReal ω)*b r.toNNReal ω) volume u v :=
    hdi.mono fun ω h u v => (h u v).continuousOn_mul
      (hFirst.comp ((hXc ω).comp continuous_real_toNNReal)).continuousOn
  have hZInt : ∀ᵐ ω ∂μ, ∀ u v,
      IntervalIntegrable (fun r => iteratedDeriv 2 f (X r.toNNReal ω)*q r.toNNReal ω) volume u v :=
    hi.mono fun ω h u v => (h u v).continuousOn_mul
      (hSecond.comp ((hXc ω).comp continuous_real_toNNReal)).continuousOn
  have hVK : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (∫ r in Ioc (0 : ℝ) (t : ℝ), |deriv f (X r.toNNReal ω)*b r.toNNReal ω|) ≤ ((D*K : ℝ≥0) : ℝ) := by
    filter_upwards [hdi,hK] with ω hi hk t
    exact absolute_weightedPrimitive_le_of_absolute_cap _ hi _ (hFirst.comp (hXc ω)) K D hk (fun _ => hf' _) t
  have hZQ : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (∫ r in Ioc (0 : ℝ) (t : ℝ), |iteratedDeriv 2 f (X r.toNNReal ω)*q r.toNNReal ω|) ≤ ((E*Q : ℝ≥0) : ℝ) := by
    filter_upwards [hi,hQ] with ω hi hq t
    exact absolute_weightedPrimitive_le_of_absolute_cap _ hi _ (hSecond.comp (hXc ω)) Q E hq (fun _ => hf'' _) t
  have hJVar := HasBoundedMeshVariation.of_absolute_drift_cap (fun ω r => b r.toNNReal ω)
    (hJ.mono fun ω h t => (h t).trans (hPrim b t ω)) hdi K hK
  have hVVar : HasBoundedMeshVariation μ V (D*K) :=
    HasBoundedMeshVariation.of_absolute_drift_cap _ (ae_of_all _ fun ω t => hPrim _ t ω) hVInt _ hVK
  have hZVar : HasBoundedMeshVariation μ Z (E*Q) :=
    HasBoundedMeshVariation.of_absolute_drift_cap _ (ae_of_all _ fun ω t => hPrim _ t ω) hZInt _ hZQ
  have hRVar : HasBoundedMeshVariation μ R K' := by
    exact hVVar.neg.add (hZVar.const_mul_nonneg (1/2)).neg
  have hVa : StronglyAdapted F V := vandermondeTimePrimitive_adapted
    ((vandermondeState_isStronglyProgressive hXa hXc hFirst.measurable).mul hbp)
  have hZa : StronglyAdapted F Z := vandermondeTimePrimitive_adapted
    ((vandermondeState_isStronglyProgressive hXa hXc hSecond.measurable).mul hqp)
  have hU : Martingale U F μ := intrinsicAbsoluteDriftCap_transform_martingale hM hComp hXa hXc hJa B Bx
    hMb hXb hXJ q b hqp hbp hA hi C hcb hJ hdi K hK f hf L D E hf₀ hf' hf''
  have hRc : ∀ᵐ ω ∂μ, Continuous (R · ω) := by
    filter_upwards [hVInt,hZInt] with ω hv hz
    change Continuous (fun t => -vandermondeTimePrimitive (fun r ξ => deriv f (X r ξ)*b r ξ) t ω-
      (1/2 : ℝ)*vandermondeTimePrimitive (fun r ξ => iteratedDeriv 2 f (X r ξ)*q r ξ) t ω)
    simp_rw [hPrim]
    exact (timeIntegralPrimitive_continuous _ hv).neg.sub ((timeIntegralPrimitive_continuous _ hz).const_mul _)
  have hR0 (ω : Ω) : R 0 ω = 0 := by simp [R,V,Z,vandermondeTimePrimitive_zero]
  have hUB : ∀ᵐ ω ∂μ, ∀ t, ‖U t ω‖ ≤ ((L+L+K' : ℝ≥0) : ℝ) := by
    filter_upwards [hRVar.norm_sub_le] with ω hr t
    have hEq : U t ω = f (X t ω)-f (X 0 ω)+R t ω := by dsimp [U,R]; ring
    rw [hEq,NNReal.coe_add,NNReal.coe_add]
    have hR := hr t
    rw [hR0,sub_zero] at hR
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hf₀ _) (hf₀ _))) hR)
  refine ⟨{
    X := X
    M := M
    V := J
    U := U
    R := R
    initial := initial
    initialTransformed := fun ω => -f (X 0 ω)
    Xadapted := hXa
    Vadapted := hJa
    Radapted := hVa.neg.sub (fun t => (hZa t).const_mul _)
    Xcontinuous := ae_of_all _ hXc
    Vcontinuous := ?_
    Rcontinuous := hRc
    Mmartingale := hM
    Umartingale := hU
    Xbound := Bx
    Mbound := B
    Ubound := L+L+K'
    XVbound := K
    URbound := K'
    Xbounded := hXb
    Mbounded := hMb
    Ubounded := hUB
    Vvariation := hJVar
    Rvariation := hRVar
    equation := hXJ
    f := f
    smooth := hf
    fBound := L
    firstBound := D
    secondBound := E
    fBounded := hf₀
    firstBounded := hf'
    secondBounded := hf''
    transformEquation := ae_of_all _ fun ω t => by dsimp only [U,R]; ring
    C := C
    clock := A
    rate := fun ω r => q r.toNNReal ω
    clockEquation := hA.mono fun ω h t => (h t).trans (hPrim q t ω)
    rateIntegrable := hi
    rateBounded := hcb.mono fun _ h r => h r.toNNReal
    clockMartingale := hComp
  },rfl,rfl,rfl,rfl⟩
  filter_upwards [hJ,hdi] with ω hj hi
  have he : (J · ω) = fun t => timeIntegralPrimitive (fun r => b r.toNNReal ω) t := funext fun t =>
    (hj t).trans (hPrim b t ω)
  rw [he]
  exact timeIntegralPrimitive_continuous _ hi

#print axioms intrinsicAbsoluteDriftCap_transformData
end ExactSolIPS
