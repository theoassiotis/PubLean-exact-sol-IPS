import IntrinsicCrossGridConsumer
import IntrinsicVariationControlConsumer
import IntrinsicCovariationShiftConsumer

/-! The mixed bracket of two intrinsic scalar transforms. The weight
contains the product of their derivatives and the original exact clock. -/

open Filter Function MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ}

/-- Readouts of a bounded scalar localization and its transformed
martingale. The two finite-variation parts can be singular. -/
structure BoundedIntrinsicTransform (μ : Measure Ω) (F : Filtration ℝ≥0 mΩ) where
  X : ℝ≥0 → Ω → ℝ
  M : ℝ≥0 → Ω → ℝ
  V : ℝ≥0 → Ω → ℝ
  U : ℝ≥0 → Ω → ℝ
  R : ℝ≥0 → Ω → ℝ
  initial : Ω → ℝ
  initialTransformed : Ω → ℝ
  Xadapted : StronglyAdapted F X
  Vadapted : StronglyAdapted F V
  Radapted : StronglyAdapted F R
  Xcontinuous : ∀ᵐ ω ∂μ, Continuous (X · ω)
  Vcontinuous : ∀ᵐ ω ∂μ, Continuous (V · ω)
  Rcontinuous : ∀ᵐ ω ∂μ, Continuous (R · ω)
  Mmartingale : Martingale M F μ
  Umartingale : Martingale U F μ
  Xbound : ℝ≥0
  Mbound : ℝ≥0
  Ubound : ℝ≥0
  XVbound : ℝ≥0
  URbound : ℝ≥0
  Xbounded : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω‖ ≤ (Xbound:ℝ)
  Mbounded : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (Mbound:ℝ)
  Ubounded : ∀ᵐ ω ∂μ, ∀ t, ‖U t ω‖ ≤ (Ubound:ℝ)
  Vvariation : HasBoundedMeshVariation μ V XVbound
  Rvariation : HasBoundedMeshVariation μ R URbound
  equation : ∀ᵐ ω ∂μ, ∀ t, X t ω = initial ω + (V t ω + M t ω)
  f : ℝ → ℝ
  smooth : ContDiff ℝ 2 f
  fBound : ℝ≥0
  firstBound : ℝ≥0
  secondBound : ℝ≥0
  fBounded : ∀ z, ‖f z‖ ≤ (fBound:ℝ)
  firstBounded : ∀ z, ‖deriv f z‖ ≤ (firstBound:ℝ)
  secondBounded : ∀ z, ‖iteratedDeriv 2 f z‖ ≤ (secondBound:ℝ)
  transformEquation : ∀ᵐ ω ∂μ, ∀ t, U t ω = initialTransformed ω + (R t ω + f (X t ω))
  C : ℝ≥0
  clock : ℝ≥0 → Ω → ℝ
  rate : Ω → ℝ → ℝ
  clockEquation : ∀ᵐ ω ∂μ, ∀ t, clock t ω = timeIntegralPrimitive (rate ω) t
  rateIntegrable : ∀ᵐ ω ∂μ, ∀ r q, IntervalIntegrable (rate ω) volume r q
  rateBounded : ∀ᵐ ω ∂μ, ∀ r, 0 ≤ rate ω r ∧ rate ω r ≤ (C:ℝ)
  clockMartingale : Martingale (fun t => M t*M t-clock t) F μ

namespace BoundedIntrinsicTransform

variable (H : BoundedIntrinsicTransform μ F)

def fPath (t : ℝ≥0) (ω : Ω) : ℝ := H.f (H.X t ω)

def dPath (t : ℝ≥0) (ω : Ω) : ℝ := deriv H.f (H.X t ω)

omit [IsProbabilityMeasure μ] in
theorem dPath_adapted : StronglyAdapted F H.dPath := by
  have hc : Continuous (deriv H.f) := by
    simpa only [iteratedDeriv_one] using H.smooth.continuous_iteratedDeriv 1 (by norm_num)
  exact fun t => hc.comp_stronglyMeasurable (H.Xadapted t)

omit [IsProbabilityMeasure μ] in
theorem dPath_aeContinuous : ∀ᵐ ω ∂μ, Continuous (H.dPath · ω) := by
  have hc : Continuous (deriv H.f) := by
    simpa only [iteratedDeriv_one] using H.smooth.continuous_iteratedDeriv 1 (by norm_num)
  exact H.Xcontinuous.mono fun _ h => hc.comp h

theorem X₂ (t : ℝ≥0) : MemLp (H.X t) 2 μ :=
  MemLp.of_bound ((H.Xadapted t).mono (F.le t)).aestronglyMeasurable H.Xbound
    (H.Xbounded.mono fun _ h => h t)

theorem M₂ (t : ℝ≥0) : MemLp (H.M t) 2 μ :=
  MemLp.of_bound ((H.Mmartingale.stronglyMeasurable t).mono (F.le t)).aestronglyMeasurable H.Mbound
    (H.Mbounded.mono fun _ h => h t)

theorem U₂ (t : ℝ≥0) : MemLp (H.U t) 2 μ :=
  MemLp.of_bound ((H.Umartingale.stronglyMeasurable t).mono (F.le t)).aestronglyMeasurable H.Ubound
    (H.Ubounded.mono fun _ h => h t)

theorem F₂ (t : ℝ≥0) : MemLp (H.fPath t) 2 μ :=
  MemLp.of_bound (H.smooth.continuous.comp_aestronglyMeasurable (H.X₂ t).aestronglyMeasurable)
    H.fBound (ae_of_all _ fun _ => H.fBounded _)

theorem meshM₂ (T : ℝ≥0) (n : ℕ) : MemLp (uniformMeshSquare H.M T n) 2 μ :=
  memLp_uniformMeshSquare_of_bounded H.M (fun t => (H.M₂ t).aestronglyMeasurable) H.Mbound H.Mbounded T n

theorem meshX₂ (T : ℝ≥0) (n : ℕ) : MemLp (uniformMeshSquare H.X T n) 2 μ :=
  memLp_uniformMeshSquare_of_bounded H.X (fun t => (H.X₂ t).aestronglyMeasurable) H.Xbound H.Xbounded T n

theorem meshF₂ (T : ℝ≥0) (n : ℕ) : MemLp (uniformMeshSquare H.fPath T n) 2 μ :=
  memLp_uniformMeshSquare_of_bounded H.fPath (fun t => (H.F₂ t).aestronglyMeasurable) H.fBound
    (ae_of_all _ fun _ _ => H.fBounded _) T n

def meshMbound (T : ℝ≥0) : ℝ≥0 := 8*H.Mbound^4+8*H.Mbound^2*(H.C*T)

def meshXbound (T : ℝ≥0) : ℝ≥0 := 8*H.meshMbound T+8*(H.XVbound^2)^2

def meshFbound (T : ℝ≥0) : ℝ≥0 := H.firstBound^4 * H.meshXbound T

theorem meshM_bounded (T : ℝ≥0) (n : ℕ) :
    (∫ ω, (uniformMeshSquare H.M T n ω)^2 ∂μ) ≤ (H.meshMbound T : ℝ) :=
  boundedIntrinsicMartingale_uniformQuadraticSum_bound H.Mmartingale H.clockMartingale
    H.Mbound H.Mbounded H.rate H.clockEquation H.rateIntegrable H.C H.rateBounded T n

theorem meshX_bounded (T : ℝ≥0) (n : ℕ) :
    (∫ ω, (uniformMeshSquare H.X T n ω)^2 ∂μ) ≤ (H.meshXbound T : ℝ) :=
  integral_sq_uniformQuadraticSum_finiteVariation_le H.X H.M H.V T n (H.meshMbound T)
    (H.XVbound^2) H.equation (H.Vvariation.square_le T n) (H.meshM₂ T n) (H.meshM_bounded T n)

theorem meshF_bounded (T : ℝ≥0) (n : ℕ) :
    (∫ ω, (uniformMeshSquare H.fPath T n ω)^2 ∂μ) ≤ (H.meshFbound T : ℝ) := by
  have hLip : LipschitzWith H.firstBound H.f := lipschitzWith_of_nnnorm_deriv_le
    (H.smooth.differentiable (by norm_num)) (fun x => NNReal.coe_le_coe.mp (H.firstBounded x))
  have hc (ω : Ω) : uniformMeshSquare H.fPath T n ω ≤
      (H.firstBound:ℝ)^2 * uniformMeshSquare H.X T n ω := by
    unfold uniformMeshSquare brownianQuadraticSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    let x := H.X (uniformItoTime T n (j+1)) ω
    let y := H.X (uniformItoTime T n j) ω
    have h : |H.f x-H.f y| ≤ (H.firstBound:ℝ)*|x-y| := by
      simpa only [Real.dist_eq] using hLip.dist_le_mul x y
    change (H.f x-H.f y)^2 ≤ (H.firstBound:ℝ)^2*(x-y)^2
    rw [← sq_abs (H.f x-H.f y),← sq_abs (x-y),← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hi : Integrable (fun ω => (uniformMeshSquare H.X T n ω)^2) μ := by
    simpa only [pow_two,Pi.mul_def] using (H.meshX₂ T n).integrable_mul (H.meshX₂ T n)
  calc
    _ ≤ ∫ ω, (H.firstBound:ℝ)^4*(uniformMeshSquare H.X T n ω)^2 ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hi.const_mul _)
      exact ae_of_all _ fun ω => by
        have h := pow_le_pow_left₀ (uniformMeshSquare_nonneg _ _ _ _) (hc ω) 2
        convert h using 1
        ring
    _ = (H.firstBound:ℝ)^4*(∫ ω, (uniformMeshSquare H.X T n ω)^2 ∂μ) := integral_const_mul _ _
    _ ≤ _ := by
      simp only [meshFbound,NNReal.coe_mul,NNReal.coe_pow]
      exact mul_le_mul_of_nonneg_left (H.meshX_bounded T n) (by positivity)

/-- Deterministic time shifts preserve the bounded transform readouts. -/
def shift (s : ℝ≥0) : BoundedIntrinsicTransform μ (intrinsicShiftedFiltration F s) where
  X t := H.X (s+t)
  M t := H.M (s+t)
  V t := H.V (s+t)-H.V s
  U t := H.U (s+t)
  R t := H.R (s+t)-H.R s
  initial ω := H.initial ω+H.V s ω
  initialTransformed ω := H.initialTransformed ω+H.R s ω
  Xadapted t := H.Xadapted (s+t)
  Vadapted t := (H.Vadapted (s+t)).sub ((H.Vadapted s).mono (F.mono le_self_add))
  Radapted t := (H.Radapted (s+t)).sub ((H.Radapted s).mono (F.mono le_self_add))
  Xcontinuous := H.Xcontinuous.mono fun _ h => h.comp (continuous_const.add continuous_id)
  Vcontinuous := H.Vcontinuous.mono fun _ h => (h.comp (continuous_const.add continuous_id)).sub continuous_const
  Rcontinuous := H.Rcontinuous.mono fun _ h => (h.comp (continuous_const.add continuous_id)).sub continuous_const
  Mmartingale := martingale_shift_intrinsic H.Mmartingale s
  Umartingale := martingale_shift_intrinsic H.Umartingale s
  Xbound := H.Xbound
  Mbound := H.Mbound
  Ubound := H.Ubound
  XVbound := H.XVbound
  URbound := H.URbound
  Xbounded := H.Xbounded.mono fun _ h t => h (s+t)
  Mbounded := H.Mbounded.mono fun _ h t => h (s+t)
  Ubounded := H.Ubounded.mono fun _ h t => h (s+t)
  Vvariation := H.Vvariation.shift s
  Rvariation := H.Rvariation.shift s
  equation := H.equation.mono fun ω h t => by
    change H.X (s+t) ω = H.initial ω+H.V s ω+(H.V (s+t) ω-H.V s ω+H.M (s+t) ω)
    rw [h (s+t)]
    ring
  f := H.f
  smooth := H.smooth
  fBound := H.fBound
  firstBound := H.firstBound
  secondBound := H.secondBound
  fBounded := H.fBounded
  firstBounded := H.firstBounded
  secondBounded := H.secondBounded
  transformEquation := H.transformEquation.mono fun ω h t => by
    change H.U (s+t) ω = H.initialTransformed ω+H.R s ω+
      (H.R (s+t) ω-H.R s ω+H.f (H.X (s+t) ω))
    rw [h (s+t)]
    ring
  C := H.C
  clock t := H.clock (s+t)-H.clock s
  rate ω r := H.rate ω (r+(s:ℝ))
  clockEquation := timeIntegralPrimitive_comp_sub H.clock H.rate H.clockEquation H.rateIntegrable s
  rateIntegrable := intervalIntegrable_rate_translate H.rate H.rateIntegrable s
  rateBounded := H.rateBounded.mono fun _ h r => h _
  clockMartingale := martingale_compensatedProduct_shift_intrinsic H.Mmartingale H.Mmartingale
    H.M₂ H.M₂ H.clockMartingale s


private def mixedSum (X Y W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (n+1), W (uniformItoTime T n j) ω *
    (uniformMeshIncrement X T n j ω * uniformMeshIncrement Y T n j ω)

/-- Unweighted transformed mixed sums converge to the original clock
weighted by the two first derivatives. -/
theorem mixedLimit_at_zero (H' : BoundedIntrinsicTransform μ F)
    (A : ℝ≥0 → Ω → ℝ) (γ : Ω → ℝ → ℝ) (C : ℝ≥0)
    (hA : Martingale (fun t => H.M t*H'.M t-A t) F μ)
    (hAe : ∀ᵐ ω ∂μ, ∀ t, A t ω = timeIntegralPrimitive (γ ω) t)
    (hi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (γ ω) volume u v)
    (hb : ∀ᵐ ω ∂μ, ∀ r, ‖γ ω r‖ ≤ (C:ℝ))
    (T : ℝ≥0) (E : Set Ω) (hE : MeasurableSet[F 0] E) :
    Tendsto (fun n => ∫ ω in E, ∑ j ∈ Finset.range (n+1),
      uniformMeshIncrement H.U T n j ω * uniformMeshIncrement H'.U T n j ω ∂μ) atTop
      (𝓝 (∫ ω in E, (∫ r in Ioc (0:ℝ) (T:ℝ),
        (H.dPath r.toNNReal ω*H'.dPath r.toNNReal ω)*γ ω r) ∂μ)) := by
  let W (t : ℝ≥0) (ω : Ω) := H.dPath t ω*H'.dPath t ω
  let Wa : ℝ≥0 := H.firstBound*H'.firstBound
  let wm (_ : ℝ≥0) (_ : Ω) : ℝ := 1
  have hWa : StronglyAdapted F W := fun t => (H.dPath_adapted t).mul (H'.dPath_adapted t)
  have hWm (t : ℝ≥0) : AEStronglyMeasurable (W t) μ :=
    ((hWa t).mono (F.le t)).aestronglyMeasurable
  have hWb : ∀ᵐ ω ∂μ, ∀ t, ‖W t ω‖ ≤ (Wa:ℝ) := ae_of_all _ fun ω t => by
    unfold W Wa
    rw [norm_mul,NNReal.coe_mul]
    exact mul_le_mul (H.firstBounded _) (H'.firstBounded _) (norm_nonneg _) H.firstBound.coe_nonneg
  have hWc : ∀ᵐ ω ∂μ, Continuous (W · ω) := by
    filter_upwards [H.dPath_aeContinuous,H'.dPath_aeContinuous] with ω h h'
    exact h.mul h'
  have hwmb : ∀ᵐ ω ∂μ, ∀ t, ‖wm t ω‖ ≤ ((1 : ℝ≥0) : ℝ) := ae_of_all _ fun _ _ => by simp [wm]
  have hwmm (t : ℝ≥0) : AEStronglyMeasurable (wm t) μ := aestronglyMeasurable_const
  have stepDiff (X Y V Z P Q : ℝ≥0 → Ω → ℝ) (n : ℕ)
      (hX : ∀ t, MemLp (X t) 2 μ) (hY : ∀ t, MemLp (Y t) 2 μ)
      (hV : ∀ t, MemLp (V t) 2 μ) (hZ : ∀ t, MemLp (Z t) 2 μ)
      (B₁ B₂ : ℝ≥0)
      (hPm : ∀ t, AEStronglyMeasurable (P t) μ) (hQm : ∀ t, AEStronglyMeasurable (Q t) μ)
      (hPb : ∀ᵐ ω ∂μ, ∀ t, ‖P t ω‖ ≤ (B₁:ℝ))
      (hQb : ∀ᵐ ω ∂μ, ∀ t, ‖Q t ω‖ ≤ (B₂:ℝ)) :
    (∫ ω in E, (∑ j ∈ Finset.range (n+1),
      (P (uniformItoTime T n j) ω*(uniformMeshIncrement X T n j ω*uniformMeshIncrement Y T n j ω) -
      Q (uniformItoTime T n j) ω*(uniformMeshIncrement V T n j ω*uniformMeshIncrement Z T n j ω))) ∂μ) =
      (∫ ω in E, mixedSum X Y P T n ω ∂μ)-(∫ ω in E, mixedSum V Z Q T n ω ∂μ) := by
    simp only [mixedSum,Finset.sum_sub_distrib]
    exact integral_sub (integrable_uniformWeightedMixedSum hX hY hPm B₁ hPb T n).restrict
      (integrable_uniformWeightedMixedSum hV hZ hQm B₂ hQb T n).restrict
  have hUV (n : ℕ) := stepDiff H.U H'.U H.fPath H'.fPath wm wm n H.U₂ H'.U₂ H.F₂ H'.F₂
    1 1 hwmm hwmm hwmb hwmb
  have hFX (n : ℕ) := stepDiff H.fPath H'.fPath H.X H'.X wm W n H.F₂ H'.F₂ H.X₂ H'.X₂
    1 Wa hwmm hWm hwmb hWb
  have hXM (n : ℕ) := stepDiff H.X H'.X H.M H'.M W W n H.X₂ H'.X₂ H.M₂ H'.M₂
    Wa Wa hWm hWm hWb hWb
  have h₁ := setIntegral_uniformMixedPerturbation_tendsto_zero H.U H'.U H.fPath H'.fPath
    H.R H'.R wm T 1 (H.URbound^2) (H'.URbound^2) (H.meshFbound T) (H'.meshFbound T)
    H.transformEquation H'.transformEquation
    (fun t => (H.U₂ t).aestronglyMeasurable) (fun t => (H'.U₂ t).aestronglyMeasurable)
    (fun t => (H.F₂ t).aestronglyMeasurable) (fun t => (H'.F₂ t).aestronglyMeasurable)
    H.U₂ H'.U₂ H.F₂ H'.F₂
    (fun t => ((H.Radapted t).mono (F.le t)).aestronglyMeasurable)
    (fun t => ((H'.Radapted t).mono (F.le t)).aestronglyMeasurable) hwmm hwmb
    (H.Rvariation.square_le T) (H'.Rvariation.square_le T)
    (H.Rvariation.square_tendsto_zero H.Rcontinuous T) (H'.Rvariation.square_tendsto_zero H'.Rcontinuous T)
    (H.meshF₂ T) (H'.meshF₂ T) (H.meshF_bounded T) (H'.meshF_bounded T) E
  have h₂ := setIntegral_uniformMixedTransform_tendsto_zero H.X H'.X
    (fun t => (H.X₂ t).aestronglyMeasurable) (fun t => (H'.X₂ t).aestronglyMeasurable)
    H.Xcontinuous H'.Xcontinuous H.Xbound H'.Xbound H.Xbounded H'.Xbounded T
    (H.meshXbound T) (H'.meshXbound T) (H.meshX₂ T) (H'.meshX₂ T)
    (H.meshX_bounded T) (H'.meshX_bounded T)
    H.f H'.f H.smooth H'.smooth H.firstBound H'.firstBound H.secondBound H'.secondBound
    H.firstBounded H'.firstBounded H.secondBounded H'.secondBounded E
  have h₃ := setIntegral_uniformMixedPerturbation_tendsto_zero H.X H'.X H.M H'.M
    H.V H'.V W T Wa (H.XVbound^2) (H'.XVbound^2) (H.meshMbound T) (H'.meshMbound T)
    H.equation H'.equation
    (fun t => (H.X₂ t).aestronglyMeasurable) (fun t => (H'.X₂ t).aestronglyMeasurable)
    (fun t => (H.M₂ t).aestronglyMeasurable) (fun t => (H'.M₂ t).aestronglyMeasurable)
    H.X₂ H'.X₂ H.M₂ H'.M₂
    (fun t => ((H.Vadapted t).mono (F.le t)).aestronglyMeasurable)
    (fun t => ((H'.Vadapted t).mono (F.le t)).aestronglyMeasurable) hWm hWb
    (H.Vvariation.square_le T) (H'.Vvariation.square_le T)
    (H.Vvariation.square_tendsto_zero H.Vcontinuous T) (H'.Vvariation.square_tendsto_zero H'.Vcontinuous T)
    (H.meshM₂ T) (H'.meshM₂ T) (H.meshM_bounded T) (H'.meshM_bounded T) E
  have h₄ := setIntegral_uniformWeightedMixedSum_tendsto H.Mmartingale H'.Mmartingale H.M₂ H'.M₂
    hA hWa hWc Wa hWb γ hAe hi C hb T E hE
  have g₁ : Tendsto (fun n => (∫ ω in E, mixedSum H.U H'.U wm T n ω ∂μ) -
      ∫ ω in E, mixedSum H.fPath H'.fPath wm T n ω ∂μ) atTop (𝓝 0) := by
    simpa only [← hUV,wm,one_mul] using h₁
  have g₂ : Tendsto (fun n => (∫ ω in E, mixedSum H.fPath H'.fPath wm T n ω ∂μ) -
      ∫ ω in E, mixedSum H.X H'.X W T n ω ∂μ) atTop (𝓝 0) := by
    refine h₂.congr fun n => ?_
    have he : H.fPath = (fun t ω => H.f (H.X t ω)) := rfl
    have he' : H'.fPath = (fun t ω => H'.f (H'.X t ω)) := rfl
    simpa only [wm,one_mul,W,dPath,mixedSum,he,he'] using hFX n
  have g₃ : Tendsto (fun n => (∫ ω in E, mixedSum H.X H'.X W T n ω ∂μ) -
      ∫ ω in E, mixedSum H.M H'.M W T n ω ∂μ) atTop (𝓝 0) := by
    simpa only [← hXM,mul_sub] using h₃
  have g₄ : Tendsto (fun n => ∫ ω in E, mixedSum H.M H'.M W T n ω ∂μ) atTop
      (𝓝 (∫ ω in E, (∫ r in Ioc (0:ℝ) (T:ℝ), W r.toNNReal ω*γ ω r) ∂μ)) := h₄
  have hh := ((g₁.add g₂).add g₃).add g₄
  simp only [zero_add] at hh
  refine hh.congr fun n => ?_
  simp only [W,mixedSum,wm,one_mul]
  ring

/-- The exact transformed covariance survives continuous finite-variation
corrections in both coordinates, on the same filtration. -/
theorem martingale_compensatedProduct (H' : BoundedIntrinsicTransform μ F)
    (A L : ℝ≥0 → Ω → ℝ) (γ : Ω → ℝ → ℝ) (C : ℝ≥0)
    (hA : Martingale (fun t => H.M t*H'.M t-A t) F μ)
    (hAe : ∀ᵐ ω ∂μ, ∀ t, A t ω = timeIntegralPrimitive (γ ω) t)
    (hi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (γ ω) volume u v)
    (hb : ∀ᵐ ω ∂μ, ∀ r, ‖γ ω r‖ ≤ (C:ℝ))
    (hLa : StronglyAdapted F L) (hLi : ∀ t, Integrable (L t) μ)
    (hL : ∀ᵐ ω ∂μ, ∀ t, L t ω =
      timeIntegralPrimitive (fun r => H.dPath r.toNNReal ω*H'.dPath r.toNNReal ω*γ ω r) t)
    (hLint : ∀ᵐ ω ∂μ, ∀ r q, IntervalIntegrable
      (fun v => H.dPath v.toNNReal ω*H'.dPath v.toNNReal ω*γ ω v) volume r q) :
    Martingale (fun t => H.U t*H'.U t-L t) F μ := by
  apply martingale_compensatedProduct_of_uniformMixedLimit H.Umartingale H'.Umartingale
    H.U₂ H'.U₂ H.Ubound H'.Ubound H.Ubounded H'.Ubounded hLa hLi
  intro s t hst E hE
  let A' (r : ℝ≥0) := A (s+r)-A s
  let γ' (ω : Ω) (r : ℝ) := γ ω (r+(s:ℝ))
  have hA' := martingale_compensatedProduct_shift_intrinsic H.Mmartingale H'.Mmartingale H.M₂ H'.M₂ hA s
  have hE' : MeasurableSet[intrinsicShiftedFiltration F s 0] E := intrinsicShiftedFiltration_zero F s ▸ hE
  have ht := (H.shift s).mixedLimit_at_zero (H'.shift s) A' γ' C hA'
    (timeIntegralPrimitive_comp_sub A γ hAe hi s) (intervalIntegrable_rate_translate γ hi s)
    (hb.mono fun _ h r => h _) (t-s) E hE'
  have he (ω : Ω) : (∫ r in Ioc (0:ℝ) ((t-s : ℝ≥0):ℝ),
      ((H.shift s).dPath r.toNNReal ω*(H'.shift s).dPath r.toNNReal ω)*γ' ω r) =
      ∫ r in Ioc (s:ℝ) (t:ℝ), (H.dPath r.toNNReal ω*H'.dPath r.toNNReal ω)*γ ω r := by
    simpa only [dPath,shift,γ',add_tsub_cancel_of_le hst] using
      setIntegral_shift_rate (fun r => H.dPath r ω*H'.dPath r ω) (γ ω) s (t-s)
  have hL' : (∫ ω in E, (∫ r in Ioc (s:ℝ) (t:ℝ),
      (H.dPath r.toNNReal ω*H'.dPath r.toNNReal ω)*γ ω r) ∂μ) =
      ∫ ω in E, L t ω-L s ω ∂μ := by
    apply integral_congr_ae
    apply ae_restrict_of_ae
    filter_upwards [hL,hLint] with ω hω hI
    rw [hω,hω,timeIntegralPrimitive_increment _ hI _ _ hst]
  simp only [he, hL'] at ht
  exact ht

end BoundedIntrinsicTransform

#print axioms BoundedIntrinsicTransform.martingale_compensatedProduct

end ExactSolIPS
