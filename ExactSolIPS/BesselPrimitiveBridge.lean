module

public import ExactSolIPS.BesselBoundary
public import ExactSolIPS.BesselStanding
public import ExactSolIPS.RightPrimitiveMirror

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Topology

namespace ExactSolIPS

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The signed upper primitive written with the ordinary nonnegative
polynomial kernel, with its two arguments reversed. -/
theorem rightIntegral_eq_signed_kernel (I : Interval) {m : ℕ} (hm : 0 < m)
    (f : ℝ → ℝ) (x : ℝ) :
    rightIntegral I m f x = (-1 : ℝ)^m *
      ∫ u in I.carrier, leftIntegralKernel m u x * f u := by
  have hEq : (fun u => leftIntegralKernel m u x * f u) =
      (Ioi x).indicator (fun u => (u-x)^(m-1) / ((m-1).factorial : ℝ) * f u) := by
    funext u
    by_cases h : x < u <;> simp [leftIntegralKernel,h]
  rw [hEq,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  simp only [rightIntegral,hm.ne',ite_false,inter_comm]

/-- The absolute moment needed for the reversed upper-tail triangle. -/
private theorem integrable_upperTailKernel {I : Interval} {f : ℝ → ℝ}
    (hf : PolynomialWeightIntegrable I f) (m : ℕ) (x : ℝ) :
    IntegrableOn (fun u => leftIntegralKernel m u x * f u) I.carrier volume := by
  have h := (hf.polynomial_mul
    ((X-C x)^(m-1) * C (1 / ((m-1).factorial : ℝ)))).indicator (measurableSet_Ioi (a := x))
  convert h using 1
  funext u
  by_cases hu : x < u <;> simp [leftIntegralKernel,hu,div_eq_mul_inv,mul_comm]

/-- The literal upper-tail triangle is absolutely integrable, and its
integral gives the upper-primitive composition in Lemma 4.15. -/
private theorem PolynomialWeightIntegrable.rightIntegral_comp_one_data
    {I : Interval} {f : ℝ → ℝ} (hf : PolynomialWeightIntegrable I f)
    (k : ℕ) (x : ℝ) (hx : x ∈ I.carrier) :
    IntegrableOn (fun u => leftIntegralKernel (k+1) u x * rightIntegral I 1 f u) I.carrier volume ∧
      rightIntegral I (k+1) (rightIntegral I 1 f) x = rightIntegral I (k+2) f x := by
  let μ := (volume : Measure ℝ).restrict I.carrier
  let T (w : ℝ × ℝ) := leftIntegralKernel (k+1) w.1 x *
    leftIntegralKernel 1 w.2 w.1 * f w.2
  have hScalar (u : ℝ) (hu : u ∈ I.carrier) :
      (∫ v in I.carrier, ‖T (v,u)‖) = ‖leftIntegralKernel (k+2) u x * f u‖ := by
    have hEq : (fun v => T (v,u)) = (Ioo x u).indicator
        (fun v => (v-x)^k / (k.factorial : ℝ) * f u) := by
      funext v
      by_cases hxv : x < v <;> by_cases hvu : v < u <;>
        simp [T,leftIntegralKernel,hxv,hvu,Set.indicator, and_comm]
    simp_rw [show ∀ v, T (v,u) = (Ioo x u).indicator
      (fun v => (v-x)^k / (k.factorial : ℝ) * f u) v from congrFun hEq,
      norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo]
    have hInside : Ioo x u ⊆ I.carrier := I.Ioo_subset_carrier hx hu
    rw [inter_eq_left.mpr hInside]
    by_cases hxu : x < u
    · have hNorm (v : ℝ) (hv : v ∈ Ioo x u) :
          ‖(v-x)^k / (k.factorial : ℝ) * f u‖ =
            (v-x)^k / (k.factorial : ℝ) * ‖f u‖ := by
        rw [norm_mul,Real.norm_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hv.1.le) _) (by positivity))]
      rw [setIntegral_congr_fun measurableSet_Ioo hNorm,integral_mul_const,
        integral_Ioo_shifted_power x u hxu k]
      simp [leftIntegralKernel,hxu,norm_mul,Real.norm_of_nonneg (by positivity :
        0 ≤ (u-x)^(k+1) / ((k+1).factorial : ℝ))]
    · rw [Ioo_eq_empty_of_le (le_of_not_gt hxu)]
      simp [leftIntegralKernel,hxu]
  have hMeas : AEStronglyMeasurable T (μ.prod μ) := by
    have hF : AEStronglyMeasurable f μ := by
      simpa only [pow_zero,one_mul] using (hf 0).aestronglyMeasurable
    have hK : Measurable (fun w : ℝ × ℝ => leftIntegralKernel (k+1) w.1 x) :=
      (measurable_leftIntegralKernel (k+1)).comp (measurable_fst.prodMk measurable_const)
    have hL : Measurable (fun w : ℝ × ℝ => leftIntegralKernel 1 w.2 w.1) :=
      (measurable_leftIntegralKernel 1).comp (measurable_snd.prodMk measurable_fst)
    exact (hK.aestronglyMeasurable.mul hL.aestronglyMeasurable).mul hF.comp_snd
  have hInt : Integrable T (μ.prod μ) := by
    apply (integrable_prod_iff' hMeas).2
    constructor
    · filter_upwards [ae_restrict_mem I.measurableSet_carrier] with u hu
      have hCont : Continuous (fun v : ℝ => (v-x)^k / (k.factorial : ℝ) * f u) := by fun_prop
      have hI := (hCont.intervalIntegrable (μ := volume) x u).1.mono_set Ioo_subset_Ioc_self
      have he : (fun v => T (v,u)) = (Ioo x u).indicator
          (fun v => (v-x)^k / (k.factorial : ℝ) * f u) := by
        funext v
        by_cases hxv : x < v <;> by_cases hvu : v < u <;>
          simp [T,leftIntegralKernel,hxv,hvu,Set.indicator, and_comm]
      rw [he,integrable_indicator_iff measurableSet_Ioo]
      simpa only [μ,IntegrableOn,Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (I.Ioo_subset_carrier hx hu)] using hI
    · apply (integrable_upperTailKernel hf (k+2) x).norm.congr
      filter_upwards [ae_restrict_mem I.measurableSet_carrier] with u hu
      exact (hScalar u hu).symm
  have hWeighted : IntegrableOn (fun u => leftIntegralKernel (k+1) u x * rightIntegral I 1 f u)
      I.carrier volume := by
    have hMarg := hInt.integral_prod_left.neg
    have hInner (u : ℝ) : leftIntegralKernel (k+1) u x * rightIntegral I 1 f u =
        -∫ v in I.carrier, T (u,v) := by
      rw [rightIntegral_eq_signed_kernel I (by norm_num : 0 < 1)]
      simp only [pow_one,T,integral_const_mul,neg_mul,mul_neg,mul_assoc,one_mul]
    exact hMarg.congr (Eventually.of_forall fun u => (hInner u).symm)
  refine ⟨hWeighted, ?_⟩
  rw [rightIntegral_eq_signed_kernel I (by omega : 0 < k+1),
    rightIntegral_eq_signed_kernel I (by omega : 0 < k+2)]
  have hInner (u : ℝ) : leftIntegralKernel (k+1) u x * rightIntegral I 1 f u =
      -∫ v in I.carrier, T (u,v) := by
    rw [rightIntegral_eq_signed_kernel I (by norm_num : 0 < 1)]
    simp only [pow_one,T,integral_const_mul,neg_mul,mul_neg,mul_assoc,one_mul]
  simp_rw [hInner]
  rw [integral_neg]
  have hSwap := integral_integral_swap (f := fun u v => T (u,v)) hInt
  change (-1:ℝ)^(k+1) * -(∫ u, ∫ v, T (u,v) ∂μ ∂μ) = _
  rw [hSwap]
  have hScalar' (u : ℝ) (hu : u ∈ I.carrier) :
      (∫ v in I.carrier, T (v,u)) = leftIntegralKernel (k+2) u x * f u := by
    have he : (fun v => T (v,u)) = (Ioo x u).indicator
        (fun v => (v-x)^k / (k.factorial : ℝ) * f u) := by
      funext v
      by_cases hxv : x < v <;> by_cases hvu : v < u <;>
        simp [T,leftIntegralKernel,hxv,hvu,Set.indicator, and_comm]
    rw [he,integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (I.Ioo_subset_carrier hx hu),integral_mul_const]
    by_cases hxu : x < u
    · rw [integral_Ioo_shifted_power x u hxu k]
      simp [leftIntegralKernel,hxu]
    · rw [Ioo_eq_empty_of_le (le_of_not_gt hxu)]
      simp [leftIntegralKernel,hxu]
  rw [integral_congr_ae ((ae_restrict_mem I.measurableSet_carrier).mono fun u hu => hScalar' u hu)]
  rw [pow_succ]
  ring

/-- Upper primitives compose in the order used after applying (69). -/
theorem PolynomialWeightIntegrable.rightIntegral_comp_one {I : Interval} {f : ℝ → ℝ}
    (hf : PolynomialWeightIntegrable I f) (m : ℕ) (x : ℝ) (hx : x ∈ I.carrier) :
    rightIntegral I m (rightIntegral I 1 f) x = rightIntegral I (m+1) f x := by
  cases m with
  | zero => simp [rightIntegral]
  | succ m => exact (hf.rightIntegral_comp_one_data m x hx).2

/-- The polynomial kernel times a first upper primitive has an integrable
upper tail under the original row's absolute polynomial moments. -/
theorem PolynomialWeightIntegrable.integrable_kernel_rightIntegral_one
    {I : Interval} {f : ℝ → ℝ} (hf : PolynomialWeightIntegrable I f)
    {m : ℕ} (hm : 0 < m) (x : ℝ) (hx : x ∈ I.carrier) :
    IntegrableOn (fun u => leftIntegralKernel m u x * rightIntegral I 1 f u) I.carrier volume := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact (hf.rightIntegral_comp_one_data k x hx).1

/-- The rectangle integrand whose Fubini exchange applies (69) under an
already accumulated upper primitive. -/
def primitiveKernelRectangle (p : ℝ → ℝ → ℝ) (m : ℕ) (x z : ℝ) (w : ℝ × ℝ) : ℝ :=
  leftIntegralKernel 1 z w.1 * leftIntegralKernel m w.2 x * p w.2 w.1

/-- A common integrable column envelope on the bounded terminal interval
justifies the mixed Fubini step in (67). Only this bounded interval is used. -/
theorem integrable_primitiveKernelRectangle_of_envelope
    (p : ℝ → ℝ → ℝ) (m : ℕ) (x z : ℝ)
    (hMeas : AEStronglyMeasurable (fun w : ℝ × ℝ => p w.2 w.1)
      ((volume.restrict positiveHalfLine.carrier).prod (volume.restrict positiveHalfLine.carrier)))
    (bound : ℝ → ℝ)
    (hBound : IntegrableOn (fun u => leftIntegralKernel m u x * bound u)
      positiveHalfLine.carrier volume)
    (hDom : ∀ u ∈ positiveHalfLine.carrier, ∀ y ∈ Ioo 0 z, ‖p u y‖ ≤ bound u) :
    Integrable (primitiveKernelRectangle p m x z)
      ((volume.restrict positiveHalfLine.carrier).prod (volume.restrict positiveHalfLine.carrier)) := by
  let μ := (volume : Measure ℝ).restrict positiveHalfLine.carrier
  let cut := (Ioo 0 z).indicator (fun _ : ℝ => (1:ℝ))
  have hCut : Integrable cut μ := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by
      apply ne_of_lt
      exact lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Ioo_lt_top)
  have hProd : Integrable (fun w : ℝ × ℝ => cut w.1 *
      (leftIntegralKernel m w.2 x * bound w.2)) (μ.prod μ) := hCut.mul_prod hBound
  have hK1 : Measurable (fun w : ℝ × ℝ => leftIntegralKernel 1 z w.1) :=
    (measurable_leftIntegralKernel 1).comp (measurable_const.prodMk measurable_fst)
  have hKm : Measurable (fun w : ℝ × ℝ => leftIntegralKernel m w.2 x) :=
    (measurable_leftIntegralKernel m).comp (measurable_snd.prodMk measurable_const)
  have hMem : ∀ᵐ w ∂μ.prod μ, w ∈ positiveHalfLine.carrier ×ˢ positiveHalfLine.carrier := by
    change ∀ᵐ w ∂(volume.restrict positiveHalfLine.carrier).prod
      (volume.restrict positiveHalfLine.carrier), w ∈ positiveHalfLine.carrier ×ˢ positiveHalfLine.carrier
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (positiveHalfLine.measurableSet_carrier.prod positiveHalfLine.measurableSet_carrier)
  refine hProd.mono' ((hK1.aestronglyMeasurable.mul hKm.aestronglyMeasurable).mul hMeas) ?_
  filter_upwards [hMem] with w hw
  obtain ⟨y,u⟩ := w
  change ‖leftIntegralKernel 1 z y * leftIntegralKernel m u x * p u y‖ ≤
    cut y * (leftIntegralKernel m u x * bound u)
  by_cases hy : y < z
  · have hypos : 0 < y := by simpa [positiveHalfLine,Interval.carrier] using hw.1.1
    have hK : leftIntegralKernel 1 z y = 1 := by simp [leftIntegralKernel,hy]
    rw [hK,one_mul,norm_mul,Real.norm_of_nonneg (leftIntegralKernel_nonnegative _ _ _)]
    have hCutVal : cut y = 1 := by simp [cut,hypos,hy]
    rw [hCutVal,one_mul]
    exact mul_le_mul_of_nonneg_left (hDom u hw.2 y ⟨hypos,hy⟩) (leftIntegralKernel_nonnegative _ _ _)
  · simp [leftIntegralKernel,hy,cut]

/-- Nonnegativity and the next column's moments already justify the mixed
Fubini step in (67). Integrating the norm in the bounded terminal direction
uses (69), and the remaining upper triangle has finite polynomial mass. -/
theorem integrable_primitiveKernelRectangle_of_adjacentShift
    (I : Interval) (p : ℝ → ℝ → ℝ) (r : ℝ → ℝ)
    (hMeas : AEStronglyMeasurable (fun w : ℝ × ℝ => p w.2 w.1)
      ((volume.restrict I.carrier).prod (volume.restrict I.carrier)))
    (hPos : ∀ u ∈ I.carrier, ∀ y ∈ I.carrier, 0 ≤ p u y)
    (hRows : ∀ u ∈ I.carrier, PolynomialWeightIntegrable I (p u))
    (hCol : PolynomialWeightIntegrable I r)
    (x z : ℝ) (hx : x ∈ I.carrier)
    (hShift : ∀ u ∈ I.carrier, leftIntegral I 1 (p u) z = -rightIntegral I 1 r u)
    {m : ℕ} (hm : 0 < m) :
    Integrable (primitiveKernelRectangle p m x z)
      ((volume.restrict I.carrier).prod (volume.restrict I.carrier)) := by
  let μ := (volume : Measure ℝ).restrict I.carrier
  have hK1 : Measurable (fun w : ℝ × ℝ => leftIntegralKernel 1 z w.1) :=
    (measurable_leftIntegralKernel 1).comp (measurable_const.prodMk measurable_fst)
  have hKm : Measurable (fun w : ℝ × ℝ => leftIntegralKernel m w.2 x) :=
    (measurable_leftIntegralKernel m).comp (measurable_snd.prodMk measurable_const)
  have hG : AEStronglyMeasurable (primitiveKernelRectangle p m x z) (μ.prod μ) :=
    (hK1.aestronglyMeasurable.mul hKm.aestronglyMeasurable).mul hMeas
  apply (integrable_prod_iff' hG).2
  constructor
  · filter_upwards [ae_restrict_mem I.measurableSet_carrier] with u hu
    have h := ((hRows u hu).leftIntegral_integrand 1 z).const_mul (leftIntegralKernel m u x)
    apply h.congr
    exact Eventually.of_forall fun y => by simp only [primitiveKernelRectangle]; ring
  · have h := (hCol.integrable_kernel_rightIntegral_one hm x hx).neg
    apply h.congr
    filter_upwards [ae_restrict_mem I.measurableSet_carrier] with u hu
    have hNorm (y : ℝ) (hy : y ∈ I.carrier) :
        ‖primitiveKernelRectangle p m x z (y,u)‖ =
          leftIntegralKernel m u x * (leftIntegralKernel 1 z y * p u y) := by
      simp only [primitiveKernelRectangle]
      rw [Real.norm_of_nonneg (mul_nonneg
        (mul_nonneg (leftIntegralKernel_nonnegative _ _ _) (leftIntegralKernel_nonnegative _ _ _))
        (hPos u hu y hy))]
      ring
    rw [setIntegral_congr_fun I.measurableSet_carrier hNorm,integral_const_mul]
    change -(leftIntegralKernel m u x * rightIntegral I 1 r u) =
      leftIntegralKernel m u x * leftIntegral I 1 (p u) z
    rw [hShift u hu]
    ring

/-- Separate source and terminal integrations commute once the literal
cutoff-polynomial rectangle is absolutely integrable. -/
theorem leftIntegral_one_rightIntegral_comm (I : Interval) (p : ℝ → ℝ → ℝ)
    (m : ℕ) (x z : ℝ)
    (hInt : 0 < m → Integrable (primitiveKernelRectangle p m x z)
      ((volume.restrict I.carrier).prod (volume.restrict I.carrier))) :
    leftIntegral I 1 (fun y => rightIntegral I m (fun u => p u y) x) z =
      rightIntegral I m (fun u => leftIntegral I 1 (p u) z) x := by
  cases m with
  | zero => simp [rightIntegral]
  | succ m =>
    let μ := (volume : Measure ℝ).restrict I.carrier
    let F (y u : ℝ) := primitiveKernelRectangle p (m+1) x z (y,u)
    have hL : leftIntegral I 1 (fun y => rightIntegral I (m+1) (fun u => p u y) x) z =
        (-1:ℝ)^(m+1) * ∫ y, ∫ u, F y u ∂μ ∂μ := by
      simp only [leftIntegral,Nat.one_ne_zero,ite_false]
      simp_rw [rightIntegral_eq_signed_kernel I (by omega : 0 < m+1)]
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      change leftIntegralKernel 1 z y * ((-1:ℝ)^(m+1) *
        ∫ u in I.carrier, leftIntegralKernel (m+1) u x * p u y) =
          (-1:ℝ)^(m+1) * ∫ u in I.carrier, F y u
      rw [← mul_assoc,mul_comm (leftIntegralKernel 1 z y),mul_assoc]
      congr 1
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun u => by simp only [F,primitiveKernelRectangle]; ring
    have hR : rightIntegral I (m+1) (fun u => leftIntegral I 1 (p u) z) x =
        (-1:ℝ)^(m+1) * ∫ u, ∫ y, F y u ∂μ ∂μ := by
      rw [rightIntegral_eq_signed_kernel I (by omega : 0 < m+1)]
      congr 1
      apply integral_congr_ae
      apply Eventually.of_forall
      intro u
      simp only [leftIntegral,Nat.one_ne_zero,ite_false]
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      simp only [F,primitiveKernelRectangle]
      ring
    rw [hL,hR]
    congr 1
    exact integral_integral_swap (f := F) (hInt (by omega))

/-- Repeated use of (69) converts the lower terminal primitive of the
first density into an upper source primitive of the dimension-shifted
density. This is the second equality in the proof of Lemma 4.15. -/
theorem repeatedPrimitive_of_adjacentShift
    (I : Interval) (p : ℕ → ℝ → ℝ → ℝ)
    (hRows : ∀ j x, x ∈ I.carrier → PolynomialWeightIntegrable I (p j x))
    (hCols : ∀ j z, z ∈ I.carrier → PolynomialWeightIntegrable I (fun u => p j u z))
    (hShift : ∀ j x, x ∈ I.carrier → ∀ z, z ∈ I.carrier →
      leftIntegral I 1 (p j x) z = -rightIntegral I 1 (fun u => p (j+1) u z) x)
    (hRect : ∀ j m x z, x ∈ I.carrier → z ∈ I.carrier → 0 < m →
      Integrable (primitiveKernelRectangle (p j) m x z)
        ((volume.restrict I.carrier).prod (volume.restrict I.carrier)))
    (k : ℕ) (x z : ℝ) (hx : x ∈ I.carrier) (hz : z ∈ I.carrier) :
    leftIntegral I k (p 0 x) z = (-1:ℝ)^k * rightIntegral I k (fun u => p k u z) x := by
  induction k generalizing z with
  | zero => simp [leftIntegral,rightIntegral]
  | succ k ih =>
    rw [(hRows 0 x hx).leftPrimitiveFubini.composition k z hz]
    have hEq : EqOn (leftIntegral I k (p 0 x))
        (fun y => (-1:ℝ)^k * rightIntegral I k (fun u => p k u y) x) I.carrier :=
      fun y hy => ih y hy
    rw [leftIntegral_congr_on I hEq 1 z hz,leftIntegral_const_mul,
      leftIntegral_one_rightIntegral_comm I (p k) k x z (hRect k k x z hx hz)]
    have hOne : EqOn (fun u => leftIntegral I 1 (p k u) z)
        (fun u => (-1:ℝ) * rightIntegral I 1 (fun v => p (k+1) v z) u) I.carrier := by
      intro u hu
      simpa only [neg_one_mul] using hShift k u hu z hz
    rw [rightIntegral_congr_on I hOne k x hx,rightIntegral_const_mul,
      (hCols (k+1) z hz).rightIntegral_comp_one k x hx,pow_succ]
    ring

/-- The source transpose identity (68) removes the sign from the hatted
primitive. The result is the literal killed-density integral in (67). -/
theorem repeatedPrimitive_eq_transposedIntegral
    (I : Interval) (p : ℕ → ℝ → ℝ → ℝ)
    (hRows : ∀ j x, x ∈ I.carrier → PolynomialWeightIntegrable I (p j x))
    (hCols : ∀ j z, z ∈ I.carrier → PolynomialWeightIntegrable I (fun u => p j u z))
    (hShift : ∀ j x, x ∈ I.carrier → ∀ z, z ∈ I.carrier →
      leftIntegral I 1 (p j x) z = -rightIntegral I 1 (fun u => p (j+1) u z) x)
    (hRect : ∀ j m x z, x ∈ I.carrier → z ∈ I.carrier → 0 < m →
      Integrable (primitiveKernelRectangle (p j) m x z)
        ((volume.restrict I.carrier).prod (volume.restrict I.carrier)))
    {k : ℕ} (hk : 0 < k) (q : ℝ → ℝ → ℝ)
    (hTranspose : ∀ x ∈ I.carrier, ∀ z ∈ I.carrier, p k x z = q z x)
    (x z : ℝ) (hx : x ∈ I.carrier) (hz : z ∈ I.carrier) :
    leftIntegral I k (p 0 x) z =
      ∫ u in I.carrier, q z u * leftIntegralKernel k u x := by
  rw [repeatedPrimitive_of_adjacentShift I p hRows hCols hShift hRect k x z hx hz,
    rightIntegral_congr_on I (fun u hu => hTranspose u hu z hz) k x hx,
    rightIntegral_eq_signed_kernel I hk,← mul_assoc,← mul_pow]
  simp only [neg_one_mul,neg_neg,one_pow,one_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => mul_comm _ _

/-- Lemma 4.15 follows from the scalar positivity and moments, the
one-fold dimension-shift identity (69), and the transpose (68).
All repeated-integration and Fubini conclusions are proved here. -/
theorem repeatedPrimitive_eq_transposedIntegral_of_nonnegative
    (I : Interval) (p : ℕ → ℝ → ℝ → ℝ)
    (hRows : ∀ j x, x ∈ I.carrier → PolynomialWeightIntegrable I (p j x))
    (hCols : ∀ j z, z ∈ I.carrier → PolynomialWeightIntegrable I (fun u => p j u z))
    (hMeas : ∀ j, AEStronglyMeasurable (fun w : ℝ × ℝ => p j w.2 w.1)
      ((volume.restrict I.carrier).prod (volume.restrict I.carrier)))
    (hPos : ∀ j u, u ∈ I.carrier → ∀ y, y ∈ I.carrier → 0 ≤ p j u y)
    (hShift : ∀ j x, x ∈ I.carrier → ∀ z, z ∈ I.carrier →
      leftIntegral I 1 (p j x) z = -rightIntegral I 1 (fun u => p (j+1) u z) x)
    {k : ℕ} (hk : 0 < k) (q : ℝ → ℝ → ℝ)
    (hTranspose : ∀ x ∈ I.carrier, ∀ z ∈ I.carrier, p k x z = q z x)
    (x z : ℝ) (hx : x ∈ I.carrier) (hz : z ∈ I.carrier) :
    leftIntegral I k (p 0 x) z = ∫ u in I.carrier, q z u * leftIntegralKernel k u x := by
  apply repeatedPrimitive_eq_transposedIntegral I p hRows hCols hShift ?_ hk q hTranspose x z hx hz
  intro j m a b ha hb hm
  exact integrable_primitiveKernelRectangle_of_adjacentShift I (p j) (fun u => p (j+1) u b)
    (hMeas j) (hPos j) (hRows j) (hCols (j+1) b hb) a b ha (fun u hu => hShift j u hu b hb) hm

/-- Reversing the finite source index in the first equality of the proof
of Theorem 1.6. -/
private theorem sum_range_sub_eq_Icc {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → M) :
    (∑ k ∈ Finset.range n, F (n-k) k) = ∑ k ∈ Finset.Icc 1 n, F k (n-k) := by
  classical
  apply Finset.sum_bij (fun k _ => n-k)
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro a ha b hb h
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    omega
  · intro b hb
    obtain ⟨hb₁,hb₂⟩ := Finset.mem_Icc.mp hb
    refine ⟨n-b,Finset.mem_range.mpr (by omega),by omega⟩
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    congr 1
    omega

/-- Once (67) is supplied for each source level, (70) and finite linearity
identify the killed first-hit potential with the backward-flow potential
in (15)-(17). The integrability premise is a scalar killed-row moment bound. -/
theorem besselHitPotential_eq_reflectedPotential_of_primitives {N : ℕ}
    (θ : ℝ) (q : KilledBesselTransitions (4 - θ - 2 * (N : ℝ)))
    (p : LevelTransitions positiveHalfLine (bessel θ) N)
    (x : Fin N → ℝ) (hx : Direction.down.chamber positiveHalfLine x)
    (t : ℝ)
    (hMoment : ∀ z ∈ positiveHalfLine.carrier,
      PolynomialWeightIntegrable positiveHalfLine (q.density t z))
    (hPrimitive : ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ a ∈ positiveHalfLine.carrier,
      ∀ z ∈ positiveHalfLine.carrier,
      leftIntegral positiveHalfLine k (levelDensity p k t a) z =
        ∫ u in positiveHalfLine.carrier, q.density t z u * leftIntegralKernel k u a)
    (v : Fin N × ℝ) (z : ℝ) (hz : z ∈ positiveHalfLine.carrier) :
    besselHitPotential θ q x t v z = ∑ k ∈ Finset.Icc 1 (v.1.val + 1),
      Real.exp (t * ∑ h ∈ Finset.Ico k (v.1.val + 1), (bessel θ).c N h) *
        leftIntegral positiveHalfLine k (levelDensity p k t (particle x k)) z *
        realPolynomialFlow ((bessel θ).atLevel N (v.1.val + 1)) (-t)
          (qPolynomial (particle x) (v.1.val + 1) (v.1.val + 1-k)) v.2 := by
  have hCarrier : positiveHalfLine.carrier = Ioi (0:ℝ) := by
    ext u
    simp [positiveHalfLine,Interval.carrier]
  have hInt (k : ℕ) (hk : k < v.1.val + 1) : IntegrableOn (fun u => q.density t z u *
      leftIntegralKernel (v.1.val + 1-k) u (particle x (v.1.val + 1-k))) (Ioi 0) := by
    have h := integrable_upperTailKernel (hMoment z hz) (v.1.val + 1-k)
      (particle x (v.1.val + 1-k))
    rw [hCarrier] at h
    simpa only [mul_comm] using h
  rw [besselHitPotential_eq_sum_killed_primitives θ q x hx.2 t v z hInt]
  have hD : bessel (θ + 2 * (N : ℝ) - 2 * ((v.1.val : ℝ) + 1)) =
      (bessel θ).atLevel N (v.1.val + 1) := by
    rw [bessel_atLevel]
    congr 1
    push_cast
    ring
  rw [hD]
  let F (a b : ℕ) := (∫ u in Ioi (0:ℝ), q.density t z u * leftIntegralKernel a u (particle x a)) *
    realPolynomialFlow ((bessel θ).atLevel N (v.1.val + 1)) (-t)
      (qPolynomial (particle x) (v.1.val + 1) b) v.2
  change (∑ k ∈ Finset.range (v.1.val + 1), F (v.1.val + 1-k) k) = _
  rw [sum_range_sub_eq_Icc (v.1.val + 1) F]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hk₁,hk₂⟩ := Finset.mem_Icc.mp hk
  have hkN : k ≤ N := hk₂.trans (by omega)
  have ha : particle x k ∈ positiveHalfLine.carrier := by
    simp only [particle,show 0 < k ∧ k ≤ N from ⟨hk₁,hkN⟩]
    exact hx.1 _
  have hP := hPrimitive k hk₁ hkN (particle x k) ha z hz
  rw [hCarrier] at hP
  dsimp only [F]
  rw [← hP]
  simp [Coefficients.c,bessel]

/-- The first kernel formula of Theorem 1.6 follows from (67) and (70),
at every positive first arrival coordinate, with the exact kernel (15). -/
theorem besselKernel_eq_reflectedKernel_of_primitives {N : ℕ}
    (θ : ℝ) (q : KilledBesselTransitions (4 - θ - 2 * (N : ℝ)))
    (p : LevelTransitions positiveHalfLine (bessel θ) N)
    (x : Fin N → ℝ) (hx : Direction.down.chamber positiveHalfLine x)
    (t : ℝ)
    (hMoment : ∀ z ∈ positiveHalfLine.carrier,
      PolynomialWeightIntegrable positiveHalfLine (q.density t z))
    (hPrimitive : ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ a ∈ positiveHalfLine.carrier,
      ∀ z ∈ positiveHalfLine.carrier,
      leftIntegral positiveHalfLine k (levelDensity p k t a) z =
        ∫ u in positiveHalfLine.carrier, q.density t z u * leftIntegralKernel k u a)
    (u v : Fin N × ℝ) (hu : u.2 ∈ positiveHalfLine.carrier) :
    besselKernel θ q x t u v = reflectedKernel p x t u v := by
  have he : besselHitPotential θ q x t v =ᶠ[𝓝 u.2] fun z =>
      ∑ k ∈ Finset.Icc 1 (v.1.val + 1),
        Real.exp (t * ∑ h ∈ Finset.Ico k (v.1.val + 1), (bessel θ).c N h) *
          leftIntegral positiveHalfLine k (levelDensity p k t (particle x k)) z *
          realPolynomialFlow ((bessel θ).atLevel N (v.1.val + 1)) (-t)
            (qPolynomial (particle x) (v.1.val + 1) (v.1.val + 1-k)) v.2 := by
    filter_upwards [positiveHalfLine.isOpen_carrier.mem_nhds hu] with z hz
    exact besselHitPotential_eq_reflectedPotential_of_primitives θ q p x hx t hMoment hPrimitive v z hz
  change _ + iteratedDeriv (u.1.val + 1) (besselHitPotential θ q x t v) u.2 = _
  rw [he.iteratedDeriv_eq]
  rfl

/-- The first kernel formula of Theorem 1.6 from the scalar identities
(68)-(69). The block `s k j` is the density at dimension
`θ + 2N - 2k + 2j`, so its final member `s k k` has a common transpose.
Scalar absolute moments, measurability and positivity are the only
analytic inputs to the repeated integration and finite-sum argument. -/
theorem besselKernel_eq_reflectedKernel_of_shiftBlocks {N : ℕ}
    (θ : ℝ) (q : KilledBesselTransitions (4 - θ - 2 * (N : ℝ)))
    (p : LevelTransitions positiveHalfLine (bessel θ) N)
    (t : ℝ)
    (s : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hBase : ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ a ∈ positiveHalfLine.carrier,
      EqOn (s k 0 a) (levelDensity p k t a) positiveHalfLine.carrier)
    (hRows : ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ j a, a ∈ positiveHalfLine.carrier →
      PolynomialWeightIntegrable positiveHalfLine (s k j a))
    (hCols : ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ j z, z ∈ positiveHalfLine.carrier →
      PolynomialWeightIntegrable positiveHalfLine (fun a => s k j a z))
    (hMeas : ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ j,
      AEStronglyMeasurable (fun w : ℝ × ℝ => s k j w.2 w.1)
        ((volume.restrict positiveHalfLine.carrier).prod (volume.restrict positiveHalfLine.carrier)))
    (hPos : ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ j a, a ∈ positiveHalfLine.carrier →
      ∀ z, z ∈ positiveHalfLine.carrier → 0 ≤ s k j a z)
    (hShift : ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ j a, a ∈ positiveHalfLine.carrier →
      ∀ z, z ∈ positiveHalfLine.carrier →
        leftIntegral positiveHalfLine 1 (s k j a) z =
          -rightIntegral positiveHalfLine 1 (fun u => s k (j+1) u z) a)
    (hTranspose : ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ a ∈ positiveHalfLine.carrier,
      ∀ z ∈ positiveHalfLine.carrier, s k k a z = q.density t z a)
    (x : Fin N → ℝ) (hx : Direction.down.chamber positiveHalfLine x)
    (u v : Fin N × ℝ) (hu : u.2 ∈ positiveHalfLine.carrier) :
    besselKernel θ q x t u v = reflectedKernel p x t u v := by
  have hN : 1 ≤ N := by have := u.1.isLt; omega
  have hMoment (z : ℝ) (hz : z ∈ positiveHalfLine.carrier) :
      PolynomialWeightIntegrable positiveHalfLine (q.density t z) := by
    intro d
    apply ((hCols 1 le_rfl hN 1 z hz) d).congr
    filter_upwards [ae_restrict_mem positiveHalfLine.measurableSet_carrier] with a ha
    rw [hTranspose 1 le_rfl hN a ha z hz]
  apply besselKernel_eq_reflectedKernel_of_primitives θ q p x hx t hMoment ?_ u v hu
  intro k hk hkN a ha z hz
  have h := repeatedPrimitive_eq_transposedIntegral_of_nonnegative positiveHalfLine (s k)
    (hRows k hk hkN) (hCols k hk hkN) (hMeas k hk hkN) (hPos k hk hkN)
    (hShift k hk hkN) hk (q.density t) (hTranspose k hk hkN) a z ha hz
  exact (leftIntegral_congr_on positiveHalfLine (hBase k hk hkN a ha) k z hz).symm.trans h

end
end ExactSolIPS
