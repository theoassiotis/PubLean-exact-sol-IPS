module

public import ExactSolIPS.ReflectedPsiRepresentation
public import ExactSolIPS.ReflectedBiorthogonality
public import ExactSolIPS.NewtonMeanValue
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace ExactSolIPS

noncomputable section

/-- Uniform rowwise absolute integrals of a derivative on a compact interval
give an integrable common majorant for the differentiated family of rows. -/
theorem exists_integrable_majorant_of_uniform_derivative_integrals
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set ℝ} (hs : MeasurableSet s) {a b : ℝ}
    {f g : ℝ → ℝ → E}
    (hJoint : ContinuousOn (fun z : ℝ × ℝ => g z.1 z.2) (Icc a b ×ˢ s))
    (hDiff : ∀ x ∈ Icc a b, ∀ y ∈ s, HasDerivAt (fun u => f u y) (g x y) x)
    (hAt : IntegrableOn (f a) s volume)
    (hRows : ∀ x ∈ Icc a b, IntegrableOn (g x) s volume)
    {B : ℝ} (hB : ∀ x ∈ Icc a b, ∫ y in s, ‖g x y‖ ≤ B) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound s volume ∧
      ∀ y ∈ s, ∀ x ∈ Icc a b, ‖f x y‖ ≤ bound y := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let ν := (volume : Measure ℝ).restrict s
  have : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Icc a b
  have hMeas : AEStronglyMeasurable (fun z : ℝ × ℝ => g z.1 z.2) (μ.prod ν) := by
    change AEStronglyMeasurable _ ((volume.restrict (Icc a b)).prod (volume.restrict s))
    rw [Measure.prod_restrict]
    exact hJoint.aestronglyMeasurable (measurableSet_Icc.prod hs)
  have hProd : Integrable (fun z : ℝ × ℝ => g z.1 z.2) (μ.prod ν) := by
    apply (integrable_prod_iff hMeas).2
    have hx : ∀ᵐ x ∂μ, x ∈ Icc a b := ae_restrict_mem measurableSet_Icc
    refine ⟨hx.mono hRows, ?_⟩
    apply (integrable_const (‖B‖)).mono hMeas.norm.integral_prod_right'
    filter_upwards [hx] with x hxs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      Real.norm_of_nonneg (norm_nonneg B)]
    exact (hB x hxs).trans (le_abs_self B)
  refine ⟨fun y => ‖f a y‖ + ∫ x in Icc a b, ‖g x y‖,
    hAt.norm.add hProd.norm.integral_prod_right, ?_⟩
  intro y hy x hx
  have hCont : ContinuousOn (fun u => g u y) (Icc a b) :=
    hJoint.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hu => ⟨hu,hy⟩)
  have hxSub : uIcc a x ⊆ Icc a b := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  have hInt : IntervalIntegrable (fun u => g u y) volume a x :=
    (hCont.mono hxSub).intervalIntegrable
  have hFTC : (∫ u in a..x, g u y) = f x y - f a y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hDiff u (hxSub hu) y hy) hInt
  have hIntNorm : IntegrableOn (fun u => ‖g u y‖) (Icc a b) volume :=
    hCont.norm.integrableOn_compact isCompact_Icc
  calc
    ‖f x y‖ = ‖f a y + (∫ u in a..x, g u y)‖ := by rw [hFTC, add_sub_cancel]
    _ ≤ ‖f a y‖ + ‖∫ u in a..x, g u y‖ := norm_add_le _ _
    _ ≤ ‖f a y‖ + ∫ u in Ioc a x, ‖g u y‖ :=
      add_le_add_right ((intervalIntegral.norm_integral_le_integral_norm (f := fun u => g u y)
        (μ := volume) hx.1).trans_eq (intervalIntegral.integral_of_le hx.1)) _
    _ ≤ ‖f a y‖ + ∫ u in Icc a b, ‖g u y‖ := by
      apply add_le_add_right
      exact setIntegral_mono_set hIntNorm (ae_of_all _ fun _ => norm_nonneg _)
        (show Ioc a x ⊆ Icc a b from fun _ hu => ⟨hu.1.le, hu.2.trans hx.2⟩).eventuallySubset

/-- For a smooth scalar density the pure start derivatives are jointly continuous
in both space coordinates on the interior. -/
theorem continuousOn_iteratedDeriv_first {s : Set ℝ} (hs : IsOpen s)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (s ×ˢ s)) (m : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv m (fun u => f (u,z.2)) z.1) (s ×ˢ s) := by
  have hJoint := (contDiffOn_firstCoordinateDerivative (hs.prod hs) f hf m).continuousOn
  refine hJoint.congr (fun z hz => ?_)
  exact (firstCoordinateDerivative_eq_iteratedDeriv hs hs f hf m z.1 z.2 hz.1 hz.2).symm

private theorem hasDerivAt_iteratedDeriv_first {s : Set ℝ} (hs : IsOpen s)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (s ×ˢ s)) (m : ℕ)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    HasDerivAt (iteratedDeriv m (fun u => f (u,y)))
      (iteratedDeriv (m + 1) (fun u => f (u,y)) x) x := by
  let g := fun u : ℝ => f (u,y)
  have hSmooth : ContDiffOn ℝ ∞ g s :=
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun u hu => ⟨hu,hy⟩)
  have hm : (m : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)
  have hD := hSmooth.differentiableOn_iteratedDerivWithin hm
    hs.uniqueDiffOn x hx
  have he : iteratedDerivWithin m g s =ᶠ[𝓝 x] iteratedDeriv m g := by
    filter_upwards [hs.mem_nhds hx] with u hu
    exact iteratedDerivWithin_of_isOpen hs hu
  rw [iteratedDeriv_succ]
  exact ((hD.differentiableAt (hs.mem_nhds hx)).congr_of_eventuallyEq he.symm).hasDerivAt

/-- Compact-uniform absolute polynomial moments of the starting derivatives.
This input only concerns Lebesgue rows and has no differentiation under the integral field. -/
def ScalarStartDerivativeLocalL1 {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) : Prop :=
  ∀ (f : Polynomial ℂ) (t : ℝ), 0 < t → ∀ (m : ℕ) (a b : ℝ), a ≤ b →
    Icc a b ⊆ I.carrier → ∃ B : ℝ, ∀ x ∈ Icc a b,
      IntegrableOn (polynomialWeightedDensityDerivative p f t m x) I.carrier volume ∧
        ∫ y in I.carrier, ‖polynomialWeightedDensityDerivative p f t m x y‖ ≤ B

private theorem exists_compact_start_interval {s : Set ℝ} (hs : IsOpen s) {x : ℝ} (hx : x ∈ s) :
    ∃ a b : ℝ, x ∈ Ioo a b ∧ Icc a b ⊆ s := by
  obtain ⟨a,b,hx₀,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hs.mem_nhds hx)
  obtain ⟨c,hac,hcx⟩ := exists_between hx₀.1
  obtain ⟨d,hxd,hdb⟩ := exists_between hx₀.2
  exact ⟨c,d,⟨hcx,hxd⟩,(Icc_subset_Ioo hac hdb).trans hab⟩

private theorem ScalarTransitions.continuousOn_weightedDensityDerivative
    {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    (f : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => polynomialWeightedDensityDerivative p f t m z.1 z.2)
      (I.carrier ×ˢ I.carrier) :=
  (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_iteratedDeriv_first I.isOpen_carrier (p.smooth t ht) m)).mul
      (f.continuous.comp (Complex.continuous_ofReal.comp continuous_snd)).continuousOn

private theorem ScalarTransitions.hasDerivAt_weightedDensityDerivative
    {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    (f : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (m : ℕ)
    {x y : ℝ} (hx : x ∈ I.carrier) (hy : y ∈ I.carrier) :
    HasDerivAt (fun u => polynomialWeightedDensityDerivative p f t m u y)
      (polynomialWeightedDensityDerivative p f t (m + 1) x y) x :=
  ((hasDerivAt_iteratedDeriv_first I.isOpen_carrier (p.smooth t ht) m hx hy).ofReal_comp).mul_const _

/-- The two successive compact-uniform row estimates give the local domination
needed for the polynomial differentiation under the integral. -/
theorem ScalarStartDerivativeLocalL1.polynomialDensityLocalDomination
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (h : ScalarStartDerivativeLocalL1 p) : PolynomialDensityLocalDomination I C p := by
  constructor
  · intro f t ht m x hx
    have hc := (p.continuousOn_weightedDensityDerivative f ht m).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx,hy⟩)
    exact hc.aestronglyMeasurable I.measurableSet_carrier
  intro f t ht m x hx
  obtain ⟨a,b,hx₀,hJ⟩ := exists_compact_start_interval I.isOpen_carrier hx
  have hab : a ≤ b := (hx₀.1.trans hx₀.2).le
  obtain ⟨_,hRows⟩ := h f t ht (m + 1) a b hab hJ
  obtain ⟨_,hNext⟩ := h f t ht (m + 2) a b hab hJ
  obtain ⟨bound,hInt,hBound⟩ := exists_integrable_majorant_of_uniform_derivative_integrals
    I.measurableSet_carrier
    ((p.continuousOn_weightedDensityDerivative f ht (m + 2)).mono (prod_mono hJ Subset.rfl))
    (fun u hu y hy => p.hasDerivAt_weightedDensityDerivative f ht (m + 1) (hJ hu) hy)
    (hRows a ⟨le_rfl,hab⟩).1 (fun u hu => (hNext u hu).1) (fun u hu => (hNext u hu).2)
  refine ⟨Ioo a b, Ioo_mem_nhds hx₀.1 hx₀.2, Ioo_subset_Icc_self.trans hJ, bound, hInt, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) I.measurableSet_carrier] with y hy
    exact fun u hu => hBound y hy u (Ioo_subset_Icc_self hu)
  · filter_upwards [ae_restrict_mem (μ := volume) I.measurableSet_carrier] with y hy
    exact fun u hu => p.hasDerivAt_weightedDensityDerivative f ht m (hJ (Ioo_subset_Icc_self hu)) hy

private theorem ScalarStartDerivativeLocalL1.rowMoments
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (h : ScalarStartDerivativeLocalL1 p) {t : ℝ} (ht : 0 < t) (m : ℕ) {x : ℝ}
    (hx : x ∈ I.carrier) :
    PolynomialWeightIntegrable I (fun y => iteratedDeriv m (fun u => p.density t u y) x) := by
  intro d
  obtain ⟨_,hRows⟩ := h (Polynomial.X ^ d) t ht m x x le_rfl (by simpa using hx)
  have hi := Complex.reCLM.integrable_comp (hRows x ⟨le_rfl,le_rfl⟩).1
  change Integrable _ (volume.restrict I.carrier)
  simpa [polynomialWeightedDensityDerivative, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    mul_comm] using hi

private theorem norm_leftIntegralKernel_one_le_one (y z : ℝ) : ‖leftIntegralKernel 1 y z‖ ≤ 1 := by
  by_cases h : z < y <;> simp [leftIntegralKernel,h]

/-- Compact-uniform start derivative moments supply the two remaining classical
estimates for the signed primitive calculations in (39) and (62). -/
theorem reflectedInputs_of_scalarStartDerivativeLocalL1
    {I : Interval} {C : Coefficients} {N : ℕ} (p : LevelTransitions I C N)
    (h : ∀ i : Fin N, ScalarStartDerivativeLocalL1 (p i)) :
    ReflectedStartDerivativeBounds p ∧ ReflectedLeftIntegralLocalDomination p := by
  have hRow (j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N) :
      levelDensity p j = (p ⟨j - 1,by omega⟩).density := by
    simp [levelDensity, show 0 < j ∧ j ≤ N from ⟨hj,hjN⟩]
  constructor
  · intro j m hj hjN t ht x hx
    let i : Fin N := ⟨j - 1,by omega⟩
    have hc := (continuousOn_iteratedDeriv_first I.isOpen_carrier ((p i).smooth t ht) m).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx,hy⟩)
    have he : levelStartDerivative p j m t x =
        (fun y => iteratedDeriv m (fun u => (p i).density t u y) x) := by
      unfold levelStartDerivative
      rw [hRow j hj hjN]
    rw [he]
    exact ⟨(h i).rowMoments ht m hx,hc⟩
  constructor
  · intro j m hj hjN t ht x hx y hy
    let i : Fin N := ⟨j - 1,by omega⟩
    have hc := (continuousOn_iteratedDeriv_first I.isOpen_carrier ((p i).smooth t ht) m).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨hx,hz⟩)
    have hM : Measurable (leftIntegralKernel 1 y) := by
      have he : leftIntegralKernel 1 y = (Iio y).piecewise (fun _ => (1 : ℝ)) (fun _ => 0) := by
        funext z
        simp [leftIntegralKernel,Set.piecewise]
      rw [he]
      exact measurable_const.ite measurableSet_Iio measurable_const
    change AEStronglyMeasurable
      (fun z => leftIntegralKernel 1 y z * iteratedDeriv m (fun u => levelDensity p j t u z) x) _
    rw [hRow j hj hjN]
    exact hM.aestronglyMeasurable.mul (hc.aestronglyMeasurable I.measurableSet_carrier)
  intro j m hj hjN t ht x hx y hy
  let i : Fin N := ⟨j - 1,by omega⟩
  obtain ⟨s,hs,hsub,bound,hInt,hBound,_⟩ :=
    (h i).polynomialDensityLocalDomination.dominated_derivative 1 t ht m x hx
  refine ⟨s,hs,hsub,bound,hInt,?_,?_⟩
  · filter_upwards [hBound] with z hz
    intro u hu
    change ‖leftIntegralKernel 1 y z * levelStartDerivative p j (m + 1) t u z‖ ≤ bound z
    rw [norm_mul]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (norm_leftIntegralKernel_one_le_one y z))
    simpa [polynomialWeightedDensityDerivative,levelStartDerivative,hRow j hj hjN] using hz u hu
  · filter_upwards [ae_restrict_mem (μ := volume) I.measurableSet_carrier] with z hz
    intro u hu
    have hD := (hasDerivAt_iteratedDeriv_first I.isOpen_carrier ((p i).smooth t ht) m (hsub hu) hz)
      |>.const_mul (leftIntegralKernel 1 y z)
    simpa only [leftIntegralWeightedStartDerivative,levelStartDerivative,hRow j hj hjN] using hD

end
end ExactSolIPS
