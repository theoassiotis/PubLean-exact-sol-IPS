module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRieszDensity
import Mathlib.Tactic

/-! Exact pointwise composition of the actual scalar Riesz densities. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

variable (q : ℝ≥0 → ℝ → Lp ℂ 2 (scalarSpeedMeasure a b I c k))
  (hq : ∀ {r : ℝ≥0}, 0 < r → ∀ x ∈ I, ∀ (A : Set ℝ) (hA : MeasurableSet A)
    (hνA : (scalarSpeedMeasure a b I c k) A ≠ ∞), inner ℂ (q r x) (indicatorConstLp 2 hA hνA (1 : ℂ)) =
      ((F.realTimeKernel R r x).real A : ℂ))

include hNull hc hk hq in
/-- The speed density from two half-time rows represents the full-time
Riesz vector almost everywhere. -/
theorem lifetimeHalfTimeRieszDensity_ae_eq_rieszRow {t : ℝ≥0} (ht : 0 < t) (x : I) :
    (fun y => (halfTimeRieszDensity (scalarSpeedMeasure a b I c k) (q (t/2)) x.val y : ℂ)) =ᵐ[(scalarSpeedMeasure a b I c k)] fun y => q t x.val y := by
  let μ := F.kernel R (x,t)
  let : IsFiniteMeasure μ := ⟨(F.kernel_mass_le_one R (x,t)).trans_lt ENNReal.one_lt_top⟩
  let p := halfTimeRieszDensity (scalarSpeedMeasure a b I c k) (q (t/2)) x.val
  have ht₂ : 0 < t/2 := div_pos ht (by norm_num)
  obtain ⟨hLaw,hPos⟩ := actual_lifetime_halfTimeRieszDensity F R hNull hc hk ht (q (t/2)) (hq ht₂)
  have hEval : ∀ (A : Set ℝ) (hA : MeasurableSet A) (hνA : (scalarSpeedMeasure a b I c k) A ≠ ∞),
      inner ℂ (q t x.val) (indicatorConstLp 2 hA hνA (1 : ℂ)) = (μ.real A : ℂ) := by
    intro A hA hνA
    rw [show μ = F.realTimeKernel R t x.val from
      (F.realStartKernel_apply_of_mem R (x.val,t) x.property).symm]
    exact hq ht x.val x.property A hA hνA
  have hRiesz := rieszEvaluation_ae_eq_rnDeriv
    (F.kernel_absolutelyContinuous_speedMeasure R hc hk x ht) (q t x.val) hEval
  have hi : Integrable p (scalarSpeedMeasure a b I c k) := (hLaw x).1
  have hd : AEMeasurable (fun y => ENNReal.ofReal (p y)) (scalarSpeedMeasure a b I c k) := hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hrn : μ.rnDeriv (scalarSpeedMeasure a b I c k) =ᵐ[(scalarSpeedMeasure a b I c k)] fun y => ENNReal.ofReal (p y) := by
    rw [show μ = ((scalarSpeedMeasure a b I c k)).withDensity (fun y => ENNReal.ofReal (p y)) from (hLaw x).2]
    exact Measure.rnDeriv_withDensity₀ _ hd
  have hI : ∀ᵐ y ∂(scalarSpeedMeasure a b I c k), y ∈ I := ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R)
  filter_upwards [hrn, hRiesz, hI] with y hy hy' hIy
  have hp : 0 ≤ p y := (hPos x ⟨y,hIy⟩).le
  change (p y : ℂ) = q t x.val y
  rw [hy', hy, ENNReal.toReal_ofReal hp]

include hNull hc hk hq in
/-- The scalar speed-density formula at a sum of positive times is the
inner product of the two actual time rows, at every interior pair. -/
theorem lifetimeHalfTimeRieszDensity_add_eq_inner {s t : ℝ≥0}
    (hs : 0 < s) (ht : 0 < t) (x y : I) :
    halfTimeRieszDensity (scalarSpeedMeasure a b I c k) (q ((s+t)/2)) x.val y.val =
      (inner ℂ (q s x.val) (q t y.val)).re := by
  let r := min s t
  let u := s-r
  let v := t-r
  have hnull (N : Set Ω) (_ : MeasurableSet N) (hN : P N = 0) := hNull N hN
  let S := actualLifetimeL2Operator F R hnull hc hk
  have hr : 0 < r := lt_min hs ht
  have hrs : r ≤ s := min_le_left _ _
  have hrt : r ≤ t := min_le_right _ _
  have hrst : r ≤ (s+t)/2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).mpr
    rw [mul_two]
    exact add_le_add hrs hrt
  have hsu : r+u = s := add_tsub_cancel_of_le hrs
  have htv : r+v = t := add_tsub_cancel_of_le hrt
  have huv : u+v = s+t-2*r := by
    symm
    apply tsub_eq_of_eq_add
    rw [← hsu, ← htv, two_mul]
    ac_rfl
  have hx : q s x.val = S u (q r x.val) := by
    rw [← hsu]
    exact actual_lifetime_rieszRows_add F R hnull hc hk q hq hr u x
  have hy : q t y.val = S v (q r y.val) := by
    rw [← htv]
    exact actual_lifetime_rieszRows_add F R hnull hc hk q hq hr v y
  have hSym : (S u).toLinearMap.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (actualLifetimeL2Operator_selfAdjoint F R hnull hc hk u)
  have hS : S (s+t-2*r) = S u * S v := huv ▸ actualLifetimeL2Operator_add F R hnull hc hk u v
  have hInner : inner ℂ (q s x.val) (q t y.val) =
      inner ℂ (q r x.val) (S (s+t-2*r) (q r y.val)) := by
    rw [hx, hy, hS]
    exact hSym _ _
  have h := lifetimeHalfTimeLebesgueDensity_eq_anchor F R hnull hc hk q hq hr hrst x y
  rw [lifetimeHalfTimeLebesgueDensity, scalarSpeedWeight, indicator_of_mem y.property] at h
  rw [hInner]
  exact mul_left_cancel₀ (R.speedDensity_pos hk y.property).ne' h

include hNull hc hk hq in
/-- The pointwise speed-density Chapman–Kolmogorov identity uses the
actual row as a literal integral over the same speed measure. -/
theorem lifetimeHalfTimeRieszDensity_chapman_kolmogorov {s t : ℝ≥0}
    (hs : 0 < s) (ht : 0 < t) (x y : I) :
    let p (r : ℝ≥0) := halfTimeRieszDensity (scalarSpeedMeasure a b I c k) (q (r/2))
    Integrable (fun z => p s x.val z * p t z y.val) (scalarSpeedMeasure a b I c k) ∧
      p (s+t) x.val y.val = ∫ z, p s x.val z * p t z y.val ∂(scalarSpeedMeasure a b I c k) := by
  let p (r : ℝ≥0) := halfTimeRieszDensity (scalarSpeedMeasure a b I c k) (q (r/2))
  let U (z : ℝ) := inner ℂ (q s x.val z) (q t y.val z)
  have hEq : (fun z => (U z).re) =ᵐ[(scalarSpeedMeasure a b I c k)] fun z => p s x.val z * p t z y.val := by
    filter_upwards [lifetimeHalfTimeRieszDensity_ae_eq_rieszRow F R hNull hc hk q hq hs x,
      lifetimeHalfTimeRieszDensity_ae_eq_rieszRow F R hNull hc hk q hq ht y] with z hz hz'
    change (inner ℂ (q s x.val z) (q t y.val z)).re = p s x.val z * p t z y.val
    rw [← hz, ← hz', show p t z y.val = p t y.val z from halfTimeRieszDensity_symm _ _ _ _]
    simp [p, RCLike.inner_apply, ← Complex.ofReal_mul, mul_comm]
  have hi : Integrable U (scalarSpeedMeasure a b I c k) := L2.integrable_inner (q s x.val) (q t y.val)
  refine ⟨(Complex.reCLM.integrable_comp hi).congr hEq, ?_⟩
  calc
    p (s+t) x.val y.val = (inner ℂ (q s x.val) (q t y.val)).re :=
      lifetimeHalfTimeRieszDensity_add_eq_inner F R hNull hc hk q hq hs ht x y
    _ = (∫ z, U z ∂(scalarSpeedMeasure a b I c k)).re := by rw [L2.inner_def]
    _ = ∫ z, (U z).re ∂(scalarSpeedMeasure a b I c k) := (Complex.reCLM.integral_comp_comm hi).symm
    _ = _ := integral_congr_ae hEq

include hNull hc hk hq in
/-- The same pointwise semigroup identity with ordinary Lebesgue
densities. The interior speed weight appears exactly once in the
integrated variable and once in the terminal variable. -/
theorem lifetimeHalfTimeLebesgueDensity_chapman_kolmogorov {s t : ℝ≥0}
    (hs : 0 < s) (ht : 0 < t) (x y : I) :
    let d (r : ℝ≥0) := lifetimeHalfTimeLebesgueDensity (q (r/2))
    Integrable (fun z => d s x.val z * d t z y.val) volume ∧
      d (s+t) x.val y.val = ∫ z, d s x.val z * d t z y.val := by
  let d (r : ℝ≥0) := lifetimeHalfTimeLebesgueDensity (q (r/2))
  let p (r : ℝ≥0) := halfTimeRieszDensity (scalarSpeedMeasure a b I c k) (q (r/2))
  let w := scalarSpeedWeight a b I c k
  let v (z : ℝ) := p s x.val z * p t z y.val
  obtain ⟨hi,he⟩ := lifetimeHalfTimeRieszDensity_chapman_kolmogorov F R hNull hc hk q hq hs ht x y
  have hw₀ := scalarSpeedWeight_nonneg (c := c) R hk
  have hw := (scalarSpeedWeight_measurable R hc hk).ennreal_ofReal
  have ht : ∀ᵐ z ∂(volume : Measure ℝ), ENNReal.ofReal (w z) < ∞ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have hwV : Integrable (fun z => w z * v z) volume := by
    have H := (integrable_withDensity_iff_integrable_smul' hw ht).mp hi
    simpa only [w, ENNReal.toReal_ofReal (hw₀ _), smul_eq_mul] using H
  have hwE : (∫ z, v z ∂(scalarSpeedMeasure a b I c k)) = ∫ z, w z * v z := by
    have H := integral_withDensity_eq_integral_toReal_smul hw ht v
    simpa only [scalarSpeedMeasure, w, ENNReal.toReal_ofReal (hw₀ _), smul_eq_mul] using H
  have hEq (z : ℝ) : w y.val * (w z * v z) = d s x.val z * d t z y.val := by
    change w y.val * (w z * (p s x.val z * p t z y.val)) =
      (w z * p s x.val z) * (w y.val * p t z y.val)
    ring
  refine ⟨((hwV.const_mul (w y.val))).congr (ae_of_all _ hEq), ?_⟩
  calc
    d (s+t) x.val y.val = w y.val * p (s+t) x.val y.val := rfl
    _ = w y.val * (∫ z, v z ∂(scalarSpeedMeasure a b I c k)) := congrArg (w y.val * ·) he
    _ = ∫ z, w y.val * (w z * v z) := by rw [hwE, integral_const_mul]
    _ = _ := integral_congr_ae (ae_of_all _ hEq)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
