module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelL2
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Tactic

/-! Positive-time operator-norm estimates for the actual killed scalar semigroup. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open Analysis

/-- The scalar multiplier of the positive-time spectral derivative is
bounded by the reciprocal of time on the full closed unit interval. -/
theorem norm_log_mul_rpow_le_one_div {z t : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) (ht : 0 < t) :
    ‖Real.log z * z^t‖ ≤ 1/t := by
  rcases hz₀.eq_or_lt with rfl | hz
  · simp [ht.le]
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonpos (Real.log_nonpos hz.le hz₁), abs_of_nonneg (Real.rpow_nonneg hz.le _),
      Real.rpow_def_of_pos hz]
    apply (le_div_iff₀ ht).mpr
    let v := (-Real.log z)*t
    have hv : -v = Real.log z*t := by simp [v]
    calc
      -Real.log z * Real.exp (Real.log z*t) * t = v * Real.exp (-v) := by
        rw [hv]
        dsimp [v]
        ring
      _ ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one v
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)

/-- A positive contraction has the spectral derivative multiplier bounded
uniformly in operator norm by the reciprocal of the positive time. -/
theorem norm_cfc_log_mul_rpow_le_one_div
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : 0 ≤ A) (hA₁ : ‖A‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    ‖cfc (fun z : ℝ => Real.log z * z^t) A‖ ≤ 1/t := by
  obtain _ | _ := subsingleton_or_nontrivial H
  · have hZ : cfc (fun z : ℝ => Real.log z * z^t) A = (0 : H →L[ℂ] H) :=
      Subsingleton.elim _ _
    rw [hZ, norm_zero]
    exact div_nonneg zero_le_one ht.le
  · apply norm_cfc_le (div_nonneg zero_le_one ht.le)
    intro z hz
    exact norm_log_mul_rpow_le_one_div (spectrum_nonneg_of_nonneg hA hz)
      ((Real.le_norm_self z).trans ((spectrum.norm_le_norm_of_mem hz).trans hA₁)) ht

/-- Positive-time norm derivative bound for a strongly continuous positive
semigroup whose time-one operator is contractive. -/
theorem positiveSemigroup_deriv_norm_le_one_div
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ℝ≥0 → H →L[ℂ] H) (h0 : S 0 = 1)
    (hS : ∀ s t, S (s+t) = S s * S t) (hP : ∀ t, 0 ≤ S t)
    (hStrong : ∀ v, Continuous (fun t => S t v)) (hOne : ‖S 1‖ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ‖deriv (fun s : ℝ => S s.toNNReal) t‖ ≤ 1/t := by
  rw [(positiveSemigroup_hasDerivAt S h0 hS hP hStrong ht).deriv]
  exact norm_cfc_log_mul_rpow_le_one_div (S 1) (hP 1) hOne ht

/-- Translate the first derivative through a fixed earlier time of a
semigroup. The derivative acts in the first factor. -/
theorem deriv_nnrealSemigroup_eq_mul
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (S : ℝ≥0 → A) (hS : ∀ r s, S (r+s) = S r * S s)
    {u t : ℝ} (hu : 0 < u) (hut : u < t)
    (hD : HasDerivAt (fun r : ℝ => S r.toNNReal)
      (deriv (fun r : ℝ => S r.toNNReal) u) u) :
    deriv (fun r : ℝ => S r.toNNReal) t =
      (deriv (fun r : ℝ => S r.toNNReal) u) * S (t-u).toNNReal := by
  let T (r : ℝ) := S r.toNNReal
  let v := t-u
  have hShift : HasDerivAt (fun r : ℝ => T (r-v)) (deriv T u) t := by
    have h := hD.scomp_of_eq t ((hasDerivAt_id t).sub_const v)
      (show u = id t - v from by dsimp [v]; ring)
    simpa only [Function.comp_def, id_eq, one_smul] using h
  apply ((hShift.mul_const (T v)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [lt_mem_nhds (show v < t by dsimp [v]; linarith)] with r hr
  change S r.toNNReal = S (r-v).toNNReal * S v.toNNReal
  rw [← hS, ← Real.toNNReal_add (sub_nonneg.mpr hr.le) (sub_nonneg.mpr hut.le), sub_add_cancel]

/-- The second derivative is the product of the first derivatives at the
two positive times of any fixed split. -/
theorem hasDerivAt_deriv_nnrealSemigroup
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (S : ℝ≥0 → A) (hS : ∀ r s, S (r+s) = S r * S s)
    (hD : ∀ {r : ℝ}, 0 < r → HasDerivAt (fun z : ℝ => S z.toNNReal)
      (deriv (fun z : ℝ => S z.toNNReal) r) r)
    {u t : ℝ} (hu : 0 < u) (hut : u < t) :
    let T (r : ℝ) := S r.toNNReal
    HasDerivAt (deriv T) (deriv T u * deriv T (t-u)) t := by
  let T (r : ℝ) := S r.toNNReal
  have hShift : HasDerivAt (fun r : ℝ => T (r-u)) (deriv T (t-u)) t := by
    have h := (hD (sub_pos.mpr hut)).scomp t ((hasDerivAt_id t).sub_const u)
    simpa only [Function.comp_def, id_eq, one_smul] using h
  apply (hShift.const_mul (deriv T u)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hut] with r hr
  exact deriv_nnrealSemigroup_eq_mul S hS hu hr (hD hu)

section ActualScalar

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

/-- The norm of the time derivative of the actual killed scalar action on
complex speed L² is at most the reciprocal of the positive elapsed time. -/
theorem actualLifetimeL2Operator_deriv_norm_le_one_div {t : ℝ} (ht : 0 < t) :
    ‖deriv (fun r : ℝ => actualLifetimeL2Operator F R hnull hc hk r.toNNReal) t‖ ≤ 1/t :=
  positiveSemigroup_deriv_norm_le_one_div
    (actualLifetimeL2Operator F R hnull hc hk)
    (actualLifetimeL2Operator_zero F R hnull hc hk)
    (actualLifetimeL2Operator_add F R hnull hc hk)
    (actualLifetimeL2Operator_nonneg F R hnull hc hk)
    (actualLifetimeL2Operator_stronglyContinuous F R hnull hc hk)
    (actualLifetimeL2Operator_opNorm_le F R hnull hc hk 1) ht

/-- A fixed positive split expresses the actual second operator derivative
as a product of first derivatives. -/
theorem actualLifetimeL2Operator_hasDerivAt_deriv {u t : ℝ} (hu : 0 < u) (hut : u < t) :
    let T (r : ℝ) := actualLifetimeL2Operator F R hnull hc hk r.toNNReal
    HasDerivAt (deriv T) (deriv T u * deriv T (t-u)) t :=
  hasDerivAt_deriv_nnrealSemigroup
    (actualLifetimeL2Operator F R hnull hc hk)
    (actualLifetimeL2Operator_add F R hnull hc hk)
    (fun hr => actualLifetimeL2Operator_hasDerivAt F R hnull hc hk hr) hu hut

/-- The second time derivative of the actual killed scalar action is
bounded by `4/t²`, using first-derivative estimates at the two half times. -/
theorem actualLifetimeL2Operator_deriv_deriv_norm_le {t : ℝ} (ht : 0 < t) :
    let T (r : ℝ) := actualLifetimeL2Operator F R hnull hc hk r.toNNReal
    ‖deriv (deriv T) t‖ ≤ 4/t^2 := by
  let T (r : ℝ) := actualLifetimeL2Operator F R hnull hc hk r.toNNReal
  let u := t/2
  have hu : 0 < u := half_pos ht
  have hut : u < t := half_lt_self ht
  have htu : t-u = u := by dsimp [u]; ring
  have hD := (actualLifetimeL2Operator_hasDerivAt_deriv F R hnull hc hk hu hut).deriv
  change deriv (deriv T) t = deriv T u * deriv T (t-u) at hD
  change ‖deriv (deriv T) t‖ ≤ 4/t^2
  rw [hD, htu]
  have hB : ‖deriv T u‖ ≤ 1/u := actualLifetimeL2Operator_deriv_norm_le_one_div F R hnull hc hk hu
  calc
    ‖deriv T u * deriv T u‖ ≤ ‖deriv T u‖ * ‖deriv T u‖ := norm_mul_le _ _
    _ ≤ (1/u)*(1/u) := mul_le_mul hB hB (norm_nonneg _) (div_nonneg zero_le_one hu.le)
    _ = 4/t^2 := by
      dsimp [u]
      field_simp [ht.ne']
      norm_num

end ActualScalar

end InterlacingDiffusions.Stochastic.ScalarStartLaw
