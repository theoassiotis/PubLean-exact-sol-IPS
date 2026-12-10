module

public import InfiniteDyson.FiniteGapDrift
public import InfiniteDyson.FiniteDysonInputs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Finite pathwise uniqueness for the ordered Dyson equation (1.1), the
finite-dimensional uniqueness invoked after Lemma 8.14 in §8.3 of
Assiotis–Li, arXiv:2609.26386v1. This special-case proof uses dissipativity
of the finite interaction field and the fundamental theorem of calculus. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

/-- Reciprocal repulsion is dissipative when the two directed distances
have the same nonzero sign. -/
theorem sub_mul_inv_sub_inv_nonpos {a b : ℝ} (hab : 0 < a * b) :
    (a - b) * (a⁻¹ - b⁻¹) ≤ 0 := by
  have ha : a ≠ 0 := by intro h; simp [h] at hab
  have hb : b ≠ 0 := by intro h; simp [h] at hab
  calc
    (a - b) * (a⁻¹ - b⁻¹) = -(a - b) ^ 2 / (a * b) := by
      field_simp
      ring
    _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hab.le

/-- The finite ordered Dyson interaction field is dissipative. Pairing the
two orientations of each particle pair yields the reciprocal identity above. -/
theorem finiteDrift_dissipative (I : Finset ℤ) (x y : ℤ → ℝ)
    (hx : StrictMonoOn x (↑I : Set ℤ)) (hy : StrictMonoOn y (↑I : Set ℤ)) :
    (∑ i ∈ I, (x i - y i) * (finiteDrift I x i - finiteDrift I y i)) ≤ 0 := by
  let q := fun i j => (x i - y i) * ((x i - x j)⁻¹ - (y i - y j)⁻¹)
  have hpair (i : ℤ) (hi : i ∈ I) (j : ℤ) (hj : j ∈ I) : q i j + q j i ≤ 0 := by
    by_cases hij : i = j
    · subst j
      simp [q]
    · have hab : 0 < (x i - x j) * (y i - y j) := by
        rcases lt_or_gt_of_ne hij with hij | hij
        · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx hi hj hij)) (sub_neg.mpr (hy hi hj hij))
        · exact mul_pos (sub_pos.mpr (hx hj hi hij)) (sub_pos.mpr (hy hj hi hij))
      have he : q i j + q j i =
          ((x i - x j) - (y i - y j)) * ((x i - x j)⁻¹ - (y i - y j)⁻¹) := by
        have hxrev : (x j - x i)⁻¹ = -(x i - x j)⁻¹ := by rw [← neg_sub (x i) (x j), inv_neg]
        have hyrev : (y j - y i)⁻¹ = -(y i - y j)⁻¹ := by rw [← neg_sub (y i) (y j), inv_neg]
        dsimp [q]
        rw [hxrev, hyrev]
        ring
      rw [he]
      exact sub_mul_inv_sub_inv_nonpos hab
  have hs : (∑ i ∈ I, ∑ j ∈ I, (q i j + q j i)) ≤ 0 :=
    Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj => hpair i hi j hj
  simp only [Finset.sum_add_distrib] at hs
  have hswap : (∑ i ∈ I, ∑ j ∈ I, q j i) = ∑ i ∈ I, ∑ j ∈ I, q i j := Finset.sum_comm
  rw [hswap] at hs
  have hq : (∑ i ∈ I, ∑ j ∈ I, q i j) ≤ 0 := by linarith
  simpa only [finiteDrift_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, q] using hq

/-- Deterministic contraction for two finite ordered Dyson rows with common
noise. The squared difference energy has nonpositive derivative. -/
theorem finiteDyson_paths_contract (I : Finset ℤ) (β : ℝ) (hβ : 0 ≤ β)
    (x y : ℤ → ℝ) (B X Y : ℤ → Time → ℝ)
    (hXc : ∀ i ∈ I, Continuous (X i)) (hYc : ∀ i ∈ I, Continuous (Y i))
    (hXo : ∀ t, StrictMonoOn (fun i => X i t) (↑I : Set ℤ))
    (hYo : ∀ t, StrictMonoOn (fun i => Y i t) (↑I : Set ℤ))
    (hXe : ∀ i ∈ I, ∀ T : Time,
      X i T = x i + B i T + β / 2 *
        ∫ r in (0 : ℝ)..(T : ℝ), finiteDrift I (fun j => X j r.toNNReal) i)
    (hYe : ∀ i ∈ I, ∀ T : Time,
      Y i T = y i + B i T + β / 2 *
        ∫ r in (0 : ℝ)..(T : ℝ), finiteDrift I (fun j => Y j r.toNNReal) i) :
    ∀ T : Time, (∑ i ∈ I, (X i T - Y i T) ^ 2) ≤ ∑ i ∈ I, (x i - y i) ^ 2 := by
  let d := fun (i : ℤ) (r : ℝ) => β / 2 *
    (finiteDrift I (fun j => X j r.toNNReal) i - finiteDrift I (fun j => Y j r.toNNReal) i)
  let D := fun (i : ℤ) (t : ℝ) => x i - y i + ∫ r in (0 : ℝ)..t, d i r
  let E := fun t : ℝ => ∑ i ∈ I, D i t ^ 2
  have hXdrift (i : ℤ) (hi : i ∈ I) :
      Continuous (fun r : ℝ => finiteDrift I (fun j => X j r.toNNReal) i) :=
    (continuous_finiteDrift I (fun t j => X j t) hXc
      (fun t i j hi hj hij => hXo t hi hj hij) hi).comp continuous_real_toNNReal
  have hYdrift (i : ℤ) (hi : i ∈ I) :
      Continuous (fun r : ℝ => finiteDrift I (fun j => Y j r.toNNReal) i) :=
    (continuous_finiteDrift I (fun t j => Y j t) hYc
      (fun t i j hi hj hij => hYo t hi hj hij) hi).comp continuous_real_toNNReal
  have hdc (i : ℤ) (hi : i ∈ I) : Continuous (d i) :=
    ((hXdrift i hi).sub (hYdrift i hi)).const_mul (β / 2)
  have hD (i : ℤ) (hi : i ∈ I) (t : ℝ) : HasDerivAt (D i) (d i t) t :=
    (intervalIntegral.integral_hasDerivAt_right ((hdc i hi).intervalIntegrable _ _)
      (hdc i hi).aestronglyMeasurable.stronglyMeasurableAtFilter (hdc i hi).continuousAt).const_add _
  have hdiff (i : ℤ) (hi : i ∈ I) (t : ℝ) (ht : 0 ≤ t) :
      D i t = X i t.toNNReal - Y i t.toNNReal := by
    dsimp [D, d]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((hXdrift i hi).intervalIntegrable _ _)
        ((hYdrift i hi).intervalIntegrable _ _), hXe i hi, hYe i hi]
    simp only [Real.coe_toNNReal t ht]
    ring
  have hE (t : ℝ) : HasDerivAt E (∑ i ∈ I, 2 * D i t * d i t) t := by
    convert! HasDerivAt.fun_sum (u := I) (fun i hi => (hD i hi t).pow 2) using 1
    simp
  have hEnonpos (t : ℝ) (ht : 0 ≤ t) : deriv E t ≤ 0 := by
    rw [(hE t).deriv]
    have hdiss := finiteDrift_dissipative I (fun i => X i t.toNNReal) (fun i => Y i t.toNNReal)
      (hXo t.toNNReal) (hYo t.toNNReal)
    calc
      (∑ i ∈ I, 2 * D i t * d i t) =
          β * ∑ i ∈ I, (X i t.toNNReal - Y i t.toNNReal) *
            (finiteDrift I (fun j => X j t.toNNReal) i - finiteDrift I (fun j => Y j t.toNNReal) i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hdiff i hi t ht]
        dsimp [d]
        ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ hdiss
  have hEdiff : Differentiable ℝ E := fun t => (hE t).differentiableAt
  have hEmono : AntitoneOn E (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hEdiff.continuous.continuousOn hEdiff.differentiableOn
    intro t ht
    exact hEnonpos t (le_of_lt (show 0 < t by simpa using ht))
  have hEzero : E 0 = ∑ i ∈ I, (x i - y i) ^ 2 := by simp [E, D]
  intro T
  have hEt := hEmono (show (0 : ℝ) ∈ Ici 0 by simp)
    (show (T : ℝ) ∈ Ici 0 from T.coe_nonneg) T.coe_nonneg
  rw [hEzero] at hEt
  have hsum : E (T : ℝ) = ∑ i ∈ I, (X i T - Y i T) ^ 2 := by
    dsimp only [E]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hdiff i hi T T.coe_nonneg, Real.toNNReal_coe]
  rwa [hsum] at hEt

/-- With the same initial row, deterministic contraction gives pathwise
uniqueness directly, without an assumption on the common noise law. -/
theorem finiteDyson_paths_unique (I : Finset ℤ) (β : ℝ) (hβ : 0 ≤ β)
    (x : ℤ → ℝ) (B X Y : ℤ → Time → ℝ)
    (hXc : ∀ i ∈ I, Continuous (X i)) (hYc : ∀ i ∈ I, Continuous (Y i))
    (hXo : ∀ t, StrictMonoOn (fun i => X i t) (↑I : Set ℤ))
    (hYo : ∀ t, StrictMonoOn (fun i => Y i t) (↑I : Set ℤ))
    (hXe : ∀ i ∈ I, ∀ T : Time,
      X i T = x i + B i T + β / 2 *
        ∫ r in (0 : ℝ)..(T : ℝ), finiteDrift I (fun j => X j r.toNNReal) i)
    (hYe : ∀ i ∈ I, ∀ T : Time,
      Y i T = x i + B i T + β / 2 *
        ∫ r in (0 : ℝ)..(T : ℝ), finiteDrift I (fun j => Y j r.toNNReal) i) :
    ∀ i ∈ I, ∀ T : Time, X i T = Y i T := by
  intro i hi T
  have hsum : (∑ j ∈ I, (X j T - Y j T) ^ 2) ≤ 0 := by
    simpa using finiteDyson_paths_contract I β hβ x x B X Y hXc hYc hXo hYo hXe hYe T
  have hi0 : (X i T - Y i T) ^ 2 ≤ 0 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (X j T - Y j T)) hi).trans hsum
  exact sub_eq_zero.mp (by nlinarith)

theorem FiniteDysonSolution.pathwise_contract
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F G : Filtration Time m} {B X Y : Particles Ω} {β : ℝ}
    {I : Finset ℤ} {x y : ℤ → ℝ} (hβ : 0 ≤ β)
    (hX : FiniteDysonSolution P F B β I x X) (hY : FiniteDysonSolution P G B β I y Y) :
    ∀ᵐ ω ∂P, ∀ T : Time,
      (∑ i ∈ I, (X i T ω - Y i T ω) ^ 2) ≤ ∑ i ∈ I, (x i - y i) ^ 2 := by
  filter_upwards [hX.2, hY.2] with ω hx hy
  exact finiteDyson_paths_contract I β hβ x y (fun i t => B i t ω)
    (fun i t => X i t ω) (fun i t => Y i t ω) hx.1 hy.1
    (fun t i hi j hj hij => hx.2.1 t i j hi hj hij)
    (fun t i hi j hj hij => hy.2.1 t i j hi hj hij)
    (fun i hi T => (hx.2.2 i hi T).2) (fun i hi T => (hy.2.2 i hi T).2)

/-- Pathwise uniqueness for supplied finite noncolliding Dyson solutions,
for every β ≥ 0. This proves directly the special finite uniqueness input
used in §8.3 after Lemma 8.14; no stochastic existence theorem is assumed. -/
theorem FiniteDysonSolution.pathwise_unique
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F G : Filtration Time m} {B X Y : Particles Ω} {β : ℝ}
    {I : Finset ℤ} {x : ℤ → ℝ} (hβ : 0 ≤ β)
    (hX : FiniteDysonSolution P F B β I x X) (hY : FiniteDysonSolution P G B β I x Y) :
    ∀ᵐ ω ∂P, ∀ i ∈ I, ∀ T : Time, X i T ω = Y i T ω := by
  filter_upwards [hX.2, hY.2] with ω hx hy
  exact finiteDyson_paths_unique I β hβ x (fun i t => B i t ω)
    (fun i t => X i t ω) (fun i t => Y i t ω) hx.1 hy.1
    (fun t i hi j hj hij => hx.2.1 t i j hi hj hij)
    (fun t i hi j hj hij => hy.2.1 t i j hi hj hij)
    (fun i hi T => (hx.2.2 i hi T).2) (fun i hi T => (hy.2.2 i hi T).2)

end
end InfiniteDyson
