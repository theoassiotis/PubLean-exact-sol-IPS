module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! A test function that counts both inward pushes of a coordinate between
two separated walls. -/

@[expose] public section
noncomputable section

namespace InterlacingDiffusions.Reflection

/-- The test is nonnegative on the live interval and vanishes at its walls. -/
def intervalPushPotential (l x r : ℝ) : ℝ :=
  (x - l) * (r - x) / (r - l)

theorem intervalPushPotential_bounds {l x r : ℝ} (hl : l ≤ x) (hr : x ≤ r) (hg : l < r) :
    0 ≤ intervalPushPotential l x r ∧ intervalPushPotential l x r ≤ (r - l) / 4 := by
  constructor
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)) (sub_nonneg.mpr hg.le)
  · rw [intervalPushPotential, div_le_iff₀ (sub_pos.mpr hg)]
    nlinarith [sq_nonneg (x - l - (r - x))]

theorem contDiffOn_intervalPushPotential (k : WithTop ℕ∞) :
    ContDiffOn ℝ k (fun p : ℝ × ℝ × ℝ => intervalPushPotential p.1 p.2.1 p.2.2)
      {p | p.1 < p.2.2} := by
  unfold intervalPushPotential
  apply ContDiffOn.div
  · fun_prop
  · fun_prop
  · intro p hp
    exact (sub_pos.mpr hp).ne'

/-- Derivative in the constrained coordinate. -/
theorem hasDerivAt_intervalPushPotential_position (l x r : ℝ) :
    HasDerivAt (fun u => intervalPushPotential l u r) ((l + r - 2 * x) / (r - l)) x := by
  unfold intervalPushPotential
  convert (((hasDerivAt_id x).sub (hasDerivAt_const x l)).mul
    ((hasDerivAt_const x r).sub (hasDerivAt_id x))).div_const (r - l) using 1
  · rfl
  · simp only [Pi.sub_apply, id_eq]
    ring

/-- Derivative in the lower wall. -/
theorem hasDerivAt_intervalPushPotential_lower {l x r : ℝ} (hg : l < r) :
    HasDerivAt (fun u => intervalPushPotential u x r) (-(r - x)^2 / (r - l)^2) l := by
  unfold intervalPushPotential
  have h := (((hasDerivAt_const l x).sub (hasDerivAt_id l)).mul_const (r - x)).div
    ((hasDerivAt_const l r).sub (hasDerivAt_id l)) (sub_pos.mpr hg).ne'
  convert h using 1
  · rfl
  · simp only [Pi.sub_apply, id_eq]
    ring

/-- Derivative in the upper wall. -/
theorem hasDerivAt_intervalPushPotential_upper {l x r : ℝ} (hg : l < r) :
    HasDerivAt (fun u => intervalPushPotential l x u) ((x - l)^2 / (r - l)^2) r := by
  unfold intervalPushPotential
  have h := (((hasDerivAt_id r).sub (hasDerivAt_const r x)).const_mul (x - l)).div
    ((hasDerivAt_id r).sub (hasDerivAt_const r l)) (sub_pos.mpr hg).ne'
  convert h using 1
  · rfl
  · simp only [Pi.sub_apply, id_eq]
    ring

theorem deriv_intervalPushPotential_wall_contacts {l r : ℝ} (hg : l < r) :
    deriv (fun u => intervalPushPotential l u r) l = 1 ∧
    deriv (fun u => intervalPushPotential l u r) r = -1 := by
  have hne : r - l ≠ 0 := (sub_pos.mpr hg).ne'
  constructor
  · rw [(hasDerivAt_intervalPushPotential_position l l r).deriv,
      show l + r - 2 * l = r - l by ring, div_self hne]
  · rw [(hasDerivAt_intervalPushPotential_position l r r).deriv,
      show l + r - 2 * r = -(r - l) by ring, neg_div, div_self hne]

theorem deriv_intervalPushPotential_abs_le_one {l x r : ℝ}
    (hl : l ≤ x) (hr : x ≤ r) (hg : l < r) :
    |deriv (fun u => intervalPushPotential l u r) x| ≤ 1 ∧
    |deriv (fun u => intervalPushPotential u x r) l| ≤ 1 ∧
    |deriv (fun u => intervalPushPotential l x u) r| ≤ 1 := by
  have hgap := sub_pos.mpr hg
  have hgapSq : 0 < (r-l)^2 := pow_pos hgap _
  have hL : |r - x| ≤ r-l := by rw [abs_of_nonneg (sub_nonneg.mpr hr)]; linarith
  have hR : |x - l| ≤ r-l := by rw [abs_of_nonneg (sub_nonneg.mpr hl)]; linarith
  have hA : |l + r - 2*x| ≤ r-l :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · rw [(hasDerivAt_intervalPushPotential_position l x r).deriv, abs_div,
      abs_of_pos hgap, div_le_iff₀ hgap, one_mul]
    exact hA
  · constructor
    · rw [(hasDerivAt_intervalPushPotential_lower (x := x) hg).deriv, abs_div, abs_neg,
        abs_of_nonneg (sq_nonneg _), abs_of_pos hgapSq, div_le_iff₀ hgapSq, one_mul]
      exact sq_le_sq.mpr (by simpa [abs_of_pos hgap] using hL)
    · rw [(hasDerivAt_intervalPushPotential_upper (x := x) hg).deriv, abs_div,
        abs_of_nonneg (sq_nonneg _), abs_of_pos hgapSq, div_le_iff₀ hgapSq, one_mul]
      exact sq_le_sq.mpr (by simpa [abs_of_pos hgap] using hR)

/-- The quadratic variation contribution of the constrained coordinate. -/
theorem hasDerivAt_intervalPushPotential_position_deriv (l x r : ℝ) :
    HasDerivAt (fun u => deriv (fun v => intervalPushPotential l v r) u)
      (-2 / (r-l)) x := by
  simp_rw [(hasDerivAt_intervalPushPotential_position l _ r).deriv]
  convert ((hasDerivAt_const x (l+r)).sub ((hasDerivAt_id x).const_mul 2)).div_const (r-l) using 1
  · rfl
  · norm_num


theorem hasDerivAt_intervalPushPotential_lower_deriv {l x r : ℝ} (hg : l < r) :
    HasDerivAt (fun u => deriv (fun v => intervalPushPotential v x r) u)
      (-2 * (r-x)^2 / (r-l)^3) l := by
  have h := (hasDerivAt_const l (-(r-x)^2)).div
    (((hasDerivAt_const l r).sub (hasDerivAt_id l)).pow 2)
      (pow_ne_zero _ (sub_pos.mpr hg).ne')
  have hd : HasDerivAt (fun u => -(r-x)^2 / (r-u)^2)
      (-2 * (r-x)^2 / (r-l)^3) l := by
    convert h using 1
    · rfl
    · simp only [Pi.pow_apply, Pi.sub_apply, id_eq, Nat.cast_ofNat]
      field_simp [(sub_pos.mpr hg).ne']
      ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_id.continuousAt (x := l)).eventually_lt continuousAt_const hg]
    with u hu
  exact (hasDerivAt_intervalPushPotential_lower (x := x) hu).deriv

theorem hasDerivAt_intervalPushPotential_upper_deriv {l x r : ℝ} (hg : l < r) :
    HasDerivAt (fun u => deriv (fun v => intervalPushPotential l x v) u)
      (-2 * (x-l)^2 / (r-l)^3) r := by
  have h := (hasDerivAt_const r ((x-l)^2)).div
    (((hasDerivAt_id r).sub (hasDerivAt_const r l)).pow 2)
      (pow_ne_zero _ (sub_pos.mpr hg).ne')
  have hd : HasDerivAt (fun u => (x-l)^2 / (u-l)^2)
      (-2 * (x-l)^2 / (r-l)^3) r := by
    convert h using 1
    · rfl
    · simp only [Pi.pow_apply, Pi.sub_apply, id_eq, Nat.cast_ofNat]
      field_simp [(sub_pos.mpr hg).ne']
      ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_const.eventually_lt (continuous_id.continuousAt (x := r)) hg]
    with u hu
  exact (hasDerivAt_intervalPushPotential_upper (x := x) hu).deriv

/-- The independent Brownian generator test is bounded below by the inverse
gap term that is integrable under the Brownian entrance law. -/
theorem intervalPushPotential_laplacian_lower {l x r : ℝ}
    (hl : l ≤ x) (hr : x ≤ r) (hg : l < r) :
    -3 / (r-l) ≤
      (deriv (deriv (fun v => intervalPushPotential v x r)) l +
        deriv (deriv (fun v => intervalPushPotential l v r)) x +
        deriv (deriv (fun v => intervalPushPotential l x v)) r) / 2 := by
  rw [(hasDerivAt_intervalPushPotential_lower_deriv (x := x) hg).deriv,
    (hasDerivAt_intervalPushPotential_position_deriv l x r).deriv,
    (hasDerivAt_intervalPushPotential_upper_deriv (x := x) hg).deriv]
  have hgap := sub_pos.mpr hg
  have hl2 : (r-x)^2 ≤ (r-l)^2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (sub_nonneg.mpr hr), abs_of_pos hgap]; linarith)
  have hr2 : (x-l)^2 ≤ (r-l)^2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_pos hgap]; linarith)
  field_simp [hgap.ne']
  nlinarith

end InterlacingDiffusions.Reflection
