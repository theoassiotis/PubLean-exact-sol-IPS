module

public import InfiniteDyson.Particles
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Initial-data reciprocal limits from Assiotis–Li, Remark 8.5. -/
@[expose] public section
open Filter Finset Set
open scoped BigOperators Topology
namespace InfiniteDyson
noncomputable section

/-- Telescoping the integer-indexed gaps. -/
theorem sum_realGaps_Ico (x : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, realGaps x i = x b - x a := by
  refine Int.inductionOn' b a ?_ ?_ ?_ hab
  · intro _; simp
  · intro b hab ih _
    rw [← Finset.sum_Ico_add_eq_sum_Ico_add_one hab, ih hab]
    simp only [realGaps]
    ring
  · intro b hba ih h; omega

/-- The cardinal of the gap block is the absolute label. -/
theorem gapBlock_card (m : ℤ) : ((gapBlock m).card : ℝ) = |(m : ℝ)| := by
  have hc := Int.card_Ico_of_le _ _ (show min 0 m ≤ max 0 m from min_le_max)
  have hc' : ((gapBlock m).card : ℝ) = ((max 0 m - min 0 m : ℤ) : ℝ) := by
    exact_mod_cast hc
  rw [hc', max_sub_min_eq_abs]
  simp

/-- The gap average is the absolute particle increment divided by the label size. -/
theorem gapAverage_realGaps_one {x : ℤ → ℝ} (hx : ∀ i, 0 < realGaps x i)
    (m : ℤ) :
    gapAverage (realGaps x) 1 m = |x m - x 0| / |(m : ℝ)| := by
  have hs : ∀ {a b : ℤ}, a ≤ b → x a ≤ x b := by
    intro a b hab
    have ht := sum_realGaps_Ico x hab
    have hn : 0 ≤ ∑ i ∈ Finset.Ico a b, realGaps x i :=
      Finset.sum_nonneg fun i _ => (hx i).le
    linarith
  simp only [gapAverage, Real.rpow_eq_pow, Real.rpow_one, gapBlock_card]
  unfold gapBlock
  rw [sum_realGaps_Ico x (min_le_max)]
  by_cases hm : 0 ≤ m
  · rw [min_eq_left hm, max_eq_right hm, abs_of_nonneg (sub_nonneg.mpr (hs hm))]
  · have hm' : m ≤ 0 := le_of_not_ge hm
    rw [min_eq_right hm', max_eq_left hm', abs_of_nonpos (sub_nonpos.mpr (hs hm'))]
    congr 1
    ring

/-- The signed telescoping identity, including negative labels. -/
theorem gapAverage_realGaps_mul_label {x : ℤ → ℝ}
    (hx : ∀ i, 0 < realGaps x i) {m : ℤ} (hm : m ≠ 0) :
    gapAverage (realGaps x) 1 m * (m : ℝ) = x m - x 0 := by
  have hmono : Monotone x := by
    intro a b hab
    have ht := sum_realGaps_Ico x hab
    have hn : 0 ≤ ∑ i ∈ Finset.Ico a b, realGaps x i :=
      Finset.sum_nonneg fun i _ => (hx i).le
    linarith
  rw [gapAverage_realGaps_one hx]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  by_cases hp : 0 ≤ m
  · rw [abs_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) from by exact_mod_cast hp),
      abs_of_nonneg (sub_nonneg.mpr (hmono hp))]
    exact div_mul_cancel₀ _ hm0
  · have hn : m ≤ 0 := le_of_not_ge hp
    rw [abs_of_nonpos (show (m : ℝ) ≤ 0 from by exact_mod_cast hn),
      abs_of_nonpos (sub_nonpos.mpr (hmono hn))]
    field_simp

/-- Remark 8.5: the exact error bound obtained by telescoping the mean-gap control. -/
theorem GapControls.particle_deviation {κ ρ p D M : ℝ} {x : ℤ → ℝ}
    (h : GapControls κ ρ p (realGaps x) D M) (hx : ∀ i, 0 < realGaps x i)
    {m : ℤ} (hm : m ≠ 0) :
    |x m - x 0 - ρ * (m : ℝ)| ≤ D * |(m : ℝ)| ^ (1 - κ) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hp : 0 < |(m : ℝ)| := abs_pos.mpr hm0
  have hid : |x m - x 0 - ρ * (m : ℝ)| =
      |(m : ℝ)| * |gapAverage (realGaps x) 1 m - ρ| := by
    rw [← gapAverage_realGaps_mul_label hx hm,
      ← sub_mul, abs_mul, mul_comm]
  have hpow : |(m : ℝ)| ^ κ * |(m : ℝ)| ^ (1 - κ) = |(m : ℝ)| := by
    rw [← Real.rpow_add hp]
    simp
  calc
    _ = |(m : ℝ)| * |gapAverage (realGaps x) 1 m - ρ| := hid
    _ = (|(m : ℝ)| ^ κ * |gapAverage (realGaps x) 1 m - ρ|) *
        |(m : ℝ)| ^ (1 - κ) := by rw [mul_assoc, mul_comm _ (|(m : ℝ)| ^ (1 - κ)), ← mul_assoc, hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h m hm).1 (Real.rpow_nonneg hp.le _)

/-- Regularity supplies the single error constant used in Remark 8.5. -/
theorem RegularGaps.particle_deviation {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℤ, m ≠ 0 →
      |x m - x 0 - ρ * (m : ℝ)| ≤ D * |(m : ℝ)| ^ (1 - κ) := by
  obtain ⟨hx, D, M, hc⟩ := h
  refine ⟨D, ?_, fun m hm => hc.particle_deviation hx hm⟩
  have h1 := (hc 1 (by norm_num)).1
  exact le_trans (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)) h1

/-- The error representation in Remark 8.5, including the zeroth label. -/
theorem RegularGaps.exists_particle_error {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ ε : ℤ → ℝ, ∀ i : ℤ,
      x i = x 0 + ρ * (i : ℝ) + ε i ∧ |ε i| ≤ D * |(i : ℝ)| ^ (1 - κ) := by
  obtain ⟨D, hD, herr⟩ := h.particle_deviation
  refine ⟨D, hD, (fun i => x i - x 0 - ρ * (i : ℝ)), fun i => ⟨by ring, ?_⟩⟩
  by_cases hi : i = 0
  · subst i
    simp only [Int.cast_zero, mul_zero, sub_self, abs_zero]
    exact mul_nonneg hD (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 0) _)
  · exact herr i hi

/-- Sublinear mean-gap errors vanish after division by the label. -/
theorem particle_error_div_tendsto_zero {κ : ℝ} (hκ : 0 < κ) (A D : ℝ) :
    Tendsto (fun n : ℕ => (A + D * (n : ℝ) ^ (1 - κ)) / (n : ℝ)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => A / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnat
  have h₂ := ((tendsto_rpow_neg_atTop hκ).comp hnat).const_mul D
  have ht := h₁.add h₂
  simp only [mul_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only [Function.comp_apply]
  have hr : (n : ℝ) ^ (1 - κ) / (n : ℝ) = (n : ℝ) ^ (-κ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_sub hn']
    congr 1
    ring
  rw [add_div, mul_div_assoc, hr]

/-- Cancellation of opposite reciprocal labels, with a quantitative error envelope. -/
theorem abs_paired_reciprocal_le {u v a e : ℝ} (ha : 0 < a)
    (hu : |u - a| ≤ e) (hv : |v + a| ≤ e) (he : e ≤ a / 2) :
    |u⁻¹ + v⁻¹| ≤ 8 * e / a ^ 2 := by
  have heu : -e ≤ u - a ∧ u - a ≤ e := abs_le.mp hu
  have hev : -e ≤ v + a ∧ v + a ≤ e := abs_le.mp hv
  have hu' : a / 2 ≤ u := by linarith
  have hv' : v ≤ -(a / 2) := by linarith
  have hu0 : u ≠ 0 := ne_of_gt (by linarith)
  have hv0 : v ≠ 0 := ne_of_lt (by linarith)
  have he0 : 0 ≤ e := (abs_nonneg _).trans hu
  have hn : |u + v| ≤ 2 * e := by
    calc
      |u + v| = |(u - a) + (v + a)| := by congr 1; ring
      _ ≤ |u - a| + |v + a| := abs_add_le _ _
      _ ≤ 2 * e := by linarith
  have hd : a ^ 2 / 4 ≤ |u * v| := by
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by linarith : 0 < a / 2) hu'),
      abs_of_neg (lt_of_le_of_lt hv' (by linarith : -(a / 2) < 0))]
    nlinarith [mul_le_mul_of_nonneg_left hu' (show 0 ≤ -v by linarith)]
  have hid : u⁻¹ + v⁻¹ = (u + v) / (u * v) := by field_simp; ring
  rw [hid, abs_div]
  calc
    _ ≤ (2 * e) / (a ^ 2 / 4) :=
      div_le_div₀ (by positivity) hn (by positivity) hd
    _ = 8 * e / a ^ 2 := by field_simp; ring

/-- The explicit paired-tail estimate in Remark 8.5 (with the universal constant `8`). -/
theorem RegularGaps.eventually_abs_paired_reciprocal_le {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      |(x (n : ℤ))⁻¹ + (x (-(n : ℤ)))⁻¹| ≤
        8 * (|x 0| + D * (n : ℝ) ^ (1 - κ)) / (ρ * (n : ℝ)) ^ 2 := by
  obtain ⟨D, hD, herr⟩ := h.particle_deviation
  refine ⟨D, hD, ?_⟩
  have ht := (particle_error_div_tendsto_zero hκ |x 0| D).eventually_le_const (half_pos hρ)
  filter_upwards [ht, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnz : (n : ℤ) ≠ 0 := by omega
  have hp := herr (n : ℤ) hnz
  have hm := herr (-(n : ℤ)) (neg_ne_zero.mpr hnz)
  simp only [Int.cast_natCast, abs_of_pos hn'] at hp
  simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_pos hn'] at hm
  have hu : |x (n : ℤ) - ρ * (n : ℝ)| ≤ |x 0| + D * (n : ℝ) ^ (1 - κ) := by
    calc
      _ = |(x (n : ℤ) - x 0 - ρ * (n : ℝ)) + x 0| := by congr 1; ring
      _ ≤ |x (n : ℤ) - x 0 - ρ * (n : ℝ)| + |x 0| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hv : |x (-(n : ℤ)) + ρ * (n : ℝ)| ≤ |x 0| + D * (n : ℝ) ^ (1 - κ) := by
    calc
      _ = |(x (-(n : ℤ)) - x 0 - ρ * (-(n : ℝ))) + x 0| := by congr 1; ring
      _ ≤ |x (-(n : ℤ)) - x 0 - ρ * (-(n : ℝ))| + |x 0| := abs_add_le _ _
      _ ≤ _ := by linarith
  apply abs_paired_reciprocal_le (mul_pos hρ hn') hu hv
  apply (div_le_iff₀ hn').mp at hn
  linarith

/-- Absolute summability after pairing opposite labels, as asserted in Remark 8.5. -/
theorem RegularGaps.summable_abs_paired_reciprocal {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) :
    Summable (fun n : ℕ => |(x (n : ℤ))⁻¹ + (x (-(n : ℤ)))⁻¹|) := by
  obtain ⟨D, hD, hb⟩ := h.eventually_abs_paired_reciprocal_le hκ hρ
  have hs₁ : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hs₂ : Summable (fun n : ℕ => (n : ℝ) ^ (-1 - κ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hs := ((hs₁.mul_left |x 0|).add (hs₂.mul_left D)).mul_left (8 / ρ ^ 2)
  apply hs.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hb, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  rw [Real.norm_eq_abs, abs_abs]
  apply hn.trans_eq
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnz : (n : ℝ) ≠ 0 := ne_of_gt hn'
  have hr₁ : (n : ℝ) ^ (1 - κ) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-1 - κ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_sub hn']
    congr 1
    norm_num
    ring
  have hr₂ : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hn'.le, Real.rpow_ofNat]
  rw [hr₂, ← hr₁]
  field_simp

/-- Regular particles eventually grow at least linearly in both label directions. -/
theorem RegularGaps.eventually_linear_bounds {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, ρ / 2 * (n : ℝ) ≤ x (n : ℤ) ∧
      x (-(n : ℤ)) ≤ -(ρ / 2 * (n : ℝ)) := by
  obtain ⟨D, hD, herr⟩ := h.particle_deviation
  have ht := (particle_error_div_tendsto_zero hκ |x 0| D).eventually_le_const (half_pos hρ)
  filter_upwards [ht, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnz : (n : ℤ) ≠ 0 := by omega
  have hp := herr (n : ℤ) hnz
  have hm := herr (-(n : ℤ)) (neg_ne_zero.mpr hnz)
  simp only [Int.cast_natCast, abs_of_pos hn'] at hp
  simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_pos hn'] at hm
  have hb := (div_le_iff₀ hn').mp hn
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hp
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  constructor <;> nlinarith [neg_abs_le (x 0), le_abs_self (x 0)]

/-- Both tails eventually avoid any fixed spatial cutoff. -/
theorem RegularGaps.eventually_outside_cutoff {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, b < |x (n : ℤ)| ∧ b < |x (-(n : ℤ))| := by
  have ht : Tendsto (fun n : ℕ => ρ / 2 * (n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos hρ)
  filter_upwards [h.eventually_linear_bounds hκ hρ, ht.eventually_gt_atTop b] with n hn hb
  constructor
  · exact hb.trans_le (hn.1.trans (le_abs_self _))
  · apply hb.trans_le
    simpa only [neg_neg] using (neg_le_neg hn.2).trans (neg_le_abs _)

/-- Cutoffs alter only finitely many opposite-label pairs. -/
theorem RegularGaps.summable_cut_paired_reciprocal {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) (b : ℝ) :
    Summable (fun n : ℕ =>
      (if b < |x (n : ℤ)| then (x (n : ℤ))⁻¹ else 0) +
      (if b < |x (-(n : ℤ))| then (x (-(n : ℤ)))⁻¹ else 0)) := by
  have hs : Summable (fun n : ℕ => (x (n : ℤ))⁻¹ + (x (-(n : ℤ)))⁻¹) :=
    summable_abs_iff.mp (h.summable_abs_paired_reciprocal hκ hρ)
  apply hs.congr_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h.eventually_outside_cutoff hκ hρ b] with n hn
  simp only [ite_eq_left hn.1, ite_eq_left hn.2]

/-- The label-symmetric cutoff sum is a sum of its centre and opposite-label pairs. -/
theorem labelReciprocal_eq_sum_pairs (b : ℝ) (x : ℤ → ℝ) (K : ℕ) :
    labelReciprocal b x K = (if b < |x 0| then (x 0)⁻¹ else 0) +
      ∑ n ∈ Finset.range K,
        ((if b < |x ((n + 1 : ℕ) : ℤ)| then (x ((n + 1 : ℕ) : ℤ))⁻¹ else 0) +
        (if b < |x (-((n + 1 : ℕ) : ℤ))| then (x (-((n + 1 : ℕ) : ℤ)))⁻¹ else 0)) := by
  induction K with
  | zero => simp [labelReciprocal, labelBlock]
  | succ K ih =>
    rw [labelReciprocal, labelBlock, Nat.cast_add_one, Finset.sum_Icc_succ_eq_add_endpoints]
    rw [← labelBlock, ← labelReciprocal, ih, Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

/-- Remark 8.5: the initial label-symmetric reciprocal limit exists for every cutoff. -/
theorem RegularGaps.exists_labelReciprocal_limit {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) (b : ℝ) :
    ∃ r : ℝ, Tendsto (labelReciprocal b x) atTop (𝓝 r) := by
  let f : ℕ → ℝ := fun n =>
    (if b < |x (n : ℤ)| then (x (n : ℤ))⁻¹ else 0) +
    (if b < |x (-(n : ℤ))| then (x (-(n : ℤ)))⁻¹ else 0)
  have hs : Summable f := h.summable_cut_paired_reciprocal hκ hρ b
  have hs' : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).mpr hs
  refine ⟨(if b < |x 0| then (x 0)⁻¹ else 0) + ∑' n, f (n + 1), ?_⟩
  convert hs'.hasSum.tendsto_sum_nat.const_add (if b < |x 0| then (x 0)⁻¹ else 0) using 1
  funext K
  exact labelReciprocal_eq_sum_pairs b x K

/-- Membership in the real part of a padded finite row. -/
theorem FiniteRow.mem_labels_of_padded_ne (a : FiniteRow) (i : ℤ)
    (hbot : a.padded i ≠ ⊥) (htop : a.padded i ≠ ⊤) : i ∈ a.labels := by
  simp only [FiniteRow.labels, Finset.mem_Icc]
  constructor
  · by_contra h
    have hi : i < a.left := lt_of_not_ge h
    simp [FiniteRow.padded, hi] at hbot
  · by_contra h
    have hi : a.right < i := lt_of_not_ge h
    by_cases hl : i < a.left
    · simp [FiniteRow.padded, hl] at hbot
    · simp [FiniteRow.padded, hl, hi] at htop

/-- Padding agrees with the real positions on the finite row. -/
theorem FiniteRow.padded_eq_coe {a : FiniteRow} {i : ℤ} (hi : i ∈ a.labels) :
    a.padded i = (a.positions i : EReal) := by
  simp only [FiniteRow.labels, Finset.mem_Icc] at hi
  simp [FiniteRow.padded, not_lt.mpr hi.1, not_lt.mpr hi.2]

/-- A fixed finite limit coordinate eventually belongs to the real row. -/
theorem eventually_mem_labels_of_padded_tendsto {a : ℕ → FiniteRow} {x : ℝ} {i : ℤ}
    (h : Tendsto (fun N => (a N).padded i) atTop (𝓝 (x : EReal))) :
    ∀ᶠ N in atTop, i ∈ (a N).labels := by
  filter_upwards [h.eventually (Ioo_mem_nhds (EReal.bot_lt_coe x) (EReal.coe_lt_top x))] with N hN
  exact (a N).mem_labels_of_padded_ne i (ne_of_gt hN.1) (ne_of_lt hN.2)

/-- Coordinatewise finite padded limits are ordinary real coordinate limits. -/
theorem positions_tendsto_of_padded_tendsto {a : ℕ → FiniteRow} {x : ℝ} {i : ℤ}
    (h : Tendsto (fun N => (a N).padded i) atTop (𝓝 (x : EReal))) :
    Tendsto (fun N => (a N).positions i) atTop (𝓝 x) := by
  have ht := (EReal.tendsto_toReal (EReal.coe_ne_top x) (EReal.coe_ne_bot x)).comp h
  simp only [EReal.toReal_coe] at ht
  apply ht.congr'
  filter_upwards [eventually_mem_labels_of_padded_tendsto h] with N hN
  dsimp only [Function.comp_apply]
  rw [FiniteRow.padded_eq_coe hN, EReal.toReal_coe]

/-- A positive cutoff reciprocal is continuous away from its two cutoff points. -/
theorem tendsto_cut_reciprocal {α : Type*} {l : Filter α} {y : α → ℝ} {x b : ℝ}
    (hy : Tendsto y l (𝓝 x)) (hb : 0 < b) (hx : |x| ≠ b) :
    Tendsto (fun n => if b < |y n| then (y n)⁻¹ else 0) l
      (𝓝 (if b < |x| then x⁻¹ else 0)) := by
  by_cases h : b < |x|
  · have hx0 : x ≠ 0 := by intro hx0; simp [hx0] at h; linarith
    rw [ite_eq_left h]
    apply (hy.inv₀ hx0).congr'
    filter_upwards [hy.abs.eventually (Ioi_mem_nhds h)] with n hn
    exact (ite_eq_left hn).symm
  · have h' : |x| < b := lt_of_le_of_ne (le_of_not_gt h) hx
    rw [ite_eq_right h]
    apply tendsto_const_nhds.congr'
    filter_upwards [hy.abs.eventually (Iio_mem_nhds h')] with n hn
    exact (ite_eq_right (not_lt.mpr hn.le)).symm

/-- Changing spatial cutoffs produces a function supported in a bounded annulus. -/
def reciprocalCutoffChange (b c y : ℝ) : ℝ :=
  (if c < |y| then y⁻¹ else 0) - (if b < |y| then y⁻¹ else 0)

/-- Outside both cutoffs, their change vanishes. -/
theorem reciprocalCutoffChange_eq_zero {b c y : ℝ} (hy : max b c < |y|) :
    reciprocalCutoffChange b c y = 0 := by
  simp only [reciprocalCutoffChange, ite_eq_left ((le_max_right b c).trans_lt hy),
    ite_eq_left ((le_max_left b c).trans_lt hy), sub_self]

/-- Two bounding labels confine every cutoff-change summand to a fixed label interval. -/
theorem sum_reciprocalCutoffChange_restrict {I : Finset ℤ} {x : ℤ → ℝ}
    {L U : ℤ} {b c : ℝ} (hLU : L ≤ U) (hsub : Finset.Icc L U ⊆ I)
    (hx : StrictMonoOn x (I : Set ℤ))
    (hL : x L < -max b c) (hU : max b c < x U) :
    ∑ i ∈ I, reciprocalCutoffChange b c (x i) =
      ∑ i ∈ Finset.Icc L U, reciprocalCutoffChange b c (x i) := by
  symm
  apply Finset.sum_subset hsub
  intro i hi hnot
  have hLi : L ∈ I := hsub (Finset.mem_Icc.mpr ⟨le_rfl, hLU⟩)
  have hUi : U ∈ I := hsub (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩)
  apply reciprocalCutoffChange_eq_zero
  by_cases hil : i < L
  · have hi' := hx hi hLi hil
    exact (show max b c < -(x i) by linarith).trans_le (neg_le_abs _)
  · have hiu : U < i := by simp only [Finset.mem_Icc] at hnot; omega
    exact (hU.trans (hx hUi hi hiu)).trans_le (le_abs_self _)

/-- Strict ordering follows directly from positive gaps. -/
theorem RegularGaps.strictMono {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) : StrictMono x := by
  apply strictMono_int_of_lt_succ
  intro i
  exact sub_pos.mp (h.1 i)

/-- A regular configuration has bounding labels outside any bounded spatial interval. -/
theorem RegularGaps.exists_bounding_labels {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) (R : ℝ) :
    ∃ K : ℕ, 0 < K ∧ x (-(K : ℤ)) < -R ∧ R < x (K : ℤ) := by
  have ht : Tendsto (fun n : ℕ => ρ / 2 * (n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos hρ)
  obtain ⟨K, hK, hb, hpos⟩ :=
    ((h.eventually_linear_bounds hκ hρ).and
      ((ht.eventually_gt_atTop R).and (eventually_gt_atTop (0 : ℕ)))).exists
  refine ⟨K, hpos, ?_, hb.trans_le hK.1⟩
  linarith [hK.2]

/-- On a bounded annulus, coordinatewise padded convergence gives reciprocal-sum convergence. -/
theorem finiteRow_reciprocal_change_tendsto {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hxb : ∀ i, |x i| ≠ b) (hxc : ∀ i, |x i| ≠ c)
    (K : ℕ) (hL : x (-(K : ℤ)) < -max b c) (hU : max b c < x (K : ℤ)) :
    Tendsto (fun N => (a N).reciprocal c - (a N).reciprocal b) atTop
      (𝓝 (∑ i ∈ labelBlock K, reciprocalCutoffChange b c (x i))) := by
  have ht : Tendsto
      (fun N => ∑ i ∈ labelBlock K, reciprocalCutoffChange b c ((a N).positions i)) atTop
      (𝓝 (∑ i ∈ labelBlock K, reciprocalCutoffChange b c (x i))) := by
    apply tendsto_finsetSum
    intro i hi
    exact (tendsto_cut_reciprocal (positions_tendsto_of_padded_tendsto (hlim i)) hc (hxc i)).sub
      (tendsto_cut_reciprocal (positions_tendsto_of_padded_tendsto (hlim i)) hb (hxb i))
  apply ht.congr'
  filter_upwards [eventually_mem_labels_of_padded_tendsto (hlim (-(K : ℤ))),
    eventually_mem_labels_of_padded_tendsto (hlim (K : ℤ)),
    (positions_tendsto_of_padded_tendsto (hlim (-(K : ℤ)))).eventually (Iio_mem_nhds hL),
    (positions_tendsto_of_padded_tendsto (hlim (K : ℤ))).eventually (Ioi_mem_nhds hU)] with
    N hNl hNu hNL hNU
  symm
  calc
    _ = ∑ i ∈ (a N).labels, reciprocalCutoffChange b c ((a N).positions i) := by
      simp only [FiniteRow.reciprocal, reciprocalCutoffChange, Finset.sum_sub_distrib]
    _ = _ := by
      apply sum_reciprocalCutoffChange_restrict (by omega : -(K : ℤ) ≤ K) ?_
        (hx := by simpa only [FiniteRow.labels, Finset.coe_Icc] using (a N).ordered) hNL hNU
      intro i hi
      simp only [FiniteRow.labels, Finset.mem_Icc] at hNl hNu ⊢
      simp only [Finset.mem_Icc] at hi
      omega

/-- The infinite cutoff change stabilizes exactly on the same bounded label interval. -/
theorem eventually_labelReciprocal_change_eq {x : ℤ → ℝ} (hx : StrictMono x)
    {b c : ℝ} (K₀ : ℕ) (hL : x (-(K₀ : ℤ)) < -max b c)
    (hU : max b c < x (K₀ : ℤ)) :
    ∀ᶠ K : ℕ in atTop, labelReciprocal c x K - labelReciprocal b x K =
      ∑ i ∈ labelBlock K₀, reciprocalCutoffChange b c (x i) := by
  filter_upwards [eventually_ge_atTop K₀] with K hK
  calc
    _ = ∑ i ∈ labelBlock K, reciprocalCutoffChange b c (x i) := by
      simp only [labelReciprocal, reciprocalCutoffChange, Finset.sum_sub_distrib]
    _ = _ := by
      apply sum_reciprocalCutoffChange_restrict (by omega : -(K₀ : ℤ) ≤ K₀) ?_
        (hx := hx.strictMonoOn _) hL hU
      intro i hi
      simp only [labelBlock, Finset.mem_Icc] at hi ⊢
      exact ⟨by omega, by omega⟩

/-- The finite-to-infinite reciprocal discrepancy is independent of the admissible cutoff. -/
theorem HasReciprocalDiscrepancy.cutoff_independent {κ ρ p : ℝ} {a : ℕ → FiniteRow}
    {x : ℤ → ℝ} {b c γ : ℝ} (h : HasReciprocalDiscrepancy b a x γ)
    (hx : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hb : AdmissibleLabelCutoff b a x) (hc : AdmissibleLabelCutoff c a x) :
    HasReciprocalDiscrepancy c a x γ := by
  obtain ⟨r, hr, hfr⟩ := h
  obtain ⟨s, hs⟩ := hx.exists_labelReciprocal_limit hκ hρ c
  obtain ⟨K, hK, hL, hU⟩ := hx.exists_bounding_labels hκ hρ (max b c)
  let S := ∑ i ∈ labelBlock K, reciprocalCutoffChange b c (x i)
  have hfinite : Tendsto (fun N => (a N).reciprocal c - (a N).reciprocal b) atTop (𝓝 S) :=
    finiteRow_reciprocal_change_tendsto hlim hb.1 hc.1 hb.2.1 hc.2.1 K hL hU
  have hinfinite : Tendsto (fun K => labelReciprocal c x K - labelReciprocal b x K)
      atTop (𝓝 S) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_labelReciprocal_change_eq hx.strictMono K hL hU] with k hk
    exact hk.symm
  have hS : s - r = S := tendsto_nhds_unique (hs.sub hr) hinfinite
  refine ⟨s, hs, ?_⟩
  have ht := hfr.add hfinite
  have hid : r + γ + S = s + γ := by linarith
  rw [hid] at ht
  convert ht using 1
  funext N
  ring

/-- The initial-data conjunct of Theorem B, with its normalization of `γ`. -/
theorem RegularGaps.reciprocal_discrepancy_all_cutoffs {κ ρ p : ℝ} {a : ℕ → FiniteRow}
    {x : ℤ → ℝ} {b reciprocalLimit : ℝ}
    (hx : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ)
    (ha : RegularApproximation κ ρ p a x) (hb : AdmissibleLabelCutoff b a x)
    (hfinite : Tendsto (fun N => (a N).reciprocal b) atTop (𝓝 reciprocalLimit)) :
    ∀ c, AdmissibleLabelCutoff c a x →
      HasReciprocalDiscrepancy c a x
        (reciprocalLimit - limUnder atTop (labelReciprocal b x)) := by
  obtain ⟨r, hr⟩ := hx.exists_labelReciprocal_limit hκ hρ b
  have hbase : HasReciprocalDiscrepancy b a x
      (reciprocalLimit - limUnder atTop (labelReciprocal b x)) := by
    refine ⟨r, hr, ?_⟩
    rw [hr.limUnder_eq]
    rw [show r + (reciprocalLimit - r) = reciprocalLimit by ring]
    exact hfinite
  intro c hc
  exact hbase.cutoff_independent hx hκ hρ ha.1 hb hc

end
end InfiniteDyson
