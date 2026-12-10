module

public import InfiniteDyson.RegularPrincipalDrift
public import InfiniteDyson.FiniteStieltjesAlgebra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The regular limit's own Stieltjes series: Assiotis–Li, (8.61)–(8.62)
and the absolute convergence assertions following (8.76)–(8.77). -/
@[expose] public section
open Filter Finset Set
open scoped BigOperators Topology
namespace InfiniteDyson
noncomputable section

/-- Quantitative cancellation of two complex reciprocals near opposite real points. -/
theorem norm_paired_complex_reciprocal_le {u v : ℂ} {a e : ℝ} (ha : 0 < a)
    (hu : ‖u - (a : ℂ)‖ ≤ e) (hv : ‖v + (a : ℂ)‖ ≤ e) (he : e ≤ a / 2) :
    ‖u⁻¹ + v⁻¹‖ ≤ 8 * e / a ^ 2 := by
  have heu : a ≤ ‖u‖ + e := by
    calc
      a = ‖(a : ℂ)‖ := by simp [abs_of_pos ha]
      _ = ‖u - (u - (a : ℂ))‖ := by congr 1; ring
      _ ≤ ‖u‖ + ‖u - (a : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hev : a ≤ ‖v‖ + e := by
    calc
      a = ‖-(a : ℂ)‖ := by simp [abs_of_pos ha]
      _ = ‖v - (v + (a : ℂ))‖ := by congr 1; ring
      _ ≤ ‖v‖ + ‖v + (a : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hu' : a / 2 ≤ ‖u‖ := by linarith
  have hv' : a / 2 ≤ ‖v‖ := by linarith
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by linarith)
  have he0 : 0 ≤ e := (norm_nonneg _).trans hu
  have hn : ‖u + v‖ ≤ 2 * e := by
    calc
      _ = ‖(u - (a : ℂ)) + (v + (a : ℂ))‖ := by congr 1; ring
      _ ≤ ‖u - (a : ℂ)‖ + ‖v + (a : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hd : a ^ 2 / 4 ≤ ‖u * v‖ := by
    rw [norm_mul]
    nlinarith [mul_le_mul hu' hv' (by linarith : 0 ≤ a / 2) (norm_nonneg u)]
  have hid : u⁻¹ + v⁻¹ = (u + v) / (u * v) := by field_simp; ring
  rw [hid, norm_div]
  calc
    _ ≤ (2 * e) / (a ^ 2 / 4) := div_le_div₀ (by positivity) hn (by positivity) hd
    _ = 8 * e / a ^ 2 := by field_simp; ring

/-- Exact centre-and-pairs decomposition of the symmetric Stieltjes partial sums. -/
theorem stieltjesPartial_eq_sum_pairs (x : ℤ → ℝ) (z : ℂ) (K : ℕ) :
    stieltjesPartial x K z = resolvent (x 0) z + ∑ n ∈ Finset.range K,
      (resolvent (x (((n + 1 : ℕ) : ℤ))) z + resolvent (x (-((n + 1 : ℕ) : ℤ))) z) := by
  induction K with
  | zero => simp [stieltjesPartial, labelBlock]
  | succ K ih =>
    rw [stieltjesPartial, labelBlock, Nat.cast_add_one, Finset.sum_Icc_succ_eq_add_endpoints]
    rw [← labelBlock, ← stieltjesPartial, ih, Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

/-- A shared gap bound and a bounded anchor-to-spectral distance control all paired tails. -/
theorem eventually_uniform_stieltjes_pair_bound {α : Type*} {s : Set α}
    {x : α → ℤ → ℝ} {z : α → ℂ} {κ ρ p D M A : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : ∀ q ∈ s, ∀ i, 0 < realGaps (x q) i)
    (hc : ∀ q ∈ s, GapControls κ ρ p (realGaps (x q)) D M)
    (hA : ∀ q ∈ s, ‖(x q 0 : ℂ) - z q‖ ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ q ∈ s,
      ‖resolvent (x q (n : ℤ)) (z q) + resolvent (x q (-(n : ℤ))) (z q)‖ ≤
        8 * (A + D * (n : ℝ) ^ (1 - κ)) / (ρ * (n : ℝ)) ^ 2 := by
  have ht := (particle_error_div_tendsto_zero hκ A D).eventually_le_const (half_pos hρ)
  filter_upwards [ht, eventually_gt_atTop (0 : ℕ)] with n hn hn0 q hq
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnz : (n : ℤ) ≠ 0 := by omega
  have hp := (hc q hq).particle_deviation (hx q hq) hnz
  have hm := (hc q hq).particle_deviation (hx q hq) (neg_ne_zero.mpr hnz)
  simp only [Int.cast_natCast, abs_of_pos hn'] at hp
  simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_pos hn'] at hm
  have hu : ‖((x q (n : ℤ) : ℂ) - z q) - ((ρ * (n : ℝ) : ℝ) : ℂ)‖ ≤
      A + D * (n : ℝ) ^ (1 - κ) := by
    calc
      _ = ‖((x q (n : ℤ) - x q 0 - ρ * (n : ℝ) : ℝ) : ℂ) + ((x q 0 : ℂ) - z q)‖ := by
        push_cast; congr 1; ring
      _ ≤ ‖((x q (n : ℤ) - x q 0 - ρ * (n : ℝ) : ℝ) : ℂ)‖ + ‖(x q 0 : ℂ) - z q‖ := norm_add_le _ _
      _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hA q hq]
  have hv : ‖((x q (-(n : ℤ)) : ℂ) - z q) + ((ρ * (n : ℝ) : ℝ) : ℂ)‖ ≤
      A + D * (n : ℝ) ^ (1 - κ) := by
    calc
      _ = ‖((x q (-(n : ℤ)) - x q 0 - ρ * (-(n : ℝ)) : ℝ) : ℂ) + ((x q 0 : ℂ) - z q)‖ := by
        push_cast; congr 1; ring
      _ ≤ ‖((x q (-(n : ℤ)) - x q 0 - ρ * (-(n : ℝ)) : ℝ) : ℂ)‖ + ‖(x q 0 : ℂ) - z q‖ := norm_add_le _ _
      _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hA q hq]
  apply norm_paired_complex_reciprocal_le (mul_pos hρ hn') hu hv
  have := (div_le_iff₀ hn').mp hn
  linarith

/-- The symmetric Stieltjes sums converge uniformly under shared gap and anchor bounds. -/
theorem stieltjesPartial_tendstoUniformlyOn_of_gapControls {α : Type*} {s : Set α}
    {x : α → ℤ → ℝ} {z : α → ℂ} {κ ρ p D M A : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : ∀ q ∈ s, ∀ i, 0 < realGaps (x q) i)
    (hc : ∀ q ∈ s, GapControls κ ρ p (realGaps (x q)) D M)
    (hA : ∀ q ∈ s, ‖(x q 0 : ℂ) - z q‖ ≤ A) :
    TendstoUniformlyOn (fun K q => stieltjesPartial (x q) K (z q))
      (fun q => stieltjes (x q) (z q)) atTop s := by
  let f : ℕ → α → ℂ := fun n q =>
    resolvent (x q (((n + 1 : ℕ) : ℤ))) (z q) +
    resolvent (x q (-((n + 1 : ℕ) : ℤ))) (z q)
  let u : ℕ → ℝ := fun n =>
    8 * (A + D * ((n + 1 : ℕ) : ℝ) ^ (1 - κ)) / (ρ * ((n + 1 : ℕ) : ℝ)) ^ 2
  have hu : Summable u := (summable_nat_add_iff 1).mpr (summable_paired_majorant hκ A D ρ)
  have hb := eventually_uniform_stieltjes_pair_bound hκ hρ hx hc hA
  have hfu : ∀ᶠ n in atTop, ∀ q ∈ s, ‖f n q‖ ≤ u n := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hb] with n hn q hq
    exact hn q hq
  have ht := tendstoUniformlyOn_tsum_nat_eventually hu hfu
  have hcentre : TendstoUniformlyOn
      (fun K q => resolvent (x q 0) (z q) + ∑ n ∈ Finset.range K, f n q)
      (fun q => resolvent (x q 0) (z q) + ∑' n, f n q) atTop s := by
    rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
    intro ε hε
    filter_upwards [ht ε hε] with K hK q hq
    simpa only [dist_eq_norm, add_sub_add_left_eq_sub] using hK q hq
  have ht' : TendstoUniformlyOn (fun K q => stieltjesPartial (x q) K (z q))
      (fun q => resolvent (x q 0) (z q) + ∑' n, f n q) atTop s := by
    apply hcentre.congr
    exact Eventually.of_forall fun K q hq => (stieltjesPartial_eq_sum_pairs (x q) (z q) K).symm
  apply ht'.congr_right
  intro q hq
  exact (ht'.tendsto_at hq).limUnder_eq.symm

/-- Every regular initial configuration has its symmetric Stieltjes limit. -/
theorem RegularGaps.stieltjesPartial_tendsto {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) (z : ℂ) :
    Tendsto (fun K => stieltjesPartial x K z) atTop (𝓝 (stieltjes x z)) := by
  obtain ⟨hx, D, M, hc⟩ := h
  have hu : TendstoUniformlyOn (fun K (_ : Unit) => stieltjesPartial x K z)
      (fun (_ : Unit) => stieltjes x z) atTop Set.univ :=
    stieltjesPartial_tendstoUniformlyOn_of_gapControls hκ hρ (fun _ _ => hx)
      (fun _ _ => hc) (A := ‖(x 0 : ℂ) - z‖) (fun _ _ => le_rfl)
  exact hu.tendsto_at (Set.mem_univ ())

/-- The regular path's own Stieltjes series converges locally uniformly on time × ℍ,
as used before Proposition 8.21. -/
theorem RegularGapPath.stieltjesPartial_tendstoLocallyUniformlyOn
    {κ ρ p : ℝ} {x : Time → ℤ → ℝ} (h : RegularGapPath κ ρ p x)
    (hanchor : Continuous (fun t => x t 0)) (hκ : 0 < κ) (hρ : 0 < ρ) :
    TendstoLocallyUniformlyOn (fun K (q : Time × ℂ) => stieltjesPartial (x q.1) K q.2)
      (fun q => stieltjes (x q.1) q.2) atTop (Set.univ ×ˢ upperHalfPlane) := by
  have hopen : IsOpen (Set.univ ×ˢ upperHalfPlane : Set (Time × ℂ)) :=
    isOpen_univ.prod (isOpen_lt continuous_const Complex.continuous_im)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hopen]
  intro Q hQsub hQ
  obtain ⟨T, hT⟩ := (hQ.image continuous_fst).bddAbove
  obtain ⟨D, M, hc⟩ := h.2.2 T
  have hcont : Continuous (fun q : Time × ℂ => (x q.1 0 : ℂ) - q.2) :=
    (Complex.continuous_ofReal.comp (hanchor.comp continuous_fst)).sub continuous_snd
  obtain ⟨A, hA⟩ := hQ.exists_bound_of_continuousOn hcont.continuousOn
  apply stieltjesPartial_tendstoUniformlyOn_of_gapControls hκ hρ
    (fun q hq i => h.1 q.1 i) (A := A)
  · intro q hq
    exact hc q.1 (hT (Set.mem_image_of_mem Prod.fst hq))
  · exact hA

/-- The opposite-label Stieltjes pairs are absolutely summable. -/
theorem RegularGaps.summable_norm_paired_resolvent {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) (z : ℂ) :
    Summable (fun n : ℕ => ‖resolvent (x (n : ℤ)) z + resolvent (x (-(n : ℤ))) z‖) := by
  obtain ⟨hx, D, M, hc⟩ := h
  have hb := eventually_uniform_stieltjes_pair_bound (α := Unit) (s := Set.univ)
    (x := fun _ => x) (z := fun _ => z) hκ hρ (fun _ _ => hx) (fun _ _ => hc)
    (A := ‖(x 0 : ℂ) - z‖) (fun _ _ => le_rfl)
  apply (summable_paired_majorant hκ ‖(x 0 : ℂ) - z‖ D ρ).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hb] with n hn
  simpa only [norm_norm] using hn () (Set.mem_univ ())

/-- The Stieltjes limit has an absolutely convergent paired-series representation. -/
theorem RegularGaps.stieltjes_eq_resolvent_add_tsum_pairs {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) (z : ℂ) :
    stieltjes x z = resolvent (x 0) z + ∑' n : ℕ,
      (resolvent (x (((n + 1 : ℕ) : ℤ))) z + resolvent (x (-((n + 1 : ℕ) : ℤ))) z) := by
  have hs := (h.summable_norm_paired_resolvent hκ hρ z).of_norm
  have hs' := (summable_nat_add_iff 1).mpr hs
  have ht := hs'.hasSum.tendsto_sum_nat.const_add (resolvent (x 0) z)
  have ht' : Tendsto (fun K => stieltjesPartial x K z) atTop
      (𝓝 (resolvent (x 0) z + ∑' n : ℕ,
        (resolvent (x (((n + 1 : ℕ) : ℤ))) z + resolvent (x (-((n + 1 : ℕ) : ℤ))) z))) := by
    convert ht using 1
    funext K
    exact stieltjesPartial_eq_sum_pairs x z K
  exact ht'.limUnder_eq

/-- A complex number within half the radius of a nonzero real point has a small reciprocal. -/
theorem norm_inv_le_two_div_of_near_real {u : ℂ} {a e : ℝ} (ha : 0 < a)
    (hu : ‖u - (a : ℂ)‖ ≤ e) (he : e ≤ a / 2) : ‖u⁻¹‖ ≤ 2 / a := by
  have h : a ≤ ‖u‖ + e := by
    calc
      a = ‖(a : ℂ)‖ := by simp [abs_of_pos ha]
      _ = ‖u - (u - (a : ℂ))‖ := by congr 1; ring
      _ ≤ ‖u‖ + ‖u - (a : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hn : a / 2 ≤ ‖u‖ := by linarith
  rw [norm_inv]
  calc
    _ ≤ (a / 2)⁻¹ := (inv_le_inv₀ (by linarith) (by linarith)).mpr hn
    _ = 2 / a := by field_simp

/-- Natural positive and negative tail bounds combine to a cofinite integer tail bound. -/
theorem eventually_cofinite_int_of_nat_pos_neg {P : ℤ → Prop}
    (h : ∀ᶠ n : ℕ in atTop, P (n : ℤ) ∧ P (-(n : ℤ))) : ∀ᶠ i : ℤ in cofinite, P i := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [(labelBlock N).finite_toSet.compl_mem_cofinite] with i hi
  have hi' : ¬ (-(N : ℤ) ≤ i ∧ i ≤ (N : ℤ)) := by
    simpa only [Set.mem_compl_iff, Finset.mem_coe, labelBlock, Finset.mem_Icc] using hi
  have habs := Int.natCast_natAbs i
  have hn : N ≤ i.natAbs := by
    have hbound := abs_le.mp (le_of_eq habs.symm)
    omega
  by_cases hip : 0 ≤ i
  · have heq : (i.natAbs : ℤ) = i := by rw [Int.natCast_natAbs, abs_of_nonneg hip]
    simpa only [heq] using (hN i.natAbs hn).1
  · have hin : i ≤ 0 := le_of_not_ge hip
    have heq : -(i.natAbs : ℤ) = i := by rw [Int.natCast_natAbs, abs_of_nonpos hin, neg_neg]
    simpa only [heq] using (hN i.natAbs hn).2

/-- Signed-real version of the reciprocal lower-denominator estimate. -/
theorem norm_inv_le_two_div_of_near_real_signed {u : ℂ} {a e : ℝ} (ha : a ≠ 0)
    (hu : ‖u - (a : ℂ)‖ ≤ e) (he : e ≤ |a| / 2) : ‖u⁻¹‖ ≤ 2 / |a| := by
  have h : |a| ≤ ‖u‖ + e := by
    calc
      |a| = ‖(a : ℂ)‖ := by simp
      _ = ‖u - (u - (a : ℂ))‖ := by congr 1; ring
      _ ≤ ‖u‖ + ‖u - (a : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have ha' : 0 < |a| := abs_pos.mpr ha
  have hn : |a| / 2 ≤ ‖u‖ := by linarith
  rw [norm_inv]
  calc
    _ ≤ (|a| / 2)⁻¹ := (inv_le_inv₀ (by linarith) (by linarith)).mpr hn
    _ = 2 / |a| := by field_simp

/-- Individual resolvents have a uniform inverse-label bound in the tails. -/
theorem eventually_uniform_resolvent_bound {α : Type*} {s : Set α}
    {x : α → ℤ → ℝ} {z : α → ℂ} {κ ρ p D M A : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : ∀ q ∈ s, ∀ i, 0 < realGaps (x q) i)
    (hc : ∀ q ∈ s, GapControls κ ρ p (realGaps (x q)) D M)
    (hA : ∀ q ∈ s, ‖(x q 0 : ℂ) - z q‖ ≤ A) :
    ∀ᶠ i : ℤ in cofinite, ∀ q ∈ s, ‖resolvent (x q i) (z q)‖ ≤ 2 / (ρ * |(i : ℝ)|) := by
  apply eventually_cofinite_int_of_nat_pos_neg
  have ht := (particle_error_div_tendsto_zero hκ A D).eventually_le_const (half_pos hρ)
  filter_upwards [ht, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnz : (n : ℤ) ≠ 0 := by omega
  have hbound (i : ℤ) (hi : i ≠ 0) (habs : |(i : ℝ)| = (n : ℝ)) :
      ∀ q ∈ s, ‖resolvent (x q i) (z q)‖ ≤ 2 / (ρ * |(i : ℝ)|) := by
    intro q hq
    have herr := (hc q hq).particle_deviation (hx q hq) hi
    rw [habs] at herr
    have hu : ‖((x q i : ℂ) - z q) - ((ρ * (i : ℝ) : ℝ) : ℂ)‖ ≤
        A + D * (n : ℝ) ^ (1 - κ) := by
      calc
        _ = ‖((x q i - x q 0 - ρ * (i : ℝ) : ℝ) : ℂ) + ((x q 0 : ℂ) - z q)‖ := by
          push_cast; congr 1; ring
        _ ≤ ‖((x q i - x q 0 - ρ * (i : ℝ) : ℝ) : ℂ)‖ + ‖(x q 0 : ℂ) - z q‖ := norm_add_le _ _
        _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hA q hq]
    have ha : ρ * (i : ℝ) ≠ 0 := mul_ne_zero hρ.ne' (by exact_mod_cast hi)
    have he : A + D * (n : ℝ) ^ (1 - κ) ≤ |ρ * (i : ℝ)| / 2 := by
      rw [abs_mul, abs_of_pos hρ, habs]
      have := (div_le_iff₀ hn').mp hn
      linarith
    simpa only [resolvent, abs_mul, abs_of_pos hρ] using norm_inv_le_two_div_of_near_real_signed ha hu he
  exact ⟨hbound (n : ℤ) hnz (by simp [abs_of_pos hn']),
    hbound (-(n : ℤ)) (neg_ne_zero.mpr hnz) (by simp [abs_of_pos hn'])⟩

/-- Products with total resolvent degree at least two admit an absolutely summable uniform
integer-label majorant. This includes the divided-difference and both covariance series. -/
theorem resolvent_product_powers_summable_majorant {α : Type*} {s : Set α}
    {x : α → ℤ → ℝ} {z w : α → ℂ} {κ ρ p D M A B : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : ∀ q ∈ s, ∀ i, 0 < realGaps (x q) i)
    (hc : ∀ q ∈ s, GapControls κ ρ p (realGaps (x q)) D M)
    (hA : ∀ q ∈ s, ‖(x q 0 : ℂ) - z q‖ ≤ A)
    (hB : ∀ q ∈ s, ‖(x q 0 : ℂ) - w q‖ ≤ B)
    (r l : ℕ) (hrl : 2 ≤ r + l) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ᶠ i : ℤ in cofinite, ∀ q ∈ s,
      ‖resolvent (x q i) (z q) ^ r * resolvent (x q i) (w q) ^ l‖ ≤ u i := by
  let u : ℤ → ℝ := fun i => (2 / ρ) ^ (r + l) * |(i : ℝ)| ^ (-((r + l : ℕ) : ℝ))
  refine ⟨u, ?_, ?_⟩
  · exact (Real.summable_abs_int_rpow (by exact_mod_cast (show 1 < r + l by omega))).mul_left _
  · filter_upwards [eventually_uniform_resolvent_bound hκ hρ hx hc hA,
      eventually_uniform_resolvent_bound hκ hρ hx hc hB] with i hz hw q hq
    rw [norm_mul, norm_pow, norm_pow]
    calc
      _ ≤ (2 / (ρ * |(i : ℝ)|)) ^ r * (2 / (ρ * |(i : ℝ)|)) ^ l := by
        gcongr
        · exact hz q hq
        · exact hw q hq
      _ = u i := by
        dsimp only [u]
        rw [← pow_add, div_mul_eq_div_div, div_pow,
          Real.rpow_neg (abs_nonneg _), Real.rpow_natCast]
        rfl

/-- Uniform absolute convergence of the product-resolvent series on a family with shared
regularity and anchor bounds. -/
theorem resolvent_product_powers_tendstoUniformlyOn_tsum_of_gapControls
    {α : Type*} {s : Set α} {x : α → ℤ → ℝ} {z w : α → ℂ} {κ ρ p D M A B : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : ∀ q ∈ s, ∀ i, 0 < realGaps (x q) i)
    (hc : ∀ q ∈ s, GapControls κ ρ p (realGaps (x q)) D M)
    (hA : ∀ q ∈ s, ‖(x q 0 : ℂ) - z q‖ ≤ A)
    (hB : ∀ q ∈ s, ‖(x q 0 : ℂ) - w q‖ ≤ B)
    (r l : ℕ) (hrl : 2 ≤ r + l) :
    TendstoUniformlyOn
      (fun I : Finset ℤ => fun q => ∑ i ∈ I, resolvent (x q i) (z q) ^ r * resolvent (x q i) (w q) ^ l)
      (fun q => ∑' i : ℤ, resolvent (x q i) (z q) ^ r * resolvent (x q i) (w q) ^ l) atTop s := by
  obtain ⟨u, hu, hb⟩ := resolvent_product_powers_summable_majorant hκ hρ hx hc hA hB r l hrl
  exact tendstoUniformlyOn_tsum_of_cofinite_eventually hu hb

/-- Absolute summability of all the product-resolvent series needed in (8.76)–(8.77). -/
theorem RegularGaps.summable_norm_resolvent_product_powers {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ)
    (z w : ℂ) (r l : ℕ) (hrl : 2 ≤ r + l) :
    Summable (fun i : ℤ => ‖resolvent (x i) z ^ r * resolvent (x i) w ^ l‖) := by
  obtain ⟨hx, D, M, hc⟩ := h
  obtain ⟨u, hu, hb⟩ := resolvent_product_powers_summable_majorant (α := Unit) (s := Set.univ)
    (x := fun _ => x) (z := fun _ => z) (w := fun _ => w) hκ hρ
    (fun _ _ => hx) (fun _ _ => hc)
    (A := ‖(x 0 : ℂ) - z‖) (B := ‖(x 0 : ℂ) - w‖)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) r l hrl
  apply hu.of_norm_bounded_eventually
  filter_upwards [hb] with i hi
  simpa only [norm_norm] using hi () (Set.mem_univ ())

/-- The source's paired summands have the uniform `n^(-1-κ)` bound. -/
theorem eventually_uniform_stieltjes_pair_power_bound {α : Type*} {s : Set α}
    {x : α → ℤ → ℝ} {z : α → ℂ} {κ ρ p D M A : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ) (hA₀ : 0 ≤ A)
    (hx : ∀ q ∈ s, ∀ i, 0 < realGaps (x q) i)
    (hc : ∀ q ∈ s, GapControls κ ρ p (realGaps (x q)) D M)
    (hA : ∀ q ∈ s, ‖(x q 0 : ℂ) - z q‖ ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ q ∈ s,
      ‖resolvent (x q (n : ℤ)) (z q) + resolvent (x q (-(n : ℤ))) (z q)‖ ≤
        (8 * (A + D) / ρ ^ 2) * (n : ℝ) ^ (-1 - κ) := by
  filter_upwards [eventually_uniform_stieltjes_pair_bound hκ hρ hx hc hA,
    eventually_ge_atTop (1 : ℕ)] with n hn hn1 q hq
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : 1 ≤ (n : ℝ) ^ (1 - κ) :=
    Real.one_le_rpow (by exact_mod_cast hn1) (sub_nonneg.mpr hκ₁.le)
  calc
    _ ≤ 8 * (A + D * (n : ℝ) ^ (1 - κ)) / (ρ * (n : ℝ)) ^ 2 := hn q hq
    _ ≤ 8 * ((A + D) * (n : ℝ) ^ (1 - κ)) / (ρ * (n : ℝ)) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left hp hA₀]
    _ = _ := by
      have hr : (n : ℝ) ^ (1 - κ) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-1 - κ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_sub hn']
        congr 1
        norm_num
        ring
      rw [← hr]
      field_simp

/-- Locally uniform absolute convergence of the product and covariance series, including
continuous spectral substitutions such as complex conjugation in the second variable. -/
theorem RegularGapPath.resolvent_product_powers_tendstoLocallyUniformlyOn
    {κ ρ p : ℝ} {x : Time → ℤ → ℝ} (h : RegularGapPath κ ρ p x)
    (hanchor : Continuous (fun t => x t 0)) (hκ : 0 < κ) (hρ : 0 < ρ)
    (σ : ℂ → ℂ) (hσ : Continuous σ) (r l : ℕ) (hrl : 2 ≤ r + l) :
    TendstoLocallyUniformlyOn
      (fun I : Finset ℤ => fun q : Time × (ℂ × ℂ) =>
        ∑ i ∈ I, resolvent (x q.1 i) q.2.1 ^ r * resolvent (x q.1 i) (σ q.2.2) ^ l)
      (fun q => ∑' i : ℤ, resolvent (x q.1 i) q.2.1 ^ r * resolvent (x q.1 i) (σ q.2.2) ^ l)
      atTop (Set.univ ×ˢ (upperHalfPlane ×ˢ upperHalfPlane)) := by
  have hH : IsOpen upperHalfPlane := isOpen_lt continuous_const Complex.continuous_im
  have hopen : IsOpen (Set.univ ×ˢ (upperHalfPlane ×ˢ upperHalfPlane) : Set (Time × (ℂ × ℂ))) :=
    isOpen_univ.prod (hH.prod hH)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hopen]
  intro Q hQsub hQ
  obtain ⟨T, hT⟩ := (hQ.image continuous_fst).bddAbove
  obtain ⟨D, M, hc⟩ := h.2.2 T
  have hanchor' : Continuous (fun q : Time × (ℂ × ℂ) => (x q.1 0 : ℂ)) :=
    Complex.continuous_ofReal.comp (hanchor.comp continuous_fst)
  have hz : Continuous (fun q : Time × (ℂ × ℂ) => (x q.1 0 : ℂ) - q.2.1) :=
    hanchor'.sub (continuous_fst.comp continuous_snd)
  have hw : Continuous (fun q : Time × (ℂ × ℂ) => (x q.1 0 : ℂ) - σ q.2.2) :=
    hanchor'.sub (hσ.comp (continuous_snd.comp continuous_snd))
  obtain ⟨A, hA⟩ := hQ.exists_bound_of_continuousOn hz.continuousOn
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn hw.continuousOn
  apply resolvent_product_powers_tendstoUniformlyOn_tsum_of_gapControls hκ hρ
    (fun q hq i => h.1 q.1 i) (A := A) (B := B)
    (r := r) (l := l) (hrl := hrl)
  · intro q hq
    exact hc q.1 (hT (Set.mem_image_of_mem Prod.fst hq))
  · exact hA
  · exact hB

/-- Absolute summability of the divided-difference product series in Proposition 8.24. -/
theorem RegularGaps.summable_norm_resolvent_product {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) (z w : ℂ) :
    Summable (fun i : ℤ => ‖resolvent (x i) z * resolvent (x i) w‖) := by
  simpa only [pow_one] using h.summable_norm_resolvent_product_powers hκ hρ z w 1 1 (by norm_num)

/-- Absolute summability of the bilinear covariance-density series. -/
theorem RegularGaps.summable_norm_resolvent_sq_product {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) (z w : ℂ) :
    Summable (fun i : ℤ => ‖resolvent (x i) z ^ 2 * resolvent (x i) w ^ 2‖) :=
  h.summable_norm_resolvent_product_powers hκ hρ z w 2 2 (by norm_num)

/-- Absolute summability of the Hermitian covariance-density series. -/
theorem RegularGaps.summable_norm_resolvent_sq_reflected_product {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) (z w : ℂ) :
    Summable (fun i : ℤ => ‖resolvent (x i) z ^ 2 * resolvent (x i) (star w) ^ 2‖) :=
  h.summable_norm_resolvent_sq_product hκ hρ z (star w)

/-- Locally uniform convergence of the divided-difference product series. -/
theorem RegularGapPath.resolvent_product_tendstoLocallyUniformlyOn
    {κ ρ p : ℝ} {x : Time → ℤ → ℝ} (h : RegularGapPath κ ρ p x)
    (hanchor : Continuous (fun t => x t 0)) (hκ : 0 < κ) (hρ : 0 < ρ) :
    TendstoLocallyUniformlyOn
      (fun I : Finset ℤ => fun q : Time × (ℂ × ℂ) =>
        ∑ i ∈ I, resolvent (x q.1 i) q.2.1 * resolvent (x q.1 i) q.2.2)
      (fun q => ∑' i : ℤ, resolvent (x q.1 i) q.2.1 * resolvent (x q.1 i) q.2.2)
      atTop (Set.univ ×ˢ (upperHalfPlane ×ˢ upperHalfPlane)) := by
  simpa only [id_eq, pow_one] using
    h.resolvent_product_powers_tendstoLocallyUniformlyOn hanchor hκ hρ id continuous_id 1 1 (by norm_num)

/-- Locally uniform convergence of the bilinear covariance-density series. -/
theorem RegularGapPath.resolvent_sq_product_tendstoLocallyUniformlyOn
    {κ ρ p : ℝ} {x : Time → ℤ → ℝ} (h : RegularGapPath κ ρ p x)
    (hanchor : Continuous (fun t => x t 0)) (hκ : 0 < κ) (hρ : 0 < ρ) :
    TendstoLocallyUniformlyOn
      (fun I : Finset ℤ => fun q : Time × (ℂ × ℂ) =>
        ∑ i ∈ I, resolvent (x q.1 i) q.2.1 ^ 2 * resolvent (x q.1 i) q.2.2 ^ 2)
      (fun q => ∑' i : ℤ, resolvent (x q.1 i) q.2.1 ^ 2 * resolvent (x q.1 i) q.2.2 ^ 2)
      atTop (Set.univ ×ˢ (upperHalfPlane ×ˢ upperHalfPlane)) := by
  simpa only [id_eq] using
    h.resolvent_product_powers_tendstoLocallyUniformlyOn hanchor hκ hρ id continuous_id 2 2 (by norm_num)

/-- Locally uniform convergence of the Hermitian covariance-density series. -/
theorem RegularGapPath.resolvent_sq_reflected_product_tendstoLocallyUniformlyOn
    {κ ρ p : ℝ} {x : Time → ℤ → ℝ} (h : RegularGapPath κ ρ p x)
    (hanchor : Continuous (fun t => x t 0)) (hκ : 0 < κ) (hρ : 0 < ρ) :
    TendstoLocallyUniformlyOn
      (fun I : Finset ℤ => fun q : Time × (ℂ × ℂ) =>
        ∑ i ∈ I, resolvent (x q.1 i) q.2.1 ^ 2 * resolvent (x q.1 i) (star q.2.2) ^ 2)
      (fun q => ∑' i : ℤ, resolvent (x q.1 i) q.2.1 ^ 2 * resolvent (x q.1 i) (star q.2.2) ^ 2)
      atTop (Set.univ ×ˢ (upperHalfPlane ×ˢ upperHalfPlane)) :=
  h.resolvent_product_powers_tendstoLocallyUniformlyOn hanchor hκ hρ star continuous_star 2 2 (by norm_num)

end
end InfiniteDyson
