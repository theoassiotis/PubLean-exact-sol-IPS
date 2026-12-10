module

public import InfiniteDyson.InitialDriftAsymmetry
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deterministic tail stability and the anchor limiting equation in Assiotis–Li,
Lemma 8.19 and Proposition 8.20. Uniform cumulative displacement and fixed-gap
convergence remain explicit hypotheses; the reciprocal discrepancy is discharged
through the checked Proposition 8.18. -/
@[expose] public section
open Filter Finset MeasureTheory Set
open scoped BigOperators Topology
namespace InfiniteDyson
noncomputable section

/-- Stable reciprocal differences, valid for either sign of the original distance. -/
theorem abs_inv_sub_inv_le_of_abs_lower {d e c : ℝ} (hc : 0 < c)
    (hd : c ≤ |d|) (he : |e - d| ≤ c / 2) :
    |e⁻¹ - d⁻¹| ≤ 2 * |e - d| / c ^ 2 := by
  have htri : |d| ≤ |e| + |e - d| := by
    calc
      _ = |e - (e - d)| := by congr 1; ring
      _ ≤ |e| + |e - d| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le e (-(e - d))
  have helo : c / 2 ≤ |e| := by linarith
  have hd0 : d ≠ 0 := abs_pos.mp (hc.trans_le hd)
  have he0 : e ≠ 0 := abs_pos.mp (by linarith)
  have hid : e⁻¹ - d⁻¹ = (d - e) / (e * d) := by field_simp
  rw [hid, abs_div, abs_mul, abs_sub_comm]
  have hden : c ^ 2 / 2 ≤ |e| * |d| := by
    nlinarith [mul_le_mul helo hd hc.le (abs_nonneg e)]
  calc
    _ ≤ |e - d| / (c ^ 2 / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
    _ = 2 * |e - d| / c ^ 2 := by field_simp

/-- The signed reciprocal estimate used in Lemma 8.19: displacement of order
`k^(1-κ)` against a linear initial separation gives order `k^(-1-κ)`. -/
theorem abs_inv_sub_inv_le_of_linear_displacement {κ c A n d e : ℝ}
    (hc : 0 < c) (hn : 0 < n) (_hA : 0 ≤ A)
    (hd : c * n ≤ |d|) (he : |e - d| ≤ A * n ^ (1 - κ))
    (hsmall : A * n ^ (-κ) ≤ c / 2) :
    |e⁻¹ - d⁻¹| ≤ (2 * A / c ^ 2) * n ^ (-1 - κ) := by
  have hpow : n ^ (1 - κ) = n * n ^ (-κ) := by
    conv_rhs => arg 1; rw [← Real.rpow_one n]
    rw [← Real.rpow_add hn]
    congr 1
  have he' : |e - d| ≤ (c * n) / 2 := by
    rw [hpow] at he
    nlinarith [mul_le_mul_of_nonneg_left hsmall hn.le]
  calc
    _ ≤ 2 * |e - d| / (c * n) ^ 2 := abs_inv_sub_inv_le_of_abs_lower (mul_pos hc hn) hd he'
    _ ≤ 2 * (A * n ^ (1 - κ)) / (c * n) ^ 2 := by gcongr
    _ = _ := by
      have hr : n ^ (1 - κ) / n ^ 2 = n ^ (-1 - κ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_sub hn]
        congr 1
        norm_num
        ring
      rw [← hr]
      field_simp

/-- An absolute integer-label tail of the convergent `1+κ` power series. -/
def driftTailMajorant (κ : ℝ) (M : ℕ) : ℝ :=
  ∑' i : ℤ, if i ∉ labelBlock M then |(i : ℝ)| ^ (-1 - κ) else 0

theorem summable_driftTailMajorant_terms {κ : ℝ} (hκ : 0 < κ) (M : ℕ) :
    Summable (fun i : ℤ => if i ∉ labelBlock M then |(i : ℝ)| ^ (-1 - κ) else 0) := by
  have hs : Summable (fun i : ℤ => |(i : ℝ)| ^ (-1 - κ)) := by
    convert Real.summable_abs_int_rpow (by linarith : (1 : ℝ) < 1 + κ) using 1
    funext i
    congr 1
    ring
  apply hs.of_norm_bounded
  intro i
  by_cases hi : i ∉ labelBlock M
  · simp only [ite_eq_left hi, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), le_refl]
  · simp only [ite_eq_right hi, norm_zero]
    positivity

theorem driftTailMajorant_nonneg (κ : ℝ) (M : ℕ) : 0 ≤ driftTailMajorant κ M := by
  apply tsum_nonneg
  intro i
  split_ifs <;> positivity

/-- The uniform tail majorant vanishes as the label cutoff increases. -/
theorem driftTailMajorant_tendsto_zero {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (driftTailMajorant κ) atTop (𝓝 0) := by
  have hs : Summable (fun i : ℤ => |(i : ℝ)| ^ (-1 - κ)) := by
    convert Real.summable_abs_int_rpow (by linarith : (1 : ℝ) < 1 + κ) using 1
    funext i
    congr 1
    ring
  have hp : ∀ i : ℤ, Tendsto
      (fun M : ℕ => if i ∉ labelBlock M then |(i : ℝ)| ^ (-1 - κ) else 0) atTop (𝓝 (0 : ℝ)) := by
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i.natAbs] with M hM
    have hi : i ∈ labelBlock M := by
      simp only [labelBlock, Finset.mem_Icc, ← abs_le]
      rw [← Int.natCast_natAbs]
      exact_mod_cast hM
    simp [hi]
  have hb : ∀ᶠ M in atTop, ∀ i : ℤ,
      ‖if i ∉ labelBlock M then |(i : ℝ)| ^ (-1 - κ) else 0‖ ≤ |(i : ℝ)| ^ (-1 - κ) := by
    apply Eventually.of_forall
    intro M i
    by_cases hi : i ∉ labelBlock M
    · simp only [ite_eq_left hi, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), le_refl]
    · simp only [ite_eq_right hi, norm_zero]
      positivity
  unfold driftTailMajorant
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hs hp hb

/-- Every finite exterior-label power sum is bounded by the common infinite tail. -/
theorem sum_driftTailMajorant_le {κ : ℝ} (hκ : 0 < κ) (I : Finset ℤ) (M : ℕ) :
    (∑ i ∈ I \ labelBlock M, |(i : ℝ)| ^ (-1 - κ)) ≤ driftTailMajorant κ M := by
  have hs := summable_driftTailMajorant_terms hκ M
  calc
    _ = ∑ i ∈ I \ labelBlock M,
        (if i ∉ labelBlock M then |(i : ℝ)| ^ (-1 - κ) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ite_eq_left (Finset.mem_sdiff.mp hi).2]
    _ ≤ _ := hs.sum_le_tsum _ (fun i hi => by split_ifs <;> positivity)

/-- Integer absolute labels and the symmetric blocks have exactly matching tails. -/
theorem natAbs_gt_of_not_mem_labelBlock {i : ℤ} {M : ℕ} (hi : i ∉ labelBlock M) :
    M < i.natAbs := by
  by_contra h
  have hle : i.natAbs ≤ M := Nat.le_of_not_gt h
  apply hi
  simp only [labelBlock, Finset.mem_Icc, ← abs_le]
  rw [← Int.natCast_natAbs]
  exact_mod_cast hle

/-- One label threshold makes the relative displacement small for all subsequent tails. -/
theorem exists_reciprocal_displacement_threshold {κ c A : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (M₀ : ℕ) :
    ∃ L : ℕ, M₀ ≤ L ∧ ∀ M ≥ L, ∀ i : ℤ, i ∉ labelBlock M →
      M₀ ≤ i.natAbs ∧ 0 < |(i : ℝ)| ∧ A * |(i : ℝ)| ^ (-κ) ≤ c / 2 := by
  have ht := (((tendsto_rpow_neg_atTop hκ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul A)
  simp only [mul_zero] at ht
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (ht.eventually_le_const (half_pos hc))
  refine ⟨max M₀ L₀, le_max_left _ _, ?_⟩
  intro M hM i hi
  have hn := natAbs_gt_of_not_mem_labelBlock hi
  have habs := abs_label_gt_of_not_mem hi
  refine ⟨by omega, lt_of_le_of_lt (Nat.cast_nonneg M) habs, ?_⟩
  have hcast : (i.natAbs : ℝ) = |(i : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun k : ℤ => (k : ℝ)) (Int.natCast_natAbs i)
  rw [← hcast]
  exact hL₀ i.natAbs (by omega)

/-- Summing the signed reciprocal difference over any finite physical support gives a
uniform exterior-tail bound. The two finite systems may have arbitrary common translations. -/
theorem finite_driftTail_difference_le {κ c A : ℝ} {M₀ M : ℕ}
    (hκ : 0 < κ) (hc : 0 < c) (hA : 0 ≤ A)
    (hthreshold : ∀ i : ℤ, i ∉ labelBlock M →
      M₀ ≤ i.natAbs ∧ 0 < |(i : ℝ)| ∧ A * |(i : ℝ)| ^ (-κ) ≤ c / 2)
    (I : Finset ℤ) (x y : ℤ → ℝ)
    (hlower : ∀ i ∈ I, M₀ ≤ i.natAbs → c * |(i : ℝ)| ≤ |x i - x 0|)
    (hdisplace : ∀ i ∈ I, M₀ ≤ i.natAbs →
      |(y i - y 0) - (x i - x 0)| ≤ A * |(i : ℝ)| ^ (1 - κ)) :
    |finiteDrift (I \ labelBlock M) y 0 - finiteDrift (I \ labelBlock M) x 0| ≤
      (2 * A / c ^ 2) * driftTailMajorant κ M := by
  rw [finiteDrift_eq_sum, finiteDrift_eq_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ I \ labelBlock M, |(y 0 - y i)⁻¹ - (x 0 - x i)⁻¹| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I \ labelBlock M, (2 * A / c ^ 2) * |(i : ℝ)| ^ (-1 - κ) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hiI, hiM⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨hi₀, hipos, hismall⟩ := hthreshold i hiM
      apply abs_inv_sub_inv_le_of_linear_displacement hc hipos hA
      · simpa only [abs_sub_comm] using hlower i hiI hi₀
      · have heq : (y 0 - y i) - (x 0 - x i) = -((y i - y 0) - (x i - x 0)) := by ring
        rw [heq, abs_neg]
        exact hdisplace i hiI hi₀
      · exact hismall
    _ = (2 * A / c ^ 2) * ∑ i ∈ I \ labelBlock M, |(i : ℝ)| ^ (-1 - κ) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_driftTailMajorant_le hκ I M) (by positivity)

/-- Lemma 8.19's uniform-tail conclusion, with a checked vanishing power-series tail
majorant. The displacement hypothesis is precisely the still-separate cumulative-gap input. -/
theorem finite_driftTail_difference_uniform {κ c A : ℝ} {a : ℕ → FiniteRow}
    {Y : ℕ → Time → ℤ → ℝ} {M₀ : ℕ} (T : Time)
    (hκ : 0 < κ) (hc : 0 < c) (hA : 0 ≤ A)
    (hlower : ∀ᶠ N in atTop, ∀ i ∈ (a N).labels, M₀ ≤ i.natAbs →
      c * |(i : ℝ)| ≤ |(a N).positions i - (a N).positions 0|)
    (hdisplace : ∀ᶠ N in atTop, ∀ t ≤ T, ∀ i ∈ (a N).labels, M₀ ≤ i.natAbs →
      |(Y N t i - Y N t 0) - ((a N).positions i - (a N).positions 0)| ≤
        A * |(i : ℝ)| ^ (1 - κ)) :
    ∃ L : ℕ, ∀ M ≥ L, ∀ᶠ N in atTop, ∀ t ≤ T,
      |finiteDrift ((a N).labels \ labelBlock M) (Y N t) 0 - (a N).initialDriftTail M| ≤
        (2 * A / c ^ 2) * driftTailMajorant κ M := by
  obtain ⟨L, hL, hthreshold⟩ := exists_reciprocal_displacement_threshold (A := A) hκ hc M₀
  refine ⟨L, ?_⟩
  intro M hM
  filter_upwards [hlower, hdisplace] with N hNlower hNdisplace t ht
  exact finite_driftTail_difference_le hκ hc hA (hthreshold M hM) (a N).labels
    (a N).positions (Y N t) hNlower (hNdisplace t ht)

/-- Uniform inversion follows from uniform convergence and a common nonzero lower bound
for the limiting denominators. -/
theorem tendstoUniformlyOn_inv_of_abs_lower {α : Type*} {s : Set α}
    {F : ℕ → α → ℝ} {f : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hlower : ∀ t ∈ s, c ≤ |f t|)
    (hF : TendstoUniformlyOn F f atTop s) :
    TendstoUniformlyOn (fun N t => (F N t)⁻¹) (fun t => (f t)⁻¹) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  let δ := min (c / 2) (ε * c ^ 2 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ₁ : δ ≤ c / 2 := min_le_left _ _
  have hδ₂ : δ ≤ ε * c ^ 2 / 4 := min_le_right _ _
  filter_upwards [hF δ hδ] with N hN t ht
  have herr : |F N t - f t| < δ := by
    simpa only [Real.dist_eq, abs_sub_comm] using hN t ht
  have hrec := abs_inv_sub_inv_le_of_abs_lower hc (hlower t ht) (le_trans herr.le hδ₁)
  calc
    _ = |(F N t)⁻¹ - (f t)⁻¹| := by rw [Real.dist_eq, abs_sub_comm]
    _ ≤ 2 * |F N t - f t| / c ^ 2 := hrec
    _ < ε := by
      apply (div_lt_iff₀ (sq_pos_of_pos hc)).mpr
      nlinarith [sq_pos_of_pos hc]

/-- Continuity of every signed cumulative gap follows from continuity of the adjacent gaps;
no continuity of a common translation is needed. -/
theorem continuous_particle_difference_of_gaps {x : Time → ℤ → ℝ}
    (hgap : ∀ j, Continuous (fun t => realGaps (x t) j)) (i : ℤ) :
    Continuous (fun t => x t i - x t 0) := by
  by_cases hi : 0 ≤ i
  · have hs : Continuous (fun t => ∑ j ∈ Finset.Ico 0 i, realGaps (x t) j) :=
      continuous_finsetSum _ (fun j hj => hgap j)
    exact hs.congr (fun t => sum_realGaps_Ico (x t) hi)
  · have hi' : i ≤ 0 := le_of_not_ge hi
    have hs : Continuous (fun t => -(∑ j ∈ Finset.Ico i 0, realGaps (x t) j)) :=
      (continuous_finsetSum _ (fun j hj => hgap j)).neg
    apply hs.congr
    intro t
    rw [sum_realGaps_Ico (x t) hi']
    ring

/-- Finite sums preserve uniform convergence for real-valued functions. -/
theorem tendstoUniformlyOn_finset_sum_real {ι α : Type*} {s : Set α}
    (I : Finset ι) {F : ι → ℕ → α → ℝ} {f : ι → α → ℝ}
    (h : ∀ i ∈ I, TendstoUniformlyOn (F i) (f i) atTop s) :
    TendstoUniformlyOn (fun N t => ∑ i ∈ I, F i N t) (fun t => ∑ i ∈ I, f i t) atTop s := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall fun N t ht => by simpa only [Finset.sum_empty, dist_self] using hε
  | @insert i I hi ih =>
    have h₁ := h i (Finset.mem_insert_self _ _)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using h₁.fun_add h₂

/-- Fixed signed cumulative gaps converging uniformly give uniform convergence of a finite
interaction core on a compact time interval. This discharges the inversion step in (8.21). -/
theorem finite_driftCore_tendstoUniformlyOn {κ ρ p : ℝ} {x : Time → ℤ → ℝ}
    {Y : ℕ → Time → ℤ → ℝ} (hreg : RegularGapPath κ ρ p x) (T : Time)
    (hgap : ∀ i : ℤ, TendstoUniformlyOn (fun N t => Y N t i - Y N t 0)
      (fun t => x t i - x t 0) atTop (Set.Iic T)) (M : ℕ) :
    TendstoUniformlyOn (fun N t => finiteDrift (labelBlock M) (Y N t) 0)
      (fun t => principalDriftPartial (x t) 0 M) atTop (Set.Iic T) := by
  have hterm (i : ℤ) (hi : i ∈ (labelBlock M).erase 0) :
      TendstoUniformlyOn (fun N t => (Y N t 0 - Y N t i)⁻¹)
        (fun t => (x t 0 - x t i)⁻¹) atTop (Set.Iic T) := by
    have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
    have hcont := continuous_particle_difference_of_gaps hreg.2.1 i
    have hnonzero (t : Time) : x t i - x t 0 ≠ 0 := by
      have hmono : StrictMono (x t) := strictMono_int_of_lt_succ (fun j => sub_pos.mp (hreg.1 t j))
      exact sub_ne_zero.mpr (hmono.injective.ne hi0)
    have hcompact : IsCompact (Set.Iic T) := by
      have heq : Set.Icc (0 : Time) T = Set.Iic T := by
        ext t
        exact ⟨fun h => h.2, fun h => ⟨bot_le, h⟩⟩
      rw [← heq]
      exact isCompact_Icc
    obtain ⟨c, hc, hlower⟩ := hcompact.exists_forall_le'
      hcont.abs.continuousOn (fun t ht => abs_pos.mpr (hnonzero t))
    have hinv := tendstoUniformlyOn_inv_of_abs_lower hc hlower (hgap i)
    convert hinv.fun_neg using 1
    · funext N t
      rw [show Y N t 0 - Y N t i = -(Y N t i - Y N t 0) by ring, inv_neg]
    · funext t
      rw [show x t 0 - x t i = -(x t i - x t 0) by ring, inv_neg]
  have hs := tendstoUniformlyOn_finset_sum_real ((labelBlock M).erase 0) hterm
  simpa only [finiteDrift, principalDriftPartial, zero_sub, zero_add, labelBlock] using hs

/-- A two-index form of the checked initial-tail asymmetry, useful for the compact-time
core–tail argument: choose the label cutoff first and the system size second. -/
theorem RegularApproximation.initialDriftTail_eventually_small
    {κ ρ p : ℝ} {a : ℕ → FiniteRow} {x : ℤ → ℝ} {b γ : ℝ}
    (ha : RegularApproximation κ ρ p a x) (hκ : 0 < κ)
    (hb : AdmissibleLabelCutoff b a x) (hdisc : HasReciprocalDiscrepancy b a x γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ M ≥ L, ∀ᶠ N in atTop, |(a N).initialDriftTail M + γ| < ε := by
  obtain ⟨c, hc, M₀, hlinear⟩ := ha.eventually_uniform_initial_linear_bound hκ
  have hanchor : ∀ᶠ N in atTop, |(a N).positions 0| ≤ |x 0| + 1 :=
    (positions_tendsto_of_padded_tendsto (ha.1 0)).abs.eventually_le_const (lt_add_one _)
  have hn : Tendsto (fun L : ℕ => c * (L : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc
  obtain ⟨L₀, hL₀, hM₀⟩ :=
    ((hn.eventually_gt_atTop (2 * (b + (|x 0| + 1)))).and (eventually_ge_atTop M₀)).exists
  have hout := ha.initialDriftTail_limsup_tendsto_zero hκ hb hdisc
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp (hout.eventually (Iio_mem_nhds hε))
  obtain ⟨r, hr, hfinite⟩ := hdisc
  refine ⟨max L₀ L₁, ?_⟩
  intro M hM
  have hinner := initialDriftTail_tendsto_of_linear_bounds hb.1 hb.2.1 hc
    (by positivity : 0 ≤ |x 0| + 1) ha.1 hanchor (hlinear.mono fun N hN => hN.2)
    hfinite hM₀ hL₀ (show L₀ ≤ M by omega)
  exact eventually_lt_of_limsup_lt (hL₁ M (by omega)) hinner.abs.isBoundedUnder_le

/-- Exact decomposition of a finite anchor drift into a fixed label core and its exterior. -/
theorem finiteDrift_eq_core_add_tail (I : Finset ℤ) (y : ℤ → ℝ) (M : ℕ)
    (hsub : labelBlock M ⊆ I) :
    finiteDrift I y 0 = finiteDrift (labelBlock M) y 0 + finiteDrift (I \ labelBlock M) y 0 := by
  simp only [finiteDrift_eq_sum]
  have hs := Finset.sum_inter_add_sum_sdiff I (labelBlock M) (fun i => (y 0 - y i)⁻¹)
  rw [Finset.inter_eq_right.mpr hsub] at hs
  exact hs.symm

/-- The original compact-time drift limit in Proposition 8.20. The still-separate inputs are
fixed cumulative-gap convergence (8.21) and the uniform cumulative displacement bound (8.22).
The initial reciprocal asymmetry and the initial lower separation are proved prerequisites. -/
theorem finite_anchorDrift_tendstoUniformlyOn
    {κ ρ p : ℝ} {a : ℕ → FiniteRow} {x₀ : ℤ → ℝ} {b γ : ℝ}
    {x : Time → ℤ → ℝ} {Y : ℕ → Time → ℤ → ℝ}
    (ha : RegularApproximation κ ρ p a x₀) (hb : AdmissibleLabelCutoff b a x₀)
    (hdisc : HasReciprocalDiscrepancy b a x₀ γ)
    (hreg : RegularGapPath κ ρ p x) (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ)
    (T : Time)
    (hgap : ∀ i : ℤ, TendstoUniformlyOn (fun N t => Y N t i - Y N t 0)
      (fun t => x t i - x t 0) atTop (Set.Iic T))
    (hdisplace : ∃ A : ℝ, 0 ≤ A ∧ ∃ M₁ : ℕ, ∀ᶠ N in atTop,
      ∀ t ≤ T, ∀ i ∈ (a N).labels, M₁ ≤ i.natAbs →
        |(Y N t i - Y N t 0) - ((a N).positions i - (a N).positions 0)| ≤
          A * |(i : ℝ)| ^ (1 - κ)) :
    TendstoUniformlyOn (fun N t => finiteDrift (a N).labels (Y N t) 0)
      (fun t => principalDrift (x t) 0 - γ) atTop (Set.Iic T) := by
  obtain ⟨c, hc, M₀, hlower⟩ := ha.eventually_uniform_initial_linear_bound hκ
  obtain ⟨A, hA, M₁, hdisplace⟩ := hdisplace
  have hlower' : ∀ᶠ N in atTop, ∀ i ∈ (a N).labels, max M₀ M₁ ≤ i.natAbs →
      c * |(i : ℝ)| ≤ |(a N).positions i - (a N).positions 0| := by
    filter_upwards [hlower] with N hN i hi hMi
    exact hN.2 i hi (by omega)
  have hdisplace' : ∀ᶠ N in atTop, ∀ t ≤ T, ∀ i ∈ (a N).labels, max M₀ M₁ ≤ i.natAbs →
      |(Y N t i - Y N t 0) - ((a N).positions i - (a N).positions 0)| ≤
        A * |(i : ℝ)| ^ (1 - κ) := by
    filter_upwards [hdisplace] with N hN t ht i hi hMi
    exact hN t ht i hi (by omega)
  obtain ⟨Ltail, htail⟩ := finite_driftTail_difference_uniform T hκ hc hA hlower' hdisplace'
  have hprincipal := hreg.principalDriftPartial_tendstoUniformlyOn_Iic hκ hκ₁ hρ T 0
  rw [Metric.tendstoUniformlyOn_iff] at hprincipal ⊢
  intro ε hε
  obtain ⟨Linitial, hinitial⟩ := ha.initialDriftTail_eventually_small hκ hb hdisc (by positivity : 0 < ε / 4)
  have hmajor := (driftTailMajorant_tendsto_zero hκ).const_mul (2 * A / c ^ 2)
  simp only [mul_zero] at hmajor
  have hmaj := hmajor.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4))
  obtain ⟨M, hMprincipal, hMmajor, hMtail, hMinitial⟩ :=
    ((hprincipal (ε / 4) (by positivity)).and
      (hmaj.and ((eventually_ge_atTop Ltail).and (eventually_ge_atTop Linitial)))).exists
  have hcore := finite_driftCore_tendstoUniformlyOn hreg T hgap M
  rw [Metric.tendstoUniformlyOn_iff] at hcore
  filter_upwards [hcore (ε / 4) (by positivity), htail M hMtail, hinitial M hMinitial,
    eventually_labelBlock_subset_of_padded_tendsto ha.1 M] with N hNcore hNtail hNinitial hNsub t ht
  have hhead : |finiteDrift (labelBlock M) (Y N t) 0 - principalDriftPartial (x t) 0 M| < ε / 4 := by
    simpa only [Real.dist_eq, abs_sub_comm] using hNcore t ht
  have hlim : |principalDriftPartial (x t) 0 M - principalDrift (x t) 0| < ε / 4 := by
    simpa only [Real.dist_eq, abs_sub_comm] using hMprincipal t ht
  have htail' := lt_of_le_of_lt (hNtail t ht) hMmajor
  have hid : finiteDrift (a N).labels (Y N t) 0 - (principalDrift (x t) 0 - γ) =
      (finiteDrift (labelBlock M) (Y N t) 0 - principalDriftPartial (x t) 0 M) +
      (finiteDrift ((a N).labels \ labelBlock M) (Y N t) 0 - (a N).initialDriftTail M) +
      ((a N).initialDriftTail M + γ) +
      (principalDriftPartial (x t) 0 M - principalDrift (x t) 0) := by
    rw [finiteDrift_eq_core_add_tail _ _ _ hNsub]
    ring
  rw [Real.dist_eq, abs_sub_comm, hid]
  have htri (u v w q : ℝ) : |u + v + w + q| ≤ |u| + |v| + |w| + |q| := by
    calc
      _ ≤ |u + v + w| + |q| := abs_add_le _ _
      _ ≤ |u + v| + |w| + |q| := by linarith [abs_add_le (u + v) w]
      _ ≤ _ := by linarith [abs_add_le u v]
  exact (htri _ _ _ _).trans_lt (by linarith)

/-- The principal anchor drift is continuous along the regular-gap paths. -/
theorem RegularGapPath.continuous_principalDrift_zero {κ ρ p : ℝ} {x : Time → ℤ → ℝ}
    (h : RegularGapPath κ ρ p x) (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ) :
    Continuous (fun t => principalDrift (x t) 0) := by
  have hpartial (M : ℕ) : Continuous (fun t => principalDriftPartial (x t) 0 M) := by
    have heq : (fun t => principalDriftPartial (x t) 0 M) =
        (fun t => ∑ j ∈ (labelBlock M).erase 0, (x t 0 - x t j)⁻¹) := by
      funext t
      simp only [principalDriftPartial, zero_sub, zero_add, labelBlock]
    rw [heq]
    apply continuous_finsetSum
    intro j hj
    have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
    have hd : Continuous (fun t => x t 0 - x t j) := by
      convert (continuous_particle_difference_of_gaps h.2.1 j).neg using 1
      funext t
      change x t 0 - x t j = -(x t j - x t 0)
      ring
    apply hd.inv₀
    intro t
    have hmono : StrictMono (x t) := strictMono_int_of_lt_succ (fun j => sub_pos.mp (h.1 t j))
    exact sub_ne_zero.mpr (Ne.symm (hmono.injective.ne hj0))
  exact (h.principalDriftPartial_tendstoLocallyUniformly hκ hκ₁ hρ 0).continuous
    (Frequently.of_forall hpartial)

/-- Uniform convergence of integrands on `[0,T]` gives uniform convergence of their
primitives, while keeping the required finite and limiting integrability explicit. -/
theorem tendstoUniformlyOn_intervalPrimitives {F : ℕ → Time → ℝ} {f : Time → ℝ} (T : Time)
    (hF : TendstoUniformlyOn F f atTop (Set.Iic T))
    (hFint : ∀ᶠ N in atTop, ∀ t ≤ T,
      IntervalIntegrable (fun s : ℝ => F N (Real.toNNReal s)) volume 0 (t : ℝ))
    (hfint : ∀ t ≤ T, IntervalIntegrable (fun s : ℝ => f (Real.toNNReal s)) volume 0 (t : ℝ)) :
    TendstoUniformlyOn (fun N (t : Time) => ∫ s in (0 : ℝ)..(t : ℝ), F N (Real.toNNReal s))
      (fun (t : Time) => ∫ s in (0 : ℝ)..(t : ℝ), f (Real.toNNReal s)) atTop (Set.Iic T) := by
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  let δ := ε / ((T : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hF δ hδ, hFint] with N hN hNi t ht
  have herr : ∀ s ∈ Set.uIoc (0 : ℝ) (t : ℝ),
      ‖F N (Real.toNNReal s) - f (Real.toNNReal s)‖ ≤ δ := by
    intro s hs
    rw [Set.uIoc_of_le t.coe_nonneg] at hs
    have hsT : Real.toNNReal s ≤ T :=
      Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (by exact_mod_cast ht))
    have he := hN (Real.toNNReal s) hsT
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact le_of_lt he
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const herr
  have hid := intervalIntegral.integral_sub (hNi t ht) (hfint t ht)
  have hδT : δ * (t : ℝ) < ε := by
    have hprod : δ * ((T : ℝ) + 1) = ε := div_mul_cancel₀ _ (by positivity)
    have ht' : (t : ℝ) ≤ T := by exact_mod_cast ht
    nlinarith
  rw [Real.dist_eq, abs_sub_comm, ← hid]
  have hbnd : |∫ s in (0 : ℝ)..(t : ℝ), F N (Real.toNNReal s) - f (Real.toNNReal s)| ≤ δ * (t : ℝ) := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] using hbound
  exact hbnd.trans_lt hδT

/-- Passing the finite original anchor equations through a uniformly convergent drift.
The common driving path is retained exactly and no differentiability of it is required. -/
theorem anchor_tendstoUniformlyOn_of_drift_limit
    {a : ℕ → FiniteRow} {Y : ℕ → Time → ℤ → ℝ} {f B : Time → ℝ} {β x₀ : ℝ}
    (T : Time) (hinit : Tendsto (fun N => (a N).positions 0) atTop (𝓝 x₀))
    (hdrift : TendstoUniformlyOn (fun N t => finiteDrift (a N).labels (Y N t) 0) f atTop (Set.Iic T))
    (hfint : ∀ t ≤ T, IntervalIntegrable (fun s : ℝ => f (Real.toNNReal s)) volume 0 (t : ℝ))
    (heq : ∀ᶠ N in atTop, ∀ t ≤ T,
      IntervalIntegrable (fun s : ℝ => finiteDrift (a N).labels (Y N (Real.toNNReal s)) 0) volume 0 (t : ℝ) ∧
      Y N t 0 = (a N).positions 0 + B t + β / 2 *
        (∫ s in (0 : ℝ)..(t : ℝ), finiteDrift (a N).labels (Y N (Real.toNNReal s)) 0)) :
    TendstoUniformlyOn (fun N t => Y N t 0)
      (fun t => x₀ + B t + β / 2 * (∫ s in (0 : ℝ)..(t : ℝ), f (Real.toNNReal s)))
      atTop (Set.Iic T) := by
  have hp := tendstoUniformlyOn_intervalPrimitives T hdrift
    (heq.mono fun N hN t ht => (hN t ht).1) hfint
  rw [Metric.tendstoUniformlyOn_iff] at hp ⊢
  intro ε hε
  let δ := ε / (2 * (|β / 2| + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hi := hinit.eventually (Metric.ball_mem_nhds x₀ (by positivity : (0 : ℝ) < ε / 2))
  filter_upwards [hi, hp δ hδ, heq] with N hNi hNp hN t ht
  have hinit' : |(a N).positions 0 - x₀| < ε / 2 := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hNi
  let d := (∫ s in (0 : ℝ)..(t : ℝ), finiteDrift (a N).labels (Y N (Real.toNNReal s)) 0) -
    (∫ s in (0 : ℝ)..(t : ℝ), f (Real.toNNReal s))
  have hd : |d| < δ := by
    simpa only [d, Real.dist_eq, abs_sub_comm] using hNp t ht
  have hscaled : |β / 2| * |d| < ε / 2 := by
    have hmul := mul_lt_mul_of_pos_left hd (show 0 < |β / 2| + 1 by positivity)
    have hprod : (|β / 2| + 1) * δ = ε / 2 := by dsimp only [δ]; field_simp
    rw [hprod] at hmul
    nlinarith [abs_nonneg d]
  have hid : Y N t 0 - (x₀ + B t + β / 2 * (∫ s in (0 : ℝ)..(t : ℝ), f (Real.toNNReal s))) =
      ((a N).positions 0 - x₀) + β / 2 * d := by
    rw [(hN t ht).2]
    dsimp only [d]
    ring
  rw [Real.dist_eq, abs_sub_comm, hid]
  calc
    _ ≤ |(a N).positions 0 - x₀| + |β / 2 * d| := abs_add_le _ _
    _ < ε := by rw [abs_mul]; linarith

/-- Proposition 8.20, (8.57)–(8.58), as a pathwise deterministic implication from the
explicit open geometric inputs. The limit has the original common driving path and the
source correction `-γ t` inside the drift integral. -/
theorem anchor_limit_of_cumulative_gap_inputs
    {κ ρ p : ℝ} {a : ℕ → FiniteRow} {x₀ : ℤ → ℝ} {b γ β : ℝ}
    {x : Time → ℤ → ℝ} {Y : ℕ → Time → ℤ → ℝ} {B : Time → ℝ}
    (ha : RegularApproximation κ ρ p a x₀) (hb : AdmissibleLabelCutoff b a x₀)
    (hdisc : HasReciprocalDiscrepancy b a x₀ γ)
    (hreg : RegularGapPath κ ρ p x) (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ)
    (T : Time)
    (hgap : ∀ i : ℤ, TendstoUniformlyOn (fun N t => Y N t i - Y N t 0)
      (fun t => x t i - x t 0) atTop (Set.Iic T))
    (hdisplace : ∃ A : ℝ, 0 ≤ A ∧ ∃ M₁ : ℕ, ∀ᶠ N in atTop,
      ∀ t ≤ T, ∀ i ∈ (a N).labels, M₁ ≤ i.natAbs →
        |(Y N t i - Y N t 0) - ((a N).positions i - (a N).positions 0)| ≤
          A * |(i : ℝ)| ^ (1 - κ))
    (heq : ∀ᶠ N in atTop, ∀ t ≤ T,
      IntervalIntegrable (fun s : ℝ => finiteDrift (a N).labels (Y N (Real.toNNReal s)) 0) volume 0 (t : ℝ) ∧
      Y N t 0 = (a N).positions 0 + B t + β / 2 *
        (∫ s in (0 : ℝ)..(t : ℝ), finiteDrift (a N).labels (Y N (Real.toNNReal s)) 0)) :
    TendstoUniformlyOn (fun N t => Y N t 0)
      (fun t => x₀ 0 + B t + β / 2 *
        ((∫ s in (0 : ℝ)..(t : ℝ), principalDrift (x (Real.toNNReal s)) 0) - γ * (t : ℝ)))
      atTop (Set.Iic T) := by
  have hdrift := finite_anchorDrift_tendstoUniformlyOn ha hb hdisc hreg hκ hκ₁ hρ T hgap hdisplace
  have hcont := hreg.continuous_principalDrift_zero hκ hκ₁ hρ
  have hfint (t : Time) : IntervalIntegrable
      (fun s : ℝ => principalDrift (x (Real.toNNReal s)) 0) volume 0 (t : ℝ) :=
    (hcont.comp continuous_real_toNNReal).intervalIntegrable _ _
  have htarget := anchor_tendstoUniformlyOn_of_drift_limit T
    (positions_tendsto_of_padded_tendsto (ha.1 0)) hdrift
    (fun t ht => (hfint t).sub intervalIntegrable_const) heq
  apply htarget.congr_right
  intro t ht
  dsimp only
  rw [intervalIntegral.integral_sub (hfint t) intervalIntegrable_const,
    intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- The finite equations used by the anchor passage are the literal equations of the
finite Dyson solutions, on one common full-measure event for the whole array. -/
theorem ae_finite_anchor_equations {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration Time m} {B : Particles Ω} {β : ℝ}
    {a : ℕ → FiniteRow} {x₀ : ℤ → ℝ} {XN : ℕ → Particles Ω}
    (hfinite : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x₀ i : EReal))) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ∀ t : Time,
      IntervalIntegrable (fun s : ℝ => finiteDrift (a N).labels
        (fun i => XN N i (Real.toNNReal s) ω) 0) volume 0 (t : ℝ) ∧
      XN N 0 t ω = (a N).positions 0 + B 0 t ω + β / 2 *
        (∫ s in (0 : ℝ)..(t : ℝ), finiteDrift (a N).labels
          (fun i => XN N i (Real.toNNReal s) ω) 0) := by
  have hAE := ae_all_iff.mpr (fun N : ℕ => (hfinite N).2)
  filter_upwards [hAE] with ω hω
  filter_upwards [eventually_mem_labels_of_padded_tendsto (hlim 0)] with N hN
  exact (hω N).2.2 0 hN

/-- The original reciprocal-limit hypotheses supply exactly the discrepancy constant used
in the conditional anchor equation (8.57). -/
theorem anchor_limit_of_original_reciprocal_inputs
    {κ ρ p : ℝ} {a : ℕ → FiniteRow} {x₀ : ℤ → ℝ} {b reciprocalLimit β : ℝ}
    {x : Time → ℤ → ℝ} {Y : ℕ → Time → ℤ → ℝ} {B : Time → ℝ}
    (hx₀ : RegularGaps κ ρ p (realGaps x₀)) (ha : RegularApproximation κ ρ p a x₀)
    (hb : AdmissibleLabelCutoff b a x₀)
    (hfinite : Tendsto (fun N => (a N).reciprocal b) atTop (𝓝 reciprocalLimit))
    (hreg : RegularGapPath κ ρ p x) (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ)
    (T : Time)
    (hgap : ∀ i : ℤ, TendstoUniformlyOn (fun N t => Y N t i - Y N t 0)
      (fun t => x t i - x t 0) atTop (Set.Iic T))
    (hdisplace : ∃ A : ℝ, 0 ≤ A ∧ ∃ M₁ : ℕ, ∀ᶠ N in atTop,
      ∀ t ≤ T, ∀ i ∈ (a N).labels, M₁ ≤ i.natAbs →
        |(Y N t i - Y N t 0) - ((a N).positions i - (a N).positions 0)| ≤
          A * |(i : ℝ)| ^ (1 - κ))
    (heq : ∀ᶠ N in atTop, ∀ t ≤ T,
      IntervalIntegrable (fun s : ℝ => finiteDrift (a N).labels (Y N (Real.toNNReal s)) 0) volume 0 (t : ℝ) ∧
      Y N t 0 = (a N).positions 0 + B t + β / 2 *
        (∫ s in (0 : ℝ)..(t : ℝ), finiteDrift (a N).labels (Y N (Real.toNNReal s)) 0)) :
    let γ := reciprocalLimit - limUnder atTop (labelReciprocal b x₀)
    TendstoUniformlyOn (fun N t => Y N t 0)
      (fun t => x₀ 0 + B t + β / 2 *
        ((∫ s in (0 : ℝ)..(t : ℝ), principalDrift (x (Real.toNNReal s)) 0) - γ * (t : ℝ)))
      atTop (Set.Iic T) :=
  anchor_limit_of_cumulative_gap_inputs ha hb
    (hx₀.reciprocal_discrepancy_all_cutoffs hκ hρ ha hb hfinite b hb)
    hreg hκ hκ₁ hρ T hgap hdisplace heq

/-- Uniform convergence of each adjacent gap implies uniform convergence of every fixed
signed cumulative gap, by a finite telescoping sum. -/
theorem cumulative_gaps_tendstoUniformlyOn_of_gap_convergence
    {Y : ℕ → Time → ℤ → ℝ} {x : Time → ℤ → ℝ} (T : Time)
    (hgap : ∀ j : ℤ, TendstoUniformlyOn (fun N t => realGaps (Y N t) j)
      (fun t => realGaps (x t) j) atTop (Set.Iic T)) (i : ℤ) :
    TendstoUniformlyOn (fun N t => Y N t i - Y N t 0)
      (fun t => x t i - x t 0) atTop (Set.Iic T) := by
  by_cases hi : 0 ≤ i
  · have hs := tendstoUniformlyOn_finset_sum_real (Finset.Ico 0 i) (fun j hj => hgap j)
    have h₁ : (fun N t => ∑ j ∈ Finset.Ico 0 i, realGaps (Y N t) j) =
        (fun N t => Y N t i - Y N t 0) := by
      funext N t
      exact sum_realGaps_Ico (Y N t) hi
    have h₂ : (fun t => ∑ j ∈ Finset.Ico 0 i, realGaps (x t) j) =
        (fun t => x t i - x t 0) := by
      funext t
      exact sum_realGaps_Ico (x t) hi
    rwa [h₁, h₂] at hs
  · have hi' : i ≤ 0 := le_of_not_ge hi
    have hs := (tendstoUniformlyOn_finset_sum_real (Finset.Ico i 0) (fun j hj => hgap j)).fun_neg
    have h₁ : (fun N t => -(∑ j ∈ Finset.Ico i 0, realGaps (Y N t) j)) =
        (fun N t => Y N t i - Y N t 0) := by
      funext N t
      rw [sum_realGaps_Ico (Y N t) hi']
      ring
    have h₂ : (fun t => -(∑ j ∈ Finset.Ico i 0, realGaps (x t) j)) =
        (fun t => x t i - x t 0) := by
      funext t
      rw [sum_realGaps_Ico (x t) hi']
      ring
    rwa [h₁, h₂] at hs

/-- Exact bridge from the partial gap-sum displacement in (8.22) to the signed-distance
displacement hypothesis used above. The absolute value removes the orientation of the label. -/
theorem abs_cumulative_gap_displacement_eq (x y : ℤ → ℝ) (i : ℤ) :
    |∑ j ∈ gapBlock i, (realGaps y j - realGaps x j)| =
      |(y i - y 0) - (x i - x 0)| := by
  rw [Finset.sum_sub_distrib]
  unfold gapBlock
  rw [sum_realGaps_Ico y (min_le_max), sum_realGaps_Ico x (min_le_max)]
  by_cases hi : 0 ≤ i
  · rw [min_eq_left hi, max_eq_right hi]
  · have hi' : i ≤ 0 := le_of_not_ge hi
    rw [min_eq_right hi', max_eq_left hi']
    have hid : (y 0 - y i) - (x 0 - x i) = -((y i - y 0) - (x i - x 0)) := by ring
    rw [hid, abs_neg]

end
end InfiniteDyson
