module

public import InfiniteDyson.RegularStieltjesSeries
public import InfiniteDyson.FiniteGapDrift
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Initial drift asymmetry in Assiotis–Li, Proposition 8.18, (8.51)–(8.55).
The integer gap label `j` represents `j + 1/2`. For an ordered row containing
zero, telescoping gives `l_(0,i)=|x_i-x_0|`; its signed reciprocal is
`(x_0-x_i)⁻¹`, positive on the left and negative on the right. -/
@[expose] public section
open Filter Finset Set
open scoped BigOperators Topology
namespace InfiniteDyson
noncomputable section

/-- The exact finite erased-sum version of the source's initial `ψ_(0,>M)`. -/
def FiniteRow.initialDriftTail (a : FiniteRow) (M : ℕ) : ℝ :=
  finiteDrift (a.labels \ labelBlock M) a.positions 0

/-- The finite reciprocal head `F_(N,M)` used in (8.54). -/
def FiniteRow.reciprocalHead (a : FiniteRow) (b : ℝ) (M : ℕ) : ℝ :=
  ∑ i ∈ a.labels ∩ labelBlock M, if b < |a.positions i| then (a.positions i)⁻¹ else 0

/-- The source's centering error summand in (8.54). -/
def reciprocalShiftError (u v : ℝ) : ℝ := (u - v)⁻¹ + v⁻¹

/-- The infinite error tail, with the same symmetric label cutoff as (8.51). -/
def initialShiftErrorTailTerm (x : ℤ → ℝ) (M : ℕ) (i : ℤ) : ℝ :=
  if i ∉ labelBlock M then reciprocalShiftError (x 0) (x i) else 0

/-- Exact identity underlying the `O(|i|⁻²)` error in (8.55). -/
theorem reciprocalShiftError_eq {u v : ℝ} (hv : v ≠ 0) (huv : u - v ≠ 0) :
    reciprocalShiftError u v = u / (v * (u - v)) := by
  unfold reciprocalShiftError
  field_simp
  ring

/-- Linear separation and a bounded anchor give the summable centering-error bound. -/
theorem abs_reciprocalShiftError_le {u v c C n b : ℝ}
    (hc : 0 < c) (hn : 0 < n) (hC : 0 ≤ C) (hb : 0 < b)
    (hu : |u| ≤ C) (hd : c * n ≤ |v - u|) (hlarge : 2 * (b + C) < c * n) :
    b < |v| ∧ |reciprocalShiftError u v| ≤ (2 * C / c ^ 2) * n ^ (-2 : ℝ) := by
  have htri : |v - u| ≤ |v| + |u| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le v (-u)
  have hvlow : c * n / 2 ≤ |v| := by linarith
  have hvpos : 0 < |v| := by nlinarith
  have hdpos : 0 < |u - v| := by rw [abs_sub_comm]; exact (mul_pos hc hn).trans_le hd
  have hv : v ≠ 0 := abs_pos.mp hvpos
  have huv : u - v ≠ 0 := abs_pos.mp hdpos
  refine ⟨by linarith, ?_⟩
  rw [reciprocalShiftError_eq hv huv, abs_div, abs_mul]
  have hden : c ^ 2 * n ^ 2 / 2 ≤ |v| * |u - v| := by
    rw [abs_sub_comm]
    nlinarith [mul_le_mul hvlow hd (by positivity : 0 ≤ c * n) (abs_nonneg v)]
  calc
    _ ≤ C / (c ^ 2 * n ^ 2 / 2) := div_le_div₀ hC hu (by positivity) hden
    _ = (2 * C / c ^ 2) * n ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hn.le, Real.rpow_ofNat]
      field_simp

/-- Large integer labels have arbitrarily large absolute real casts. -/
theorem eventually_cofinite_int_abs_gt (R : ℝ) : ∀ᶠ i : ℤ in cofinite, R < |(i : ℝ)| := by
  apply eventually_cofinite_int_of_nat_pos_neg
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop R] with n hn
  simpa only [Int.cast_natCast, Int.cast_neg, abs_neg, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] using And.intro hn hn

/-- The zero-centred reciprocal errors are dominated by a single summable integer function. -/
theorem summable_initialShiftError_majorant (C c : ℝ) :
    Summable (fun i : ℤ => (2 * C / c ^ 2) * |(i : ℝ)| ^ (-2 : ℝ)) := by
  exact (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)).mul_left _

/-- Finite centering error `e_(N,M)` in (8.54). -/
def FiniteRow.initialShiftError (a : FiniteRow) (M : ℕ) : ℝ :=
  ∑ i ∈ a.labels \ labelBlock M, reciprocalShiftError (a.positions 0) (a.positions i)

/-- A label outside the symmetric block has absolute size greater than the cutoff. -/
theorem abs_label_gt_of_not_mem {M : ℕ} {i : ℤ} (hi : i ∉ labelBlock M) :
    (M : ℝ) < |(i : ℝ)| := by
  have hi' : (M : ℤ) < |i| := by
    simpa only [labelBlock, Finset.mem_Icc, ← abs_le, not_le] using hi
  exact_mod_cast hi'

/-- Finite label blocks are eventually fully inside every padded approximation. -/
theorem eventually_labelBlock_subset_of_padded_tendsto {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal))) (M : ℕ) :
    ∀ᶠ N in atTop, labelBlock M ⊆ (a N).labels := by
  apply (eventually_all_finset (labelBlock M)).mpr
  intro i hi
  exact eventually_mem_labels_of_padded_tendsto (hlim i)

/-- The fixed reciprocal head converges by coordinatewise convergence and cutoff admissibility. -/
theorem finiteRow_reciprocalHead_tendsto {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    {b : ℝ} (hb : 0 < b) (hxb : ∀ i, |x i| ≠ b) (M : ℕ) :
    Tendsto (fun N => (a N).reciprocalHead b M) atTop (𝓝 (labelReciprocal b x M)) := by
  have ht : Tendsto
      (fun N => ∑ i ∈ labelBlock M, if b < |(a N).positions i| then ((a N).positions i)⁻¹ else 0)
      atTop (𝓝 (labelReciprocal b x M)) :=
    tendsto_finsetSum _ (fun i hi =>
      tendsto_cut_reciprocal (positions_tendsto_of_padded_tendsto (hlim i)) hb (hxb i))
  apply ht.congr'
  filter_upwards [eventually_labelBlock_subset_of_padded_tendsto hlim M] with N hN
  simp only [FiniteRow.reciprocalHead, Finset.inter_eq_right.mpr hN]

/-- Exact signed decomposition (8.54); the centering error has the displayed positive sign. -/
theorem FiniteRow.initialDriftTail_eq (a : FiniteRow) (b : ℝ) (M : ℕ)
    (hout : ∀ i ∈ a.labels \ labelBlock M, b < |a.positions i|) :
    a.initialDriftTail M = -a.reciprocal b + a.reciprocalHead b M + a.initialShiftError M := by
  have hrecip : a.reciprocal b = a.reciprocalHead b M +
      ∑ i ∈ a.labels \ labelBlock M, (a.positions i)⁻¹ := by
    rw [FiniteRow.reciprocal, ← Finset.sum_inter_add_sum_sdiff a.labels (labelBlock M)]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact ite_eq_left (hout i hi)
  have herr : a.initialShiftError M = a.initialDriftTail M +
      ∑ i ∈ a.labels \ labelBlock M, (a.positions i)⁻¹ := by
    simp only [FiniteRow.initialShiftError, reciprocalShiftError, Finset.sum_add_distrib,
      FiniteRow.initialDriftTail, finiteDrift_eq_sum]
  linarith

/-- Eventual finite anchor bounds are inherited by the limiting anchor. -/
theorem initial_anchor_bound_of_padded_tendsto {a : ℕ → FiniteRow} {x : ℤ → ℝ} {C : ℝ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hC : ∀ᶠ N in atTop, |(a N).positions 0| ≤ C) : |x 0| ≤ C :=
  le_of_tendsto (positions_tendsto_of_padded_tendsto (hlim 0)).abs hC

/-- Eventual uniform tail separation passes to the limiting configuration. -/
theorem initial_linear_bound_of_padded_tendsto {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {c : ℝ} {M₀ : ℕ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hlinear : ∀ᶠ N in atTop, ∀ i ∈ (a N).labels, M₀ ≤ i.natAbs →
      c * |(i : ℝ)| ≤ |(a N).positions i - (a N).positions 0|) :
    ∀ i : ℤ, M₀ ≤ i.natAbs → c * |(i : ℝ)| ≤ |x i - x 0| := by
  intro i hi
  have ht := ((positions_tendsto_of_padded_tendsto (hlim i)).sub
    (positions_tendsto_of_padded_tendsto (hlim 0))).abs
  apply ge_of_tendsto ht
  filter_upwards [hlinear, eventually_mem_labels_of_padded_tendsto (hlim i)] with N hN hNi
  exact hN i hNi hi

/-- One sufficiently large label threshold controls all subsequent reciprocal-error tails. -/
theorem initial_tail_label_estimates {c C b : ℝ} {M₀ L M : ℕ}
    (hc : 0 < c) (hM₀ : M₀ ≤ L) (hL : 2 * (b + C) < c * (L : ℝ))
    (hM : L ≤ M) {i : ℤ} (hi : i ∉ labelBlock M) :
    M₀ ≤ i.natAbs ∧ 0 < |(i : ℝ)| ∧ 2 * (b + C) < c * |(i : ℝ)| := by
  have habs := abs_label_gt_of_not_mem hi
  have hnat : M < i.natAbs := by
    have hcast : (i.natAbs : ℝ) = |(i : ℝ)| := by
      simpa only [Int.cast_natCast, Int.cast_abs] using
        congrArg (fun k : ℤ => (k : ℝ)) (Int.natCast_natAbs i)
    rw [← hcast] at habs
    exact_mod_cast habs
  refine ⟨by omega, lt_of_le_of_lt (Nat.cast_nonneg M) habs, ?_⟩
  have hLM : (L : ℝ) ≤ M := by exact_mod_cast hM
  exact hL.trans (mul_lt_mul_of_pos_left (hLM.trans_lt habs) hc)

/-- A fixed limiting centering-error tail is bounded by the summable square-label majorant. -/
theorem initialShiftErrorTailTerm_bound {x : ℤ → ℝ} {b c C : ℝ} {M₀ L M : ℕ}
    (hb : 0 < b) (hc : 0 < c) (hC : 0 ≤ C) (hanchor : |x 0| ≤ C)
    (hlinear : ∀ i : ℤ, M₀ ≤ i.natAbs → c * |(i : ℝ)| ≤ |x i - x 0|)
    (hM₀ : M₀ ≤ L) (hL : 2 * (b + C) < c * (L : ℝ)) (hM : L ≤ M) (i : ℤ) :
    ‖initialShiftErrorTailTerm x M i‖ ≤ (2 * C / c ^ 2) * |(i : ℝ)| ^ (-2 : ℝ) := by
  by_cases hi : i ∉ labelBlock M
  · obtain ⟨hi₀, hipos, hilarge⟩ := initial_tail_label_estimates hc hM₀ hL hM hi
    simpa only [initialShiftErrorTailTerm, ite_eq_left hi, Real.norm_eq_abs] using
      (abs_reciprocalShiftError_le hc hipos hC hb hanchor (hlinear i hi₀) hilarge).2
  · simp only [initialShiftErrorTailTerm, ite_eq_right hi, norm_zero]
    positivity

/-- Dominated convergence transports the initial centering error across finite padded rows. -/
theorem finiteRow_initialShiftError_tendsto {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {b c C : ℝ} {M₀ L M : ℕ}
    (hb : 0 < b) (hc : 0 < c) (hC : 0 ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hanchor : ∀ᶠ N in atTop, |(a N).positions 0| ≤ C)
    (hlinear : ∀ᶠ N in atTop, ∀ i ∈ (a N).labels, M₀ ≤ i.natAbs →
      c * |(i : ℝ)| ≤ |(a N).positions i - (a N).positions 0|)
    (hM₀ : M₀ ≤ L) (hL : 2 * (b + C) < c * (L : ℝ)) (hM : L ≤ M) :
    Tendsto (fun N => (a N).initialShiftError M) atTop
      (𝓝 (∑' i : ℤ, initialShiftErrorTailTerm x M i)) := by
  let f : ℕ → ℤ → ℝ := fun N i =>
    if i ∈ (a N).labels \ labelBlock M then
      reciprocalShiftError ((a N).positions 0) ((a N).positions i) else 0
  have hanchorx := initial_anchor_bound_of_padded_tendsto hlim hanchor
  have hlinearx := initial_linear_bound_of_padded_tendsto hlim hlinear
  have hpoint : ∀ i : ℤ, Tendsto (fun N => f N i) atTop (𝓝 (initialShiftErrorTailTerm x M i)) := by
    intro i
    by_cases hi : i ∉ labelBlock M
    · obtain ⟨hi₀, hipos, hilarge⟩ := initial_tail_label_estimates hc hM₀ hL hM hi
      have hlin := hlinearx i hi₀
      have hout := (abs_reciprocalShiftError_le hc hipos hC hb hanchorx hlin hilarge).1
      have hxi : x i ≠ 0 := abs_pos.mp (hb.trans hout)
      have hdiff : x 0 - x i ≠ 0 := by
        apply abs_pos.mp
        rw [abs_sub_comm]
        exact (mul_pos hc hipos).trans_le hlin
      have ht := (((positions_tendsto_of_padded_tendsto (hlim 0)).sub
        (positions_tendsto_of_padded_tendsto (hlim i))).inv₀ hdiff).add
        ((positions_tendsto_of_padded_tendsto (hlim i)).inv₀ hxi)
      simp only [initialShiftErrorTailTerm, ite_eq_left hi]
      apply ht.congr'
      filter_upwards [eventually_mem_labels_of_padded_tendsto (hlim i)] with N hNi
      simp [f, Finset.mem_sdiff, hNi, hi, reciprocalShiftError]
    · have himem : i ∈ labelBlock M := not_not.mp hi
      simp only [initialShiftErrorTailTerm, ite_eq_right hi]
      have heq : (fun N => f N i) = (fun _ : ℕ => 0) := by
        funext N
        simp [f, Finset.mem_sdiff, himem]
      rw [heq]
      exact tendsto_const_nhds
  have hbound : ∀ᶠ N in atTop, ∀ i : ℤ,
      ‖f N i‖ ≤ (2 * C / c ^ 2) * |(i : ℝ)| ^ (-2 : ℝ) := by
    filter_upwards [hanchor, hlinear] with N hNa hNl i
    by_cases hi : i ∈ (a N).labels \ labelBlock M
    · obtain ⟨hiN, hiM⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨hi₀, hipos, hilarge⟩ := initial_tail_label_estimates hc hM₀ hL hM hiM
      simpa only [f, ite_eq_left hi, Real.norm_eq_abs] using
        (abs_reciprocalShiftError_le hc hipos hC hb hNa (hNl i hiN hi₀) hilarge).2
    · simp only [f, ite_eq_right hi, norm_zero]
      positivity
  have ht := tendsto_tsum_of_dominated_convergence (summable_initialShiftError_majorant C c) hpoint hbound
  apply ht.congr'
  apply Eventually.of_forall
  intro N
  dsimp only
  unfold FiniteRow.initialShiftError
  rw [tsum_eq_sum (s := (a N).labels \ labelBlock M) (fun i hi => by simp only [f, ite_eq_right hi])]
  apply Finset.sum_congr rfl
  intro i hi
  exact ite_eq_left hi

/-- The limiting summable centering-error tails vanish as the label cutoff grows. -/
theorem initialShiftErrorTail_tendsto_zero {x : ℤ → ℝ} {b c C : ℝ} {M₀ L : ℕ}
    (hb : 0 < b) (hc : 0 < c) (hC : 0 ≤ C) (hanchor : |x 0| ≤ C)
    (hlinear : ∀ i : ℤ, M₀ ≤ i.natAbs → c * |(i : ℝ)| ≤ |x i - x 0|)
    (hM₀ : M₀ ≤ L) (hL : 2 * (b + C) < c * (L : ℝ)) :
    Tendsto (fun M => ∑' i : ℤ, initialShiftErrorTailTerm x M i) atTop (𝓝 0) := by
  have hp : ∀ i : ℤ, Tendsto (fun M => initialShiftErrorTailTerm x M i) atTop (𝓝 (0 : ℝ)) := by
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i.natAbs] with M hM
    have hi : i ∈ labelBlock M := by
      simp only [labelBlock, Finset.mem_Icc, ← abs_le]
      rw [← Int.natCast_natAbs]
      exact_mod_cast hM
    simp only [initialShiftErrorTailTerm, not_not.mpr hi, ite_false]
  have hbnd : ∀ᶠ M in atTop, ∀ i : ℤ,
      ‖initialShiftErrorTailTerm x M i‖ ≤ (2 * C / c ^ 2) * |(i : ℝ)| ^ (-2 : ℝ) := by
    filter_upwards [eventually_ge_atTop L] with M hM i
    exact initialShiftErrorTailTerm_bound hb hc hC hanchor hlinear hM₀ hL hM i
  simpa only [tsum_zero] using
    tendsto_tsum_of_dominated_convergence (summable_initialShiftError_majorant C c) hp hbnd

/-- Exact inner-`N` limit behind Proposition 8.18, conditional only on explicit linear tail
separation, a bounded anchor, padded convergence, and the finite reciprocal limit. -/
theorem initialDriftTail_tendsto_of_linear_bounds {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {b c C r γ : ℝ} {M₀ L M : ℕ}
    (hb : 0 < b) (hxb : ∀ i, |x i| ≠ b) (hc : 0 < c) (hC : 0 ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hanchor : ∀ᶠ N in atTop, |(a N).positions 0| ≤ C)
    (hlinear : ∀ᶠ N in atTop, ∀ i ∈ (a N).labels, M₀ ≤ i.natAbs →
      c * |(i : ℝ)| ≤ |(a N).positions i - (a N).positions 0|)
    (hfinite : Tendsto (fun N => (a N).reciprocal b) atTop (𝓝 (r + γ)))
    (hM₀ : M₀ ≤ L) (hL : 2 * (b + C) < c * (L : ℝ)) (hM : L ≤ M) :
    Tendsto (fun N => (a N).initialDriftTail M + γ) atTop
      (𝓝 (labelReciprocal b x M - r + ∑' i : ℤ, initialShiftErrorTailTerm x M i)) := by
  have hhead := finiteRow_reciprocalHead_tendsto hlim hb hxb M
  have herr := finiteRow_initialShiftError_tendsto hb hc hC hlim hanchor hlinear hM₀ hL hM
  have hdecomp : ∀ᶠ N in atTop,
      (a N).initialDriftTail M = -(a N).reciprocal b + (a N).reciprocalHead b M +
        (a N).initialShiftError M := by
    filter_upwards [hanchor, hlinear] with N hNa hNl
    apply FiniteRow.initialDriftTail_eq
    intro i hi
    obtain ⟨hiN, hiM⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hi₀, hipos, hilarge⟩ := initial_tail_label_estimates hc hM₀ hL hM hiM
    exact (abs_reciprocalShiftError_le hc hipos hC hb hNa (hNl i hiN hi₀) hilarge).1
  have ht := ((hfinite.neg.add hhead).add herr).add_const γ
  have hid : -(r + γ) + labelReciprocal b x M +
      (∑' i : ℤ, initialShiftErrorTailTerm x M i) + γ =
      labelReciprocal b x M - r + ∑' i : ℤ, initialShiftErrorTailTerm x M i := by ring
  rw [hid] at ht
  apply ht.congr'
  filter_upwards [hdecomp] with N hN
  rw [hN]

/-- Proposition 8.18, (8.52), with the exact `+γ` sign. Its sole geometric premise is the
explicit eventual uniform linear lower bound on finite cumulative distances. -/
theorem initialDriftTail_limsup_tendsto_zero_of_linear_bounds
    {a : ℕ → FiniteRow} {x : ℤ → ℝ} {b c C γ : ℝ} {M₀ : ℕ}
    (hb : 0 < b) (hxb : ∀ i, |x i| ≠ b) (hc : 0 < c) (hC : 0 ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hanchor : ∀ᶠ N in atTop, |(a N).positions 0| ≤ C)
    (hlinear : ∀ᶠ N in atTop, ∀ i ∈ (a N).labels, M₀ ≤ i.natAbs →
      c * |(i : ℝ)| ≤ |(a N).positions i - (a N).positions 0|)
    (hdisc : HasReciprocalDiscrepancy b a x γ) :
    Tendsto (fun M : ℕ => limsup (fun N : ℕ => |(a N).initialDriftTail M + γ|) atTop)
      atTop (𝓝 0) := by
  obtain ⟨r, hr, hfinite⟩ := hdisc
  have hn : Tendsto (fun L : ℕ => c * (L : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc
  obtain ⟨L, hL, hM₀⟩ :=
    ((hn.eventually_gt_atTop (2 * (b + C))).and (eventually_ge_atTop M₀)).exists
  have herror := initialShiftErrorTail_tendsto_zero hb hc hC
    (initial_anchor_bound_of_padded_tendsto hlim hanchor)
    (initial_linear_bound_of_padded_tendsto hlim hlinear) hM₀ hL
  have ht := ((hr.sub_const r).add herror).abs
  simp only [sub_self, add_zero, abs_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop L] with M hM
  exact (initialDriftTail_tendsto_of_linear_bounds hb hxb hc hC hlim hanchor hlinear
    hfinite hM₀ hL hM).abs.limsup_eq.symm

/-- The particle configuration reconstructed from integer-labelled gaps and anchored at zero. -/
def gapPrimitive (l : ℤ → ℝ) (i : ℤ) : ℝ :=
  if 0 ≤ i then ∑ j ∈ Finset.Ico 0 i, l j else -(∑ j ∈ Finset.Ico i 0, l j)

@[simp] theorem gapPrimitive_zero (l : ℤ → ℝ) : gapPrimitive l 0 = 0 := by
  simp [gapPrimitive]

theorem gapPrimitive_of_nonneg (l : ℤ → ℝ) {i : ℤ} (hi : 0 ≤ i) :
    gapPrimitive l i = ∑ j ∈ Finset.Ico 0 i, l j := ite_eq_left hi

theorem gapPrimitive_of_nonpos (l : ℤ → ℝ) {i : ℤ} (hi : i ≤ 0) :
    gapPrimitive l i = -(∑ j ∈ Finset.Ico i 0, l j) := by
  by_cases hz : i = 0
  · subst i; simp
  · exact ite_eq_right (by omega)

/-- Telescoping reconstructs exactly the specified gaps. -/
@[simp] theorem realGaps_gapPrimitive (l : ℤ → ℝ) : realGaps (gapPrimitive l) = l := by
  funext i
  unfold realGaps
  by_cases hi : 0 ≤ i
  · rw [gapPrimitive_of_nonneg l (by omega : 0 ≤ i + 1), gapPrimitive_of_nonneg l hi,
      ← Finset.sum_Ico_add_eq_sum_Ico_add_one hi]
    ring
  · have hi' : i < 0 := lt_of_not_ge hi
    rw [gapPrimitive_of_nonpos l (by omega : i + 1 ≤ 0), gapPrimitive_of_nonpos l hi'.le,
      ← Finset.insert_Ico_add_one_left_eq_Ico hi', Finset.sum_insert (by simp)]
    ring

/-- Positive regular gaps reconstruct a regular anchored particle configuration. -/
theorem RegularGaps.gapPrimitive_regular {κ ρ p : ℝ} {l : ℤ → ℝ}
    (h : RegularGaps κ ρ p l) : RegularGaps κ ρ p (realGaps (gapPrimitive l)) := by
  simpa only [realGaps_gapPrimitive] using h

/-- A fixed regular gap vector gives a linear lower bound for both cumulative-gap tails. -/
theorem RegularGaps.gapPrimitive_linear_lower_bound {κ ρ p : ℝ} {l : ℤ → ℝ}
    (h : RegularGaps κ ρ p l) (hκ : 0 < κ) (hρ : 0 < ρ) :
    ∃ M₀ : ℕ, ∀ i : ℤ, M₀ ≤ i.natAbs →
      ρ / 2 * |(i : ℝ)| ≤ |gapPrimitive l i| := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (h.gapPrimitive_regular.eventually_linear_bounds hκ hρ)
  refine ⟨M₀, ?_⟩
  intro i hi
  obtain ⟨hp, hm⟩ := hM₀ i.natAbs hi
  by_cases hip : 0 ≤ i
  · have heq : (i.natAbs : ℤ) = i := by rw [Int.natCast_natAbs, abs_of_nonneg hip]
    have hcast : (i.natAbs : ℝ) = |(i : ℝ)| := by
      simpa only [Int.cast_natCast, Int.cast_abs] using
        congrArg (fun k : ℤ => (k : ℝ)) (Int.natCast_natAbs i)
    rw [heq, hcast] at hp
    exact hp.trans (le_abs_self _)
  · have hin : i ≤ 0 := le_of_not_ge hip
    have heq : -(i.natAbs : ℤ) = i := by rw [Int.natCast_natAbs, abs_of_nonpos hin, neg_neg]
    have hcast : (i.natAbs : ℝ) = |(i : ℝ)| := by
      simpa only [Int.cast_natCast, Int.cast_abs] using
        congrArg (fun k : ℤ => (k : ℝ)) (Int.natCast_natAbs i)
    rw [heq, hcast] at hm
    have := (neg_le_neg hm).trans (neg_le_abs (gapPrimitive l i))
    simpa only [neg_neg] using this

/-- A fixed lower-envelope gap is below every subsequent finite internal real gap. -/
theorem infGaps_toReal_le_realGaps {a : ℕ → FiniteRow} {N₀ N : ℕ} (hN : N₀ ≤ N)
    {i : ℤ} (hi : (a N).HasGap i) :
    (infGaps a N₀ i).toReal ≤ realGaps (a N).positions i := by
  have hinf : infGaps a N₀ i ≤ (a N).gap i := by
    unfold infGaps
    exact iInf_le (fun n : {n : ℕ // N₀ ≤ n} => (a n.val).gap i) ⟨N, hN⟩
  have hpos : 0 ≤ realGaps (a N).positions i := by
    obtain ⟨hi₀, hi₁⟩ := hi
    exact (sub_pos.mpr ((a N).ordered (Finset.mem_Icc.mp hi₀) (Finset.mem_Icc.mp hi₁) (by omega))).le
  rw [FiniteRow.gap, ite_eq_left hi] at hinf
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hinf
  unfold realGaps at hpos ⊢
  rwa [ENNReal.toReal_ofReal hpos] at hreal

/-- Every finite cumulative distance dominates the fixed lower-envelope reconstruction. -/
theorem abs_gapPrimitive_le_finite_distance {a : ℕ → FiniteRow} {N₀ N : ℕ}
    {κ ρ p : ℝ} (hN : N₀ ≤ N)
    (hreg : RegularGaps κ ρ p (fun i => (infGaps a N₀ i).toReal))
    (hzero : 0 ∈ (a N).labels) {i : ℤ} (hi : i ∈ (a N).labels) :
    |gapPrimitive (fun j => (infGaps a N₀ j).toReal) i| ≤
      |(a N).positions i - (a N).positions 0| := by
  have hcmp := abs_particle_sub_le_of_realGaps_le
    (hreg.gapPrimitive_regular.strictMono.strictMonoOn (Set.Icc (a N).left (a N).right))
    (a N).ordered hi hzero
  simp only [gapPrimitive_zero, sub_zero] at hcmp
  apply hcmp
  intro j hj
  rw [realGaps_gapPrimitive]
  apply infGaps_toReal_le_realGaps hN
  simp only [FiniteRow.HasGap, FiniteRow.labels, Finset.mem_Icc]
  simp only [Finset.mem_Ico] at hj
  omega

/-- The regular-approximation lower envelope gives the deterministic linear
cumulative-gap estimate (8.53), after discarding a finite initial segment. -/
theorem RegularApproximation.eventually_uniform_initial_linear_bound
    {κ ρ p : ℝ} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (h : RegularApproximation κ ρ p a x) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, ∀ᶠ N in atTop,
      0 ∈ (a N).labels ∧ ∀ i ∈ (a N).labels, M₀ ≤ i.natAbs →
        c * |(i : ℝ)| ≤ |(a N).positions i - (a N).positions 0| := by
  obtain ⟨C, N₀, density, hdensity, hdlim, htail, hupper⟩ := h.2
  have hreg := (htail N₀ le_rfl).2.1
  obtain ⟨M₀, hM₀⟩ := hreg.gapPrimitive_linear_lower_bound hκ (hdensity N₀)
  refine ⟨density N₀ / 2, half_pos (hdensity N₀), M₀, ?_⟩
  filter_upwards [eventually_ge_atTop N₀, eventually_mem_labels_of_padded_tendsto (h.1 0)] with N hN hzero
  refine ⟨hzero, ?_⟩
  intro i hi hMi
  exact (hM₀ i hMi).trans (abs_gapPrimitive_le_finite_distance hN hreg hzero hi)

/-- The original regular-approximation assumptions discharge the geometric premise of
Proposition 8.18; no linear lower bound remains as an input. -/
theorem RegularApproximation.initialDriftTail_limsup_tendsto_zero
    {κ ρ p : ℝ} {a : ℕ → FiniteRow} {x : ℤ → ℝ} {b γ : ℝ}
    (ha : RegularApproximation κ ρ p a x) (hκ : 0 < κ)
    (hb : AdmissibleLabelCutoff b a x) (hdisc : HasReciprocalDiscrepancy b a x γ) :
    Tendsto (fun M : ℕ => limsup (fun N : ℕ => |(a N).initialDriftTail M + γ|) atTop)
      atTop (𝓝 0) := by
  obtain ⟨c, hc, M₀, hlinear⟩ := ha.eventually_uniform_initial_linear_bound hκ
  have hanchor : ∀ᶠ N in atTop, |(a N).positions 0| ≤ |x 0| + 1 :=
    (positions_tendsto_of_padded_tendsto (ha.1 0)).abs.eventually_le_const (lt_add_one _)
  exact initialDriftTail_limsup_tendsto_zero_of_linear_bounds hb.1 hb.2.1 hc
    (by positivity : 0 ≤ |x 0| + 1) ha.1 hanchor (hlinear.mono fun N hN => hN.2) hdisc

/-- Proposition 8.18 with exactly the initial reciprocal-limit normalization in Theorem B. -/
theorem initialDriftTail_limsup_tendsto_zero {κ ρ p : ℝ} {a : ℕ → FiniteRow}
    {x : ℤ → ℝ} {b reciprocalLimit : ℝ}
    (hx : RegularGaps κ ρ p (realGaps x)) (ha : RegularApproximation κ ρ p a x)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hb : AdmissibleLabelCutoff b a x)
    (hfinite : Tendsto (fun N => (a N).reciprocal b) atTop (𝓝 reciprocalLimit)) :
    let γ := reciprocalLimit - limUnder atTop (labelReciprocal b x)
    Tendsto (fun M : ℕ => limsup (fun N : ℕ => |(a N).initialDriftTail M + γ|) atTop)
      atTop (𝓝 0) :=
  ha.initialDriftTail_limsup_tendsto_zero hκ hb
    (hx.reciprocal_discrepancy_all_cutoffs hκ hρ ha hb hfinite b hb)

/-- On a finite ordered row, the cumulative real gap is the absolute particle distance. -/
theorem FiniteRow.sum_realGaps_gapBlock (a : FiniteRow) (hzero : 0 ∈ a.labels)
    {i : ℤ} (hi : i ∈ a.labels) :
    ∑ j ∈ gapBlock i, realGaps a.positions j = |a.positions i - a.positions 0| := by
  rw [gapBlock, sum_realGaps_Ico _ (min_le_max)]
  have hzero' := Finset.mem_Icc.mp hzero
  have hi' := Finset.mem_Icc.mp hi
  by_cases hip : 0 ≤ i
  · rw [min_eq_left hip, max_eq_right hip,
      abs_of_nonneg (sub_nonneg.mpr (a.ordered.monotoneOn hzero' hi' hip))]
  · have hin : i ≤ 0 := le_of_not_ge hip
    rw [min_eq_right hin, max_eq_left hin,
      abs_of_nonpos (sub_nonpos.mpr (a.ordered.monotoneOn hi' hzero' hin))]
    ring

/-- The signed cumulative-gap reciprocal in (8.51) is exactly the particle-drift summand. -/
theorem FiniteRow.signed_cumulative_reciprocal (a : FiniteRow) (hzero : 0 ∈ a.labels)
    {i : ℤ} (hi : i ∈ a.labels) (hi0 : i ≠ 0) :
    (a.positions 0 - a.positions i)⁻¹ =
      if i < 0 then (∑ j ∈ gapBlock i, realGaps a.positions j)⁻¹
      else -(∑ j ∈ gapBlock i, realGaps a.positions j)⁻¹ := by
  rw [a.sum_realGaps_gapBlock hzero hi]
  by_cases hin : i < 0
  · rw [ite_eq_left hin, abs_of_neg (sub_neg.mpr
      (a.ordered (Finset.mem_Icc.mp hi) (Finset.mem_Icc.mp hzero) hin))]
    congr 1
    ring
  · have hip : 0 < i := by omega
    rw [ite_eq_right hin, abs_of_pos (sub_pos.mpr
      (a.ordered (Finset.mem_Icc.mp hzero) (Finset.mem_Icc.mp hi) hip))]
    rw [show a.positions 0 - a.positions i = -(a.positions i - a.positions 0) by ring, inv_neg]

/-- Exact bridge from the checked finite erased-sum tail to the source's positive-left,
negative-right cumulative-gap formulation. -/
theorem FiniteRow.initialDriftTail_eq_signed_cumulative_sum (a : FiniteRow)
    (hzero : 0 ∈ a.labels) (M : ℕ) :
    a.initialDriftTail M = ∑ i ∈ a.labels \ labelBlock M,
      if i < 0 then (∑ j ∈ gapBlock i, realGaps a.positions j)⁻¹
      else -(∑ j ∈ gapBlock i, realGaps a.positions j)⁻¹ := by
  rw [FiniteRow.initialDriftTail, finiteDrift_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply a.signed_cumulative_reciprocal hzero (Finset.mem_sdiff.mp hi).1
  intro hi0
  have himem := (Finset.mem_sdiff.mp hi).2
  simp [hi0, labelBlock] at himem

end
end InfiniteDyson
