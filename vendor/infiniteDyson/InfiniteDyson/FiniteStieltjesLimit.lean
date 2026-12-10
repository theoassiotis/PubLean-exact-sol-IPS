module

public import InfiniteDyson.ParticleDriftLimit
public import InfiniteDyson.ResolventReal
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original finite Stieltjes limit in Assiotis–Li, Proposition 8.21,
(8.63)–(8.65). The compact-time gap convergence and cumulative displacement
inputs are explicit, as in the checked particle-drift passage. -/
@[expose] public section
open Filter Finset MeasureTheory Set
open scoped BigOperators Topology
namespace InfiniteDyson
noncomputable section

/-- The correction between a resolvent and the reciprocal centered at particle zero.
Its positive sign here gives `S_N = head - drift_tail + correction_tail` in (8.65). -/
def anchoredResolventCorrection (x : ℤ → ℝ) (z : ℂ) (i : ℤ) : ℂ :=
  resolvent (x i) z + (((x 0 - x i)⁻¹ : ℝ) : ℂ)

/-- The finite reciprocal-correction tail in (8.64). -/
def finiteResolventCorrectionTail (I : Finset ℤ) (x : ℤ → ℝ) (z : ℂ) (M : ℕ) : ℂ :=
  ∑ i ∈ I \ labelBlock M, anchoredResolventCorrection x z i

/-- Exact original finite-transform grouping (8.65), with the signed drift tail. -/
theorem finiteStieltjes_eq_head_sub_driftTail_add_correction
    (I : Finset ℤ) (x : ℤ → ℝ) (z : ℂ) (M : ℕ) (hsub : labelBlock M ⊆ I) :
    finiteStieltjes I x z = stieltjesPartial x M z -
      ((finiteDrift (I \ labelBlock M) x 0 : ℝ) : ℂ) + finiteResolventCorrectionTail I x z M := by
  have hs := Finset.sum_inter_add_sum_sdiff I (labelBlock M) (fun i => resolvent (x i) z)
  rw [Finset.inter_eq_right.mpr hsub] at hs
  simp only [finiteStieltjes, stieltjesPartial, finiteResolventCorrectionTail,
    anchoredResolventCorrection, Finset.sum_add_distrib, finiteDrift_eq_sum]
  push_cast
  rw [← hs]
  ring

/-- The centering correction is uniformly of inverse-square label size. -/
theorem norm_anchoredResolventCorrection_le {x : ℤ → ℝ} {z : ℂ} {i : ℤ}
    {c A n : ℝ} (hc : 0 < c) (hn : 0 < n) (hA : 0 ≤ A)
    (hanchor : ‖(x 0 : ℂ) - z‖ ≤ A)
    (hdistance : c * n ≤ |x i - x 0|) (hlarge : 2 * A < c * n) :
    ‖anchoredResolventCorrection x z i‖ ≤ (2 * A / c ^ 2) * n ^ (-2 : ℝ) := by
  have hd : 0 < |x i - x 0| := (mul_pos hc hn).trans_le hdistance
  have hd0 : (x i : ℂ) - (x 0 : ℂ) ≠ 0 := by
    apply norm_pos_iff.mp
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hd
  have htri : |x i - x 0| ≤ ‖(x i : ℂ) - z‖ + A := by
    calc
      _ = ‖(x i : ℂ) - (x 0 : ℂ)‖ := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖((x i : ℂ) - z) + (z - (x 0 : ℂ))‖ := by congr 1; ring
      _ ≤ ‖(x i : ℂ) - z‖ + ‖z - (x 0 : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_sub_rev z (x 0 : ℂ)]; linarith
  have hzlow : c * n / 2 ≤ ‖(x i : ℂ) - z‖ := by linarith
  have hz0 : (x i : ℂ) - z ≠ 0 := norm_pos_iff.mp (by nlinarith)
  have hrev0 : (x 0 : ℂ) - (x i : ℂ) ≠ 0 := by intro h; apply hd0; linear_combination -h
  have hid : anchoredResolventCorrection x z i =
      (z - (x 0 : ℂ)) / (((x i : ℂ) - z) * ((x i : ℂ) - (x 0 : ℂ))) := by
    unfold anchoredResolventCorrection resolvent
    push_cast
    field_simp
    ring
  rw [hid, norm_div, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hden : c ^ 2 * n ^ 2 / 2 ≤ ‖(x i : ℂ) - z‖ * |x i - x 0| := by
    nlinarith [mul_le_mul hzlow hdistance (by positivity : 0 ≤ c * n) (norm_nonneg ((x i : ℂ) - z))]
  calc
    _ ≤ A / (c ^ 2 * n ^ 2 / 2) :=
      div_le_div₀ hA (by simpa only [norm_sub_rev] using hanchor) (by positivity) hden
    _ = (2 * A / c ^ 2) * n ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hn.le, Real.rpow_ofNat]
      field_simp

/-- A compact subset of the upper half-plane has a uniform positive imaginary part. -/
theorem exists_pos_im_lower_bound_of_compact {K : Set ℂ} (hK : IsCompact K)
    (hKH : K ⊆ upperHalfPlane) : ∃ η : ℝ, 0 < η ∧ ∀ z ∈ K, η ≤ z.im :=
  hK.exists_forall_le' Complex.continuous_im.continuousOn (fun _z hz => hKH hz)

/-- Uniform spectral pole separation makes the real-position resolvent globally Lipschitz. -/
theorem norm_resolvent_sub_le_of_im_lower {u v η : ℝ} {z : ℂ}
    (hη : 0 < η) (hz : η ≤ z.im) :
    ‖resolvent u z - resolvent v z‖ ≤ |u - v| / η ^ 2 := by
  have hzpos : 0 < z.im := hη.trans_le hz
  have hu : η ≤ ‖(u : ℂ) - z‖ := by
    apply hz.trans
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hzpos] using
      Complex.abs_im_le_norm ((u : ℂ) - z)
  have hv : η ≤ ‖(v : ℂ) - z‖ := by
    apply hz.trans
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hzpos] using
      Complex.abs_im_le_norm ((v : ℂ) - z)
  have hu0 : (u : ℂ) - z ≠ 0 := norm_pos_iff.mp (hη.trans_le hu)
  have hv0 : (v : ℂ) - z ≠ 0 := norm_pos_iff.mp (hη.trans_le hv)
  have hid : resolvent u z - resolvent v z =
      ((v : ℂ) - (u : ℂ)) / (((u : ℂ) - z) * ((v : ℂ) - z)) := by
    unfold resolvent
    field_simp
    ring
  rw [hid, norm_div, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hd : η ^ 2 ≤ ‖(u : ℂ) - z‖ * ‖(v : ℂ) - z‖ := by
    nlinarith [mul_le_mul hu hv hη.le (norm_nonneg ((u : ℂ) - z))]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hη) hd

/-- Finite complex sums preserve uniform convergence. -/
theorem tendstoUniformlyOn_finset_sum_complex {ι α : Type*} {s : Set α}
    (I : Finset ι) {F : ι → ℕ → α → ℂ} {f : ι → α → ℂ}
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

/-- The fixed-label Stieltjes head converges uniformly on a compact time/spectral product. -/
theorem stieltjesPartial_tendstoUniformlyOn_of_positions
    {Y : ℕ → Time → ℤ → ℝ} {x : Time → ℤ → ℝ} (T : Time)
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ upperHalfPlane)
    (hcoord : ∀ i : ℤ, TendstoUniformlyOn (fun N t => Y N t i)
      (fun t => x t i) atTop (Set.Iic T)) (M : ℕ) :
    TendstoUniformlyOn (fun N (q : Time × ℂ) => stieltjesPartial (Y N q.1) M q.2)
      (fun q => stieltjesPartial (x q.1) M q.2) atTop (Set.Iic T ×ˢ K) := by
  obtain ⟨η, hη, hηK⟩ := exists_pos_im_lower_bound_of_compact hK hKH
  have hterm (i : ℤ) : TendstoUniformlyOn (fun N (q : Time × ℂ) => resolvent (Y N q.1 i) q.2)
      (fun q => resolvent (x q.1 i) q.2) atTop (Set.Iic T ×ˢ K) := by
    have hi := hcoord i
    rw [Metric.tendstoUniformlyOn_iff] at hi ⊢
    intro ε hε
    filter_upwards [hi (ε * η ^ 2) (by positivity)] with N hN q hq
    have he : |Y N q.1 i - x q.1 i| < ε * η ^ 2 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hN q.1 hq.1
    rw [dist_eq_norm, norm_sub_rev]
    exact (norm_resolvent_sub_le_of_im_lower hη (hηK q.2 hq.2)).trans_lt
      ((div_lt_iff₀ (sq_pos_of_pos hη)).mpr he)
  exact tendstoUniformlyOn_finset_sum_complex (labelBlock M) (fun i hi => hterm i)

/-- Initial linear separation remains linear throughout the compact horizon under the
source cumulative displacement estimate; its constants are uniform in the finite array. -/
theorem current_linear_lower_bound_of_displacement {κ c A : ℝ} {M₀ : ℕ}
    {a : ℕ → FiniteRow} {Y : ℕ → Time → ℤ → ℝ} (T : Time)
    (hκ : 0 < κ) (hc : 0 < c)
    (hlower : ∀ᶠ N in atTop, ∀ i ∈ (a N).labels, M₀ ≤ i.natAbs →
      c * |(i : ℝ)| ≤ |(a N).positions i - (a N).positions 0|)
    (hdisplace : ∀ᶠ N in atTop, ∀ t ≤ T, ∀ i ∈ (a N).labels, M₀ ≤ i.natAbs →
      |(Y N t i - Y N t 0) - ((a N).positions i - (a N).positions 0)| ≤
        A * |(i : ℝ)| ^ (1 - κ)) :
    ∃ L : ℕ, ∀ᶠ N in atTop, ∀ t ≤ T, ∀ i ∈ (a N).labels, L ≤ i.natAbs →
      c / 2 * |(i : ℝ)| ≤ |Y N t i - Y N t 0| := by
  obtain ⟨L₀, hL₀, hthreshold⟩ := exists_reciprocal_displacement_threshold (A := A) hκ hc M₀
  refine ⟨L₀ + 1, ?_⟩
  filter_upwards [hlower, hdisplace] with N hNlower hNdisplace t ht i hi hLi
  have hiout : i ∉ labelBlock L₀ := by
    intro himem
    simp only [labelBlock, Finset.mem_Icc, ← abs_le] at himem
    rw [← Int.natCast_natAbs] at himem
    have : i.natAbs ≤ L₀ := by exact_mod_cast himem
    omega
  obtain ⟨hi₀, hipos, hismall⟩ := hthreshold L₀ le_rfl i hiout
  have hd := hNdisplace t ht i hi hi₀
  have hl := hNlower i hi hi₀
  have hpow : |(i : ℝ)| ^ (1 - κ) = |(i : ℝ)| * |(i : ℝ)| ^ (-κ) := by
    conv_rhs => arg 1; rw [← Real.rpow_one |(i : ℝ)|]
    rw [← Real.rpow_add hipos]
    congr 1
  rw [hpow] at hd
  have htri : |(a N).positions i - (a N).positions 0| ≤ |Y N t i - Y N t 0| +
      |(Y N t i - Y N t 0) - ((a N).positions i - (a N).positions 0)| := by
    calc
      _ = |(Y N t i - Y N t 0) -
          ((Y N t i - Y N t 0) - ((a N).positions i - (a N).positions 0))| := by congr 1; ring
      _ ≤ _ := by
        simpa only [sub_eq_add_neg, abs_neg] using
          (abs_add_le (Y N t i - Y N t 0)
            (-((Y N t i - Y N t 0) - ((a N).positions i - (a N).positions 0))))
  nlinarith [mul_le_mul_of_nonneg_left hismall hipos.le]

/-- Uniform summation of the inverse-square resolvent correction over any finite tail. -/
theorem norm_finiteResolventCorrectionTail_le {I : Finset ℤ} {x : ℤ → ℝ} {z : ℂ}
    {c A : ℝ} {M₀ M : ℕ} (hc : 0 < c) (hA : 0 ≤ A)
    (hanchor : ‖(x 0 : ℂ) - z‖ ≤ A)
    (hlower : ∀ i ∈ I, M₀ ≤ i.natAbs → c * |(i : ℝ)| ≤ |x i - x 0|)
    (hM₀ : M₀ ≤ M) (hlarge : 2 * A < c * (M : ℝ)) :
    ‖finiteResolventCorrectionTail I x z M‖ ≤ (2 * A / c ^ 2) * driftTailMajorant 1 M := by
  unfold finiteResolventCorrectionTail
  calc
    _ ≤ ∑ i ∈ I \ labelBlock M, ‖anchoredResolventCorrection x z i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I \ labelBlock M, (2 * A / c ^ 2) * |(i : ℝ)| ^ (-2 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hiI, hiM⟩ := Finset.mem_sdiff.mp hi
      have hiN := natAbs_gt_of_not_mem_labelBlock hiM
      have hipos : 0 < |(i : ℝ)| := lt_of_le_of_lt (Nat.cast_nonneg M) (abs_label_gt_of_not_mem hiM)
      apply norm_anchoredResolventCorrection_le hc hipos hA hanchor (hlower i hiI (by omega))
      exact hlarge.trans (mul_lt_mul_of_pos_left (abs_label_gt_of_not_mem hiM) hc)
    _ = (2 * A / c ^ 2) * ∑ i ∈ I \ labelBlock M, |(i : ℝ)| ^ (-2 : ℝ) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [show (-1 - (1 : ℝ)) = (-2 : ℝ) by norm_num] using
        (sum_driftTailMajorant_le (by norm_num : (0 : ℝ) < 1) I M)

/-- The source correction tails are uniformly small, with a common summable tail majorant. -/
theorem finiteResolventCorrectionTail_uniform_bound {a : ℕ → FiniteRow}
    {Y : ℕ → Time → ℤ → ℝ} {K : Set ℂ} {c A : ℝ} {M₀ : ℕ} (T : Time)
    (hc : 0 < c) (hA : 0 ≤ A)
    (hanchor : ∀ᶠ N in atTop, ∀ t ≤ T, ∀ z ∈ K, ‖(Y N t 0 : ℂ) - z‖ ≤ A)
    (hlower : ∀ᶠ N in atTop, ∀ t ≤ T, ∀ i ∈ (a N).labels, M₀ ≤ i.natAbs →
      c * |(i : ℝ)| ≤ |Y N t i - Y N t 0|) :
    ∃ L : ℕ, ∀ M ≥ L, ∀ᶠ N in atTop, ∀ q ∈ Set.Iic T ×ˢ K,
      ‖finiteResolventCorrectionTail (a N).labels (Y N q.1) q.2 M‖ ≤
        (2 * A / c ^ 2) * driftTailMajorant 1 M := by
  have hn : Tendsto (fun M : ℕ => c * (M : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (hn.eventually_gt_atTop (2 * A))
  refine ⟨max L₀ M₀, ?_⟩
  intro M hM
  filter_upwards [hanchor, hlower] with N hNa hNl q hq
  exact norm_finiteResolventCorrectionTail_le hc hA (hNa q.1 hq.1 q.2 hq.2)
    (hNl q.1 hq.1) (by omega) (hL₀ M (by omega))

/-- A convergent finite anchor stays a uniformly bounded distance from every compact
spectral set, exactly the anchor-to-pole bound used before (8.64). -/
theorem exists_uniform_anchor_spectral_bound {Y : ℕ → Time → ℤ → ℝ} {x : Time → ℤ → ℝ}
    (T : Time) {K : Set ℂ} (hK : IsCompact K) (hcont : Continuous (fun t => x t 0))
    (hanchor : TendstoUniformlyOn (fun N t => Y N t 0) (fun t => x t 0) atTop (Set.Iic T)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ N in atTop, ∀ t ≤ T, ∀ z ∈ K, ‖(Y N t 0 : ℂ) - z‖ ≤ A := by
  have hcompact : IsCompact (Set.Iic T) := by
    have heq : Set.Icc (0 : Time) T = Set.Iic T := by
      ext t
      exact ⟨fun h => h.2, fun h => ⟨bot_le, h⟩⟩
    rw [← heq]
    exact isCompact_Icc
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hcont.continuousOn
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuous_id : Continuous (fun z : ℂ => z)).continuousOn
  refine ⟨1 + |C| + |R|, by positivity, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hanchor
  filter_upwards [hanchor 1 zero_lt_one] with N hN t ht z hz
  have herr : |Y N t 0 - x t 0| < 1 := by
    simpa only [Real.dist_eq, abs_sub_comm] using hN t ht
  have hx := hC t ht
  rw [Real.norm_eq_abs] at hx
  have hz' := hR z hz
  change ‖z‖ ≤ R at hz'
  calc
    _ ≤ ‖(Y N t 0 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
    _ = |Y N t 0| + ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := by
      have htri : |Y N t 0| ≤ |Y N t 0 - x t 0| + |x t 0| := by
        simpa only [sub_add_cancel] using abs_add_le (Y N t 0 - x t 0) (x t 0)
      linarith [le_abs_self C, le_abs_self R]

/-- An anchor limit and fixed cumulative-gap limits give all fixed particle-coordinate limits. -/
theorem positions_tendstoUniformlyOn_of_anchor_and_gaps
    {Y : ℕ → Time → ℤ → ℝ} {x : Time → ℤ → ℝ} (T : Time)
    (hanchor : TendstoUniformlyOn (fun N t => Y N t 0) (fun t => x t 0) atTop (Set.Iic T))
    (hgap : ∀ i : ℤ, TendstoUniformlyOn (fun N t => Y N t i - Y N t 0)
      (fun t => x t i - x t 0) atTop (Set.Iic T)) (i : ℤ) :
    TendstoUniformlyOn (fun N t => Y N t i) (fun t => x t i) atTop (Set.Iic T) := by
  simpa only [sub_add_cancel] using (hgap i).fun_add hanchor

/-- Proposition 8.21 on a compact time/spectral product, retaining the actual finite
Stieltjes transforms and the exact additive correction `+γ`. The source's fixed-gap,
anchor, and cumulative-displacement convergence inputs are explicit. -/
theorem finiteStieltjes_tendstoUniformlyOn_of_cumulative_gap_inputs
    {κ ρ p : ℝ} {a : ℕ → FiniteRow} {x₀ : ℤ → ℝ} {b γ : ℝ}
    {x : Time → ℤ → ℝ} {Y : ℕ → Time → ℤ → ℝ}
    (ha : RegularApproximation κ ρ p a x₀) (hb : AdmissibleLabelCutoff b a x₀)
    (hdisc : HasReciprocalDiscrepancy b a x₀ γ)
    (hreg : RegularGapPath κ ρ p x) (hcont : Continuous (fun t => x t 0))
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ) (T : Time)
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ upperHalfPlane)
    (hanchor : TendstoUniformlyOn (fun N t => Y N t 0) (fun t => x t 0) atTop (Set.Iic T))
    (hgap : ∀ i : ℤ, TendstoUniformlyOn (fun N t => Y N t i - Y N t 0)
      (fun t => x t i - x t 0) atTop (Set.Iic T))
    (hdisplace : ∃ A : ℝ, 0 ≤ A ∧ ∃ M₁ : ℕ, ∀ᶠ N in atTop,
      ∀ t ≤ T, ∀ i ∈ (a N).labels, M₁ ≤ i.natAbs →
        |(Y N t i - Y N t 0) - ((a N).positions i - (a N).positions 0)| ≤
          A * |(i : ℝ)| ^ (1 - κ)) :
    TendstoUniformlyOn (fun N (q : Time × ℂ) => finiteStieltjes (a N).labels (Y N q.1) q.2)
      (fun q => stieltjes (x q.1) q.2 + (γ : ℂ)) atTop (Set.Iic T ×ˢ K) := by
  have hcoord := positions_tendstoUniformlyOn_of_anchor_and_gaps T hanchor hgap
  have hdrift := finite_anchorDrift_tendstoUniformlyOn ha hb hdisc hreg hκ hκ₁ hρ T hgap hdisplace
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
  obtain ⟨Mcurrent, hcurrent⟩ := current_linear_lower_bound_of_displacement T hκ hc hlower' hdisplace'
  obtain ⟨C, hC, hanchorbound⟩ := exists_uniform_anchor_spectral_bound T hK hcont hanchor
  obtain ⟨Lcorrection, hcorrection⟩ := finiteResolventCorrectionTail_uniform_bound T (half_pos hc) hC hanchorbound hcurrent
  have hcompact : IsCompact (Set.Iic T) := by
    have heq : Set.Icc (0 : Time) T = Set.Iic T := by
      ext t
      exact ⟨fun h => h.2, fun h => ⟨bot_le, h⟩⟩
    rw [← heq]
    exact isCompact_Icc
  have hstieltjes : TendstoUniformlyOn (fun M (q : Time × ℂ) => stieltjesPartial (x q.1) M q.2)
      (fun q => stieltjes (x q.1) q.2) atTop (Set.Iic T ×ˢ K) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (hcompact.prod hK)).mp
      ((hreg.stieltjesPartial_tendstoLocallyUniformlyOn hcont hκ hρ).mono
        (fun q hq => ⟨Set.mem_univ _, hKH hq.2⟩))
  have hprincipal := hreg.principalDriftPartial_tendstoUniformlyOn_Iic hκ hκ₁ hρ T 0
  have hmajor := (driftTailMajorant_tendsto_zero (by norm_num : (0 : ℝ) < 1)).const_mul
    (2 * C / (c / 2) ^ 2)
  simp only [mul_zero] at hmajor
  rw [Metric.tendstoUniformlyOn_iff] at hdrift hstieltjes hprincipal ⊢
  intro ε hε
  have hmaj := hmajor.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 6))
  obtain ⟨M, hMs, hMp, hMm, hMc⟩ :=
    ((hstieltjes (ε / 6) (by positivity)).and
      ((hprincipal (ε / 6) (by positivity)).and
        (hmaj.and (eventually_ge_atTop Lcorrection)))).exists
  have hhead := stieltjesPartial_tendstoUniformlyOn_of_positions T hK hKH hcoord M
  have hcore := finite_driftCore_tendstoUniformlyOn hreg T hgap M
  rw [Metric.tendstoUniformlyOn_iff] at hhead hcore
  filter_upwards [hhead (ε / 6) (by positivity), hdrift (ε / 6) (by positivity),
    hcore (ε / 6) (by positivity), hcorrection M hMc,
    eventually_labelBlock_subset_of_padded_tendsto ha.1 M] with N hNh hNd hNc hNr hNsub q hq
  have h₁ : ‖stieltjesPartial (Y N q.1) M q.2 - stieltjesPartial (x q.1) M q.2‖ < ε / 6 := by
    simpa only [dist_eq_norm, norm_sub_rev] using hNh q hq
  have h₂ : ‖-(((finiteDrift (a N).labels (Y N q.1) 0 -
      (principalDrift (x q.1) 0 - γ) : ℝ) : ℂ))‖ < ε / 6 := by
    simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, Real.dist_eq, abs_sub_comm] using hNd q.1 hq.1
  have h₃ : ‖((finiteDrift (labelBlock M) (Y N q.1) 0 - principalDriftPartial (x q.1) 0 M : ℝ) : ℂ)‖ < ε / 6 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, Real.dist_eq, abs_sub_comm] using hNc q.1 hq.1
  have h₄ : ‖stieltjesPartial (x q.1) M q.2 - stieltjes (x q.1) q.2‖ < ε / 6 := by
    simpa only [dist_eq_norm, norm_sub_rev] using hMs q hq
  have h₅ : ‖((principalDriftPartial (x q.1) 0 M - principalDrift (x q.1) 0 : ℝ) : ℂ)‖ < ε / 6 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, Real.dist_eq, abs_sub_comm] using hMp q.1 hq.1
  have h₆ := lt_of_le_of_lt (hNr q hq) hMm
  have hid : finiteStieltjes (a N).labels (Y N q.1) q.2 - (stieltjes (x q.1) q.2 + (γ : ℂ)) =
      (stieltjesPartial (Y N q.1) M q.2 - stieltjesPartial (x q.1) M q.2) +
      (-(((finiteDrift (a N).labels (Y N q.1) 0 - (principalDrift (x q.1) 0 - γ) : ℝ) : ℂ))) +
      (((finiteDrift (labelBlock M) (Y N q.1) 0 - principalDriftPartial (x q.1) 0 M : ℝ) : ℂ)) +
      (stieltjesPartial (x q.1) M q.2 - stieltjes (x q.1) q.2) +
      (((principalDriftPartial (x q.1) 0 M - principalDrift (x q.1) 0 : ℝ) : ℂ)) +
      finiteResolventCorrectionTail (a N).labels (Y N q.1) q.2 M := by
    rw [finiteStieltjes_eq_head_sub_driftTail_add_correction _ _ _ _ hNsub,
      finiteDrift_eq_core_add_tail _ _ _ hNsub]
    push_cast
    ring
  have htri (v₁ v₂ v₃ v₄ v₅ v₆ : ℂ) :
      ‖v₁ + v₂ + v₃ + v₄ + v₅ + v₆‖ ≤ ‖v₁‖ + ‖v₂‖ + ‖v₃‖ + ‖v₄‖ + ‖v₅‖ + ‖v₆‖ := by
    calc
      _ ≤ ‖v₁ + v₂ + v₃ + v₄ + v₅‖ + ‖v₆‖ := norm_add_le _ _
      _ ≤ ‖v₁ + v₂ + v₃ + v₄‖ + ‖v₅‖ + ‖v₆‖ := by linarith [norm_add_le (v₁ + v₂ + v₃ + v₄) v₅]
      _ ≤ ‖v₁ + v₂ + v₃‖ + ‖v₄‖ + ‖v₅‖ + ‖v₆‖ := by linarith [norm_add_le (v₁ + v₂ + v₃) v₄]
      _ ≤ ‖v₁ + v₂‖ + ‖v₃‖ + ‖v₄‖ + ‖v₅‖ + ‖v₆‖ := by linarith [norm_add_le (v₁ + v₂) v₃]
      _ ≤ _ := by linarith [norm_add_le v₁ v₂]
  rw [dist_eq_norm, norm_sub_rev, hid]
  exact (htri _ _ _ _ _ _).trans_lt (by linarith)

/-- Proposition 8.21 in the exact locally uniform time/spectral topology used by
`CoupledLimit`, under the all-horizon cumulative-gap inputs. -/
theorem finiteStieltjes_tendstoLocallyUniformlyOn_of_cumulative_gap_inputs
    {κ ρ p : ℝ} {a : ℕ → FiniteRow} {x₀ : ℤ → ℝ} {b γ : ℝ}
    {x : Time → ℤ → ℝ} {Y : ℕ → Time → ℤ → ℝ}
    (ha : RegularApproximation κ ρ p a x₀) (hb : AdmissibleLabelCutoff b a x₀)
    (hdisc : HasReciprocalDiscrepancy b a x₀ γ)
    (hreg : RegularGapPath κ ρ p x) (hcont : Continuous (fun t => x t 0))
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ)
    (hanchor : TendstoLocallyUniformly (fun N t => Y N t 0) (fun t => x t 0) atTop)
    (hgap : ∀ i : ℤ, TendstoLocallyUniformly (fun N t => Y N t i - Y N t 0)
      (fun t => x t i - x t 0) atTop)
    (hdisplace : ∀ T : Time, ∃ A : ℝ, 0 ≤ A ∧ ∃ M₁ : ℕ, ∀ᶠ N in atTop,
      ∀ t ≤ T, ∀ i ∈ (a N).labels, M₁ ≤ i.natAbs →
        |(Y N t i - Y N t 0) - ((a N).positions i - (a N).positions 0)| ≤
          A * |(i : ℝ)| ^ (1 - κ)) :
    TendstoLocallyUniformlyOn (fun N (q : Time × ℂ) => finiteStieltjes (a N).labels (Y N q.1) q.2)
      (fun q => stieltjes (x q.1) q.2 + (γ : ℂ)) atTop (Set.univ ×ˢ upperHalfPlane) := by
  have hopen : IsOpen (Set.univ ×ˢ upperHalfPlane : Set (Time × ℂ)) :=
    isOpen_univ.prod (isOpen_lt continuous_const Complex.continuous_im)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hopen]
  intro Q hQsub hQ
  obtain ⟨T, hT⟩ := (hQ.image continuous_fst).bddAbove
  let K := Prod.snd '' Q
  have hK : IsCompact K := hQ.image continuous_snd
  have hKH : K ⊆ upperHalfPlane := by
    rintro z ⟨q, hq, rfl⟩
    exact (hQsub hq).2
  have hcompact : IsCompact (Set.Iic T) := by
    have heq : Set.Icc (0 : Time) T = Set.Iic T := by
      ext t
      exact ⟨fun h => h.2, fun h => ⟨bot_le, h⟩⟩
    rw [← heq]
    exact isCompact_Icc
  have haT := (tendstoLocallyUniformly_iff_forall_isCompact.mp hanchor) (Set.Iic T) hcompact
  have hgT (i : ℤ) := (tendstoLocallyUniformly_iff_forall_isCompact.mp (hgap i)) (Set.Iic T) hcompact
  have hprod := finiteStieltjes_tendstoUniformlyOn_of_cumulative_gap_inputs ha hb hdisc
    hreg hcont hκ hκ₁ hρ T hK hKH haT hgT (hdisplace T)
  apply hprod.mono
  intro q hq
  exact ⟨hT (Set.mem_image_of_mem Prod.fst hq), Set.mem_image_of_mem Prod.snd hq⟩

/-- The checked source convergence inputs imply the unchanged `CoupledLimit`
predicate on one common full-measure event, with the actual finite transforms and `+γ`. -/
theorem coupledLimit_of_regular_cumulative_gap_inputs
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {κ ρ p : ℝ} {a : ℕ → FiniteRow} {x₀ : ℤ → ℝ} {b γ : ℝ}
    {XN : ℕ → Particles Ω} {X : Particles Ω}
    (ha : RegularApproximation κ ρ p a x₀) (hb : AdmissibleLabelCutoff b a x₀)
    (hdisc : HasReciprocalDiscrepancy b a x₀ γ)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ)
    (hreg : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t i => X i t ω))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t => X 0 t ω))
    (hanchor : ∀ᵐ ω ∂P, TendstoLocallyUniformly (fun N t => XN N 0 t ω) (fun t => X 0 t ω) atTop)
    (hgap : ∀ᵐ ω ∂P, ∀ i : ℤ,
      TendstoLocallyUniformly (fun N t => XN N i t ω - XN N 0 t ω)
        (fun t => X i t ω - X 0 t ω) atTop)
    (hdisplace : ∀ᵐ ω ∂P, ∀ T : Time, ∃ A : ℝ, 0 ≤ A ∧ ∃ M₁ : ℕ, ∀ᶠ N in atTop,
      ∀ t ≤ T, ∀ i ∈ (a N).labels, M₁ ≤ i.natAbs →
        |(XN N i t ω - XN N 0 t ω) - ((a N).positions i - (a N).positions 0)| ≤
          A * |(i : ℝ)| ^ (1 - κ)) :
    CoupledLimit P a XN X γ := by
  filter_upwards [hreg, hcont, hanchor, hgap, hdisplace] with ω hωreg hωcont hωanchor hωgap hωdisplace
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simpa only [sub_add_cancel] using (hωgap i).fun_add hωanchor
  · intro t z hz
    obtain ⟨D, M, hc⟩ := hωreg.2.2 t
    have hxt : RegularGaps κ ρ p (realGaps (fun i => X i t ω)) :=
      ⟨hωreg.1 t, D, M, hc t le_rfl⟩
    exact hxt.stieltjesPartial_tendsto hκ hρ z
  · exact finiteStieltjes_tendstoLocallyUniformlyOn_of_cumulative_gap_inputs
      (a := a) (x₀ := x₀) (b := b) (γ := γ)
      (x := fun t i => X i t ω) (Y := fun N t i => XN N i t ω)
      ha hb hdisc hωreg hωcont hκ hκ₁ hρ hωanchor hωgap hωdisplace

end
end InfiniteDyson
