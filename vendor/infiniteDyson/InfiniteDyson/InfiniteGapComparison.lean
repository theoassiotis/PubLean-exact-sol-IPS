module

public import InfiniteDyson.ParticleDriftLimit
public import InfiniteDyson.FiniteGapComparison
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The regular `J=ℤ` exterior-compression case of Assiotis–Li,
Lemma 8.14(ii), (8.14)–(8.15). The infinite particle configuration always
retains the regular-gap scope. -/
@[expose] public section
open Filter Finset MeasureTheory Set
open scoped BigOperators Topology
namespace InfiniteDyson
noncomputable section

/-- The adjacent difference of the principal particle drifts. -/
def infiniteGapDrift (x : ℤ → ℝ) (i : ℤ) : ℝ :=
  principalDrift x (i + 1) - principalDrift x i

/-- One nonnegative exterior compression summand in (8.15). -/
def gapCompressionTerm (x : ℤ → ℝ) (i k : ℤ) : ℝ :=
  realGaps x i / (|x (i + 1) - x k| * |x i - x k|)

/-- The exact `J=ℤ` exterior series from (8.15), with every label outside the finite core. -/
def infiniteExteriorGapCompression (I : Finset ℤ) (x : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑' k : ℤ, if k ∉ I then gapCompressionTerm x i k else 0

theorem gapCompressionTerm_nonneg {x : ℤ → ℝ} {i k : ℤ} (hi : 0 ≤ realGaps x i) :
    0 ≤ gapCompressionTerm x i k := div_nonneg hi (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem infiniteExteriorGapCompression_nonneg {I : Finset ℤ} {x : ℤ → ℝ} {i : ℤ}
    (hi : 0 ≤ realGaps x i) : 0 ≤ infiniteExteriorGapCompression I x i := by
  apply tsum_nonneg
  intro k
  by_cases hk : k ∉ I
  · rw [ite_eq_left hk]
    exact gapCompressionTerm_nonneg hi
  · rw [ite_eq_right hk]

/-- The real exterior summand is a gap times the norm of a product of two resolvents. -/
theorem gapCompressionTerm_eq_resolvent_product_norm (x : ℤ → ℝ) (i k : ℤ) :
    gapCompressionTerm x i k = realGaps x i *
      ‖resolvent (x k) (x (i + 1) : ℂ) * resolvent (x k) (x i : ℂ)‖ := by
  rw [norm_mul]
  simp only [resolvent, norm_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [gapCompressionTerm, abs_sub_comm (x k) (x (i + 1)), abs_sub_comm (x k) (x i)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Absolute summability of the exterior compression at every regular configuration. -/
theorem RegularGaps.summable_exteriorGapCompression {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ)
    (I : Finset ℤ) (i : ℤ) :
    Summable (fun k : ℤ => if k ∉ I then gapCompressionTerm x i k else 0) := by
  have hs := (h.summable_norm_resolvent_product hκ hρ (x (i + 1) : ℂ) (x i : ℂ)).mul_left (realGaps x i)
  have hterm : Summable (fun k : ℤ => gapCompressionTerm x i k) := by
    simpa only [gapCompressionTerm_eq_resolvent_product_norm] using hs
  apply hterm.of_norm_bounded
  intro k
  by_cases hk : k ∉ I
  · simp only [ite_eq_left hk, Real.norm_eq_abs,
      abs_of_nonneg (gapCompressionTerm_nonneg (h.1 i).le), le_refl]
  · simp only [ite_eq_right hk, norm_zero]
    exact gapCompressionTerm_nonneg (h.1 i).le

/-- Principal drift limits also hold when all coordinates use one common label cutoff. -/
theorem RegularGaps.labelCenteredDrift_tendsto {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) (i : ℤ) :
    Tendsto (fun K : ℕ => ∑ j ∈ labelBlock K, (x i - x j)⁻¹) atTop (𝓝 (principalDrift x i)) := by
  have hshift : RegularGaps κ ρ p (realGaps (fun j => x j + (-x i))) := by
    simpa only [realGaps_add_const] using h
  obtain ⟨r, hr⟩ := hshift.exists_labelReciprocal_limit hκ hρ 0
  have hs : Tendsto (fun K : ℕ => ∑ j ∈ labelBlock K, (x i - x j)⁻¹) atTop (𝓝 (-r)) := by
    convert hr.neg using 1
    funext K
    simp only [labelReciprocal, zero_cutoff_reciprocal, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show x i - x j = -(x j + -x i) by ring, inv_neg]
  have hp : Tendsto (fun j => (x i - x j)⁻¹) atTop (𝓝 0) := by
    have ht := tendsto_atBot_add_const_left atTop (x i)
      (tendsto_neg_atTop_atBot.comp (h.tendsto_atTop hκ hρ))
    apply ht.inv_tendsto_atBot.congr'
    exact Eventually.of_forall fun j => by change (x i + -x j)⁻¹ = (x i - x j)⁻¹; rw [sub_eq_add_neg]
  have hm : Tendsto (fun j => (x i - x j)⁻¹) atBot (𝓝 0) := by
    have ht := tendsto_atTop_add_const_left atBot (x i)
      (tendsto_neg_atBot_atTop.comp (h.tendsto_atBot hκ hρ))
    apply ht.inv_tendsto_atTop.congr'
    exact Eventually.of_forall fun j => by change (x i + -x j)⁻¹ = (x i - x j)⁻¹; rw [sub_eq_add_neg]
  have hcenter := tendsto_centered_sums_of_tendsto_zero hp hm hs i
  have hfun : principalDriftPartial x i =
      (fun K : ℕ => ∑ j ∈ Finset.Icc (i - (K : ℤ)) (i + (K : ℤ)), (x i - x j)⁻¹) :=
    funext (principalDriftPartial_eq_sum x i)
  rw [← hfun] at hcenter
  have heq : principalDrift x i = -r := hcenter.limUnder_eq
  rwa [heq]

/-- The symmetric finite label blocks exhaust the integer label lattice. -/
theorem tendsto_labelBlock : Tendsto labelBlock atTop atTop := by
  change Tendsto (fun K : ℕ => Finset.Icc (-(K : ℤ)) (K : ℤ)) atTop atTop
  exact tendsto_Icc_neg

/-- Finite exterior sums are precisely the finite partial sums of the masked infinite series. -/
theorem exteriorGapCompression_eq_masked_sum (I J : Finset ℤ) (x : ℤ → ℝ) (i : ℤ) :
    exteriorGapCompression I J x i =
      ∑ k ∈ J, if k ∉ I then gapCompressionTerm x i k else 0 := by
  simp only [exteriorGapCompression, gapCompressionTerm, Finset.sdiff_eq_filter, Finset.sum_filter]

/-- Passing the finite exterior decomposition to the regular principal limit gives the
exact original infinite exterior-compression identity (8.15). -/
theorem RegularGaps.infiniteGapDrift_eq_internal_sub_exterior
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) {l u i : ℤ}
    (hi : i ∈ Finset.Icc l u) (hi1 : i + 1 ∈ Finset.Icc l u) :
    infiniteGapDrift x i = finiteGapDrift (Finset.Icc l u) x i -
      infiniteExteriorGapCompression (Finset.Icc l u) x i := by
  have hleft := (h.labelCenteredDrift_tendsto hκ hρ (i + 1)).sub
    (h.labelCenteredDrift_tendsto hκ hρ i)
  have hleft' : Tendsto (fun K => finiteGapDrift (labelBlock K) x i) atTop (𝓝 (infiniteGapDrift x i)) := by
    simpa only [finiteGapDrift, finiteDrift_eq_sum, infiniteGapDrift] using hleft
  have hs := h.summable_exteriorGapCompression hκ hρ (Finset.Icc l u) i
  have ht : Tendsto
      (fun J : Finset ℤ => ∑ k ∈ J, if k ∉ Finset.Icc l u then gapCompressionTerm x i k else 0)
      atTop (𝓝 (infiniteExteriorGapCompression (Finset.Icc l u) x i)) := hs.hasSum
  have hexterior := ht.comp tendsto_labelBlock
  simp only [← exteriorGapCompression_eq_masked_sum] at hexterior
  have hright := (tendsto_const_nhds (x := finiteGapDrift (Finset.Icc l u) x i)).sub hexterior
  have heq : ∀ᶠ K : ℕ in atTop, finiteGapDrift (labelBlock K) x i =
      finiteGapDrift (Finset.Icc l u) x i - exteriorGapCompression (Finset.Icc l u) (labelBlock K) x i := by
    filter_upwards [tendsto_labelBlock.eventually (eventually_ge_atTop (Finset.Icc l u))] with K hK
    exact finiteGapDrift_eq_internal_sub_exterior hK (h.strictMono.strictMonoOn _) hi hi1
  have hright' := hright.congr' (heq.mono fun K hK => hK.symm)
  exact tendsto_nhds_unique hleft' hright'

/-- Every fixed particle-distance difference is continuous along a regular gap path. -/
theorem continuous_particle_sub_of_regularGapPath {κ ρ p : ℝ} {x : Time → ℤ → ℝ}
    (h : RegularGapPath κ ρ p x) (i j : ℤ) : Continuous (fun t => x t i - x t j) := by
  convert (continuous_particle_difference_of_gaps h.2.1 i).sub
    (continuous_particle_difference_of_gaps h.2.1 j) using 1
  funext t
  change x t i - x t j = (x t i - x t 0) - (x t j - x t 0)
  ring

/-- The full infinite exterior series converges uniformly on each compact time horizon. -/
theorem RegularGapPath.exteriorCompression_tendstoUniformlyOn_Iic
    {κ ρ p : ℝ} {x : Time → ℤ → ℝ} (h : RegularGapPath κ ρ p x)
    (hκ : 0 < κ) (hρ : 0 < ρ) (I : Finset ℤ) (i : ℤ) (T : Time) :
    TendstoUniformlyOn
      (fun J : Finset ℤ => fun t => ∑ k ∈ J, if k ∉ I then gapCompressionTerm (x t) i k else 0)
      (fun t => infiniteExteriorGapCompression I (x t) i) atTop (Set.Iic T) := by
  have hcompact : IsCompact (Set.Iic T) := by
    have heq : Set.Icc (0 : Time) T = Set.Iic T := by
      ext t
      exact ⟨fun h => h.2, fun h => ⟨bot_le, h⟩⟩
    rw [← heq]
    exact isCompact_Icc
  obtain ⟨D, M, hc⟩ := h.2.2 T
  obtain ⟨A, hA⟩ := hcompact.exists_bound_of_continuousOn
    (continuous_particle_difference_of_gaps h.2.1 (i + 1)).continuousOn
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn
    (continuous_particle_difference_of_gaps h.2.1 i).continuousOn
  obtain ⟨G, hG⟩ := hcompact.exists_bound_of_continuousOn (h.2.1 i).continuousOn
  let C := |G| + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hgap : ∀ t ≤ T, realGaps (x t) i ≤ C := by
    intro t ht
    exact (le_abs_self _).trans ((hG t ht).trans (by dsimp only [C]; linarith [le_abs_self G]))
  have hA' : ∀ t ∈ Set.Iic T, ‖(x t 0 : ℂ) - (x t (i + 1) : ℂ)‖ ≤ A := by
    intro t ht
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] using hA t ht
  have hB' : ∀ t ∈ Set.Iic T, ‖(x t 0 : ℂ) - (x t i : ℂ)‖ ≤ B := by
    intro t ht
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] using hB t ht
  obtain ⟨u, hu, hb⟩ := resolvent_product_powers_summable_majorant hκ hρ
    (fun t ht j => h.1 t j) hc hA' hB' 1 1 (by norm_num)
  have hs := (hu.abs).mul_left C
  unfold infiniteExteriorGapCompression
  apply tendstoUniformlyOn_tsum_of_cofinite_eventually hs
  filter_upwards [hb] with k hk t ht
  by_cases hkI : k ∉ I
  · rw [ite_eq_left hkI, Real.norm_eq_abs, abs_of_nonneg (gapCompressionTerm_nonneg (h.1 t i).le),
      gapCompressionTerm_eq_resolvent_product_norm]
    have hk' : ‖resolvent (x t k) (x t (i + 1) : ℂ) * resolvent (x t k) (x t i : ℂ)‖ ≤ u k := by
      simpa only [pow_one] using hk t ht
    calc
      _ ≤ C * ‖resolvent (x t k) (x t (i + 1) : ℂ) * resolvent (x t k) (x t i : ℂ)‖ :=
        mul_le_mul_of_nonneg_right (hgap t ht) (norm_nonneg _)
      _ ≤ C * |u k| := mul_le_mul_of_nonneg_left (hk'.trans (le_abs_self _)) hC.le
  · rw [ite_eq_right hkI, norm_zero]
    positivity

/-- The exterior compression series is locally uniformly convergent in time. -/
theorem RegularGapPath.exteriorCompression_tendstoLocallyUniformly
    {κ ρ p : ℝ} {x : Time → ℤ → ℝ} (h : RegularGapPath κ ρ p x)
    (hκ : 0 < κ) (hρ : 0 < ρ) (I : Finset ℤ) (i : ℤ) :
    TendstoLocallyUniformly
      (fun J : Finset ℤ => fun t => ∑ k ∈ J, if k ∉ I then gapCompressionTerm (x t) i k else 0)
      (fun t => infiniteExteriorGapCompression I (x t) i) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨T, hT⟩ := hK.bddAbove
  exact (h.exteriorCompression_tendstoUniformlyOn_Iic hκ hρ I i T).mono hT

/-- Continuity of the exterior summand whenever its index is outside a core containing
both endpoints of the gap. -/
theorem continuous_gapCompressionTerm {κ ρ p : ℝ} {x : Time → ℤ → ℝ}
    (h : RegularGapPath κ ρ p x) {i k : ℤ} (hki : k ≠ i) (hki1 : k ≠ i + 1) :
    Continuous (fun t => gapCompressionTerm (x t) i k) := by
  have hd := ((continuous_particle_sub_of_regularGapPath h (i + 1) k).abs).mul
    ((continuous_particle_sub_of_regularGapPath h i k).abs)
  apply (h.2.1 i).div hd
  intro t
  have hmono : StrictMono (x t) := strictMono_int_of_lt_succ (fun j => sub_pos.mp (h.1 t j))
  exact mul_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr (hmono.injective.ne (Ne.symm hki1))))
    (abs_ne_zero.mpr (sub_ne_zero.mpr (hmono.injective.ne (Ne.symm hki))))

/-- The exact exterior series is continuous and hence integrable on every compact horizon. -/
theorem RegularGapPath.continuous_infiniteExteriorGapCompression
    {κ ρ p : ℝ} {x : Time → ℤ → ℝ} (h : RegularGapPath κ ρ p x)
    (hκ : 0 < κ) (hρ : 0 < ρ) {I : Finset ℤ} {i : ℤ} (hi : i ∈ I) (hi1 : i + 1 ∈ I) :
    Continuous (fun t => infiniteExteriorGapCompression I (x t) i) := by
  apply (h.exteriorCompression_tendstoLocallyUniformly hκ hρ I i).continuous
  apply Frequently.of_forall
  intro J
  apply continuous_finsetSum
  intro k hk
  by_cases hkI : k ∉ I
  · simp only [ite_eq_left hkI]
    exact continuous_gapCompressionTerm h (fun heq => hkI (heq.symm ▸ hi)) (fun heq => hkI (heq.symm ▸ hi1))
  · simp only [ite_eq_right hkI]
    exact continuous_const

theorem RegularGapPath.intervalIntegrable_infiniteExteriorGapCompression
    {κ ρ p : ℝ} {x : Time → ℤ → ℝ} (h : RegularGapPath κ ρ p x)
    (hκ : 0 < κ) (hρ : 0 < ρ) {I : Finset ℤ} {i : ℤ} (hi : i ∈ I) (hi1 : i + 1 ∈ I)
    (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ => infiniteExteriorGapCompression I (x r.toNNReal) i) volume a b :=
  ((h.continuous_infiniteExteriorGapCompression hκ hρ hi hi1).comp continuous_real_toNNReal).intervalIntegrable a b

/-- All label principal drifts, and therefore all adjacent drift differences, are continuous
along regular paths. -/
theorem RegularGapPath.continuous_principalDrift {κ ρ p : ℝ} {x : Time → ℤ → ℝ}
    (h : RegularGapPath κ ρ p x) (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ) (i : ℤ) :
    Continuous (fun t => principalDrift (x t) i) := by
  have hp (M : ℕ) : Continuous (fun t => principalDriftPartial (x t) i M) := by
    unfold principalDriftPartial
    apply continuous_finsetSum
    intro k hk
    exact (continuous_particle_sub_of_regularGapPath h i k).inv₀ (fun t => by
      have hmono : StrictMono (x t) := strictMono_int_of_lt_succ (fun j => sub_pos.mp (h.1 t j))
      exact sub_ne_zero.mpr (hmono.injective.ne (Ne.symm (Finset.ne_of_mem_erase hk))))
  exact (h.principalDriftPartial_tendstoLocallyUniformly hκ hκ₁ hρ i).continuous (Frequently.of_forall hp)

theorem RegularGapPath.continuous_infiniteGapDrift {κ ρ p : ℝ} {x : Time → ℤ → ℝ}
    (h : RegularGapPath κ ρ p x) (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ) (i : ℤ) :
    Continuous (fun t => infiniteGapDrift (x t) i) :=
  (h.continuous_principalDrift hκ hκ₁ hρ (i + 1)).sub (h.continuous_principalDrift hκ hκ₁ hρ i)

/-- A finite gap system dominates any same-noise internal system whose continuous drift is
at most the finite internal drift. The contact and Lipschitz steps are the checked finite
comparison helpers; the external force is not replaced by a comparison hypothesis. -/
theorem finite_gap_comparison_with_external_drift {l u : ℤ} (β : ℝ) (hβ : 0 ≤ β)
    (X Y : ℤ → Time → ℝ) (D : Time → ℤ → ℝ)
    (hXc : ∀ i ∈ Finset.Icc l u, Continuous (X i))
    (hXo : ∀ t, StrictMonoOn (fun i => X i t) (Set.Icc l u))
    (hYo : ∀ t, StrictMonoOn (fun i => Y i t) (Set.Icc l u))
    (hDc : ∀ j ∈ Finset.Ico l u, Continuous (fun t => D t j))
    (hdom : ∀ t j, j ∈ Finset.Ico l u → D t j ≤ finiteGapDrift (Finset.Icc l u) (fun i => Y i t) j)
    (T : Time) (ε L : ℝ) (hε : 0 < ε) (hL : 0 ≤ L)
    (hLip : ∀ q r : ℤ → ℝ, StrictMonoOn q (Set.Icc l u) → StrictMonoOn r (Set.Icc l u) →
      (∀ j ∈ Finset.Ico l u, ε ≤ realGaps q j) →
      (∀ j ∈ Finset.Ico l u, ε ≤ realGaps r j) → ∀ j ∈ Finset.Ico l u,
      |finiteGapDrift (Finset.Icc l u) q j - finiteGapDrift (Finset.Icc l u) r j| ≤
        L * ∑ k : Finset.Ico l u, |realGaps q k - realGaps r k|)
    (hXε : ∀ t ≤ T, ∀ j ∈ Finset.Ico l u, ε ≤ realGaps (fun i => X i t) j)
    (hzero : ∀ j ∈ Finset.Ico l u, realGaps (fun i => Y i 0) j ≤ realGaps (fun i => X i 0) j)
    (heq : ∀ j ∈ Finset.Ico l u, ∀ t : Time,
      realGaps (fun i => Y i t) j - realGaps (fun i => X i t) j =
        realGaps (fun i => Y i 0) j - realGaps (fun i => X i 0) j +
        β / 2 * ∫ r in (0 : ℝ)..(t : ℝ),
          D r.toNNReal j - finiteGapDrift (Finset.Icc l u) (fun i => X i r.toNNReal) j) :
    ∀ t ≤ T, ∀ j ∈ Finset.Ico l u, realGaps (fun i => Y i t) j ≤ realGaps (fun i => X i t) j := by
  let S := Finset.Ico l u
  let a := fun j => realGaps (fun i => Y i 0) j - realGaps (fun i => X i 0) j
  let v := fun (j : S) (r : ℝ) => D r.toNNReal j -
    finiteGapDrift (Finset.Icc l u) (fun i => X i r.toNNReal) j
  let d := fun (j : S) (r : ℝ) => a j + β / 2 * ∫ s in (0 : ℝ)..r, v j s
  let d' := fun (j : S) (r : ℝ) => β / 2 * v j r
  have hYoI (t) : StrictMonoOn (fun i => Y i t) (Set.Icc l u) := hYo t
  have hcont (A : Finset ℤ) (Z : ℤ → Time → ℝ)
      (hc : ∀ i ∈ A, Continuous (Z i)) (ho : ∀ t, StrictMonoOn (fun i => Z i t) (↑A : Set ℤ))
      (j : ℤ) (hj : j ∈ A) (hj1 : j + 1 ∈ A) : Continuous (fun r : ℝ => finiteGapDrift A (fun i => Z i r.toNNReal) j) := by
    exact (((continuous_finiteDrift A (fun t i => Z i t) hc
      (fun t i k hi hk hik => ho t hi hk hik) hj1).sub
      (continuous_finiteDrift A (fun t i => Z i t) hc
        (fun t i k hi hk hik => ho t hi hk hik) hj)).comp continuous_real_toNNReal)
  have hv (j : S) : Continuous (v j) := by
    have hj0 : (j : ℤ) ∈ Finset.Icc l u := by have := j.property; simp only [S, Finset.mem_Ico] at this; simp only [Finset.mem_Icc]; omega
    have hj1 : (j : ℤ) + 1 ∈ Finset.Icc l u := by have := j.property; simp only [S, Finset.mem_Ico] at this; simp only [Finset.mem_Icc]; omega
    exact ((hDc j j.property).comp continuous_real_toNNReal).sub
      (hcont (Finset.Icc l u) X hXc (by simpa using hXo) j hj0 hj1)
  have hd (j : S) (r : ℝ) : HasDerivAt (d j) (d' j r) r := by
    convert! ((intervalIntegral.integral_hasDerivAt_right ((hv j).intervalIntegrable _ _)
      (hv j).aestronglyMeasurable.stronglyMeasurableAtFilter (hv j).continuousAt).const_mul (β / 2)).const_add (a j) using 1
  have hdiff (j : S) (r : ℝ) (hr : 0 ≤ r) :
      d j r = realGaps (fun i => Y i r.toNNReal) j - realGaps (fun i => X i r.toNNReal) j := by
    have h := heq j j.property r.toNNReal
    simpa only [Real.coe_toNNReal r hr] using h.symm
  have hbound (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (T : ℝ)) (j : S) (hj : 0 < d j r) :
      d' j r ≤ (β / 2 * L) * ∑ k : S, max (d k r) 0 := by
    have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have hj0 : (j : ℤ) ∈ Finset.Icc l u := by have := j.property; simp only [S, Finset.mem_Ico] at this; simp only [Finset.mem_Icc]; omega
    have hj1 : (j : ℤ) + 1 ∈ Finset.Icc l u := by have := j.property; simp only [S, Finset.mem_Ico] at this; simp only [Finset.mem_Icc]; omega
    have hex : D r.toNNReal j ≤ finiteGapDrift (Finset.Icc l u) (fun i => Y i r.toNNReal) j :=
      hdom r.toNNReal j j.property
    have hb := finiteGapDrift_one_sided_of_lipschitz ε L hε hLip (hXo r.toNNReal) (hYoI r.toNNReal)
      (hXε r.toNNReal hrT) j.property
      (by rw [hdiff j r hr.1] at hj; linarith)
    have hsum : (∑ k : S, max (d k r) 0) =
        ∑ k : Finset.Ico l u, max (realGaps (fun i => Y i r.toNNReal) k - realGaps (fun i => X i r.toNNReal) k) 0 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hdiff k r hr.1]
    rw [hsum]
    change β / 2 * _ ≤ _
    calc
      _ ≤ β / 2 * (L * ∑ k : Finset.Ico l u,
          max (realGaps (fun i => Y i r.toNNReal) k - realGaps (fun i => X i r.toNNReal) k) 0) :=
        mul_le_mul_of_nonneg_left ((sub_le_sub_right hex _).trans hb) (by positivity)
      _ = _ := by ring
  have hcmp := finite_comparison_of_one_sided_bound d d' hd (β / 2 * L) T
    (by positivity) T.coe_nonneg (fun j => by simpa [d, a] using hzero j j.property) hbound
  intro t ht j hj
  have h := hcmp t ⟨t.coe_nonneg, by exact_mod_cast ht⟩ ⟨j, hj⟩
  rw [hdiff ⟨j, hj⟩ t t.coe_nonneg] at h
  simpa only [Real.toNNReal_coe, sub_nonpos] using h


/-- Deterministic mixed finite/regular comparison in Lemma 8.14(ii). Regularity discharges
summability, drift continuity, and the exact exterior-force inequality. -/
theorem finite_regular_gap_paths_comparison {l u : ℤ} {κ ρ p : ℝ}
    (β : ℝ) (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ)
    (X Y : ℤ → Time → ℝ)
    (hXc : ∀ i ∈ Finset.Icc l u, Continuous (X i))
    (hXo : ∀ t, StrictMonoOn (fun i => X i t) (Set.Icc l u))
    (hYreg : RegularGapPath κ ρ p (fun t i => Y i t))
    (hzero : ∀ j ∈ Finset.Ico l u, realGaps (fun i => Y i 0) j ≤ realGaps (fun i => X i 0) j)
    (heq : ∀ j ∈ Finset.Ico l u, ∀ t : Time,
      realGaps (fun i => Y i t) j - realGaps (fun i => X i t) j =
        realGaps (fun i => Y i 0) j - realGaps (fun i => X i 0) j +
        β / 2 * ∫ r in (0 : ℝ)..(t : ℝ),
          infiniteGapDrift (fun i => Y i r.toNNReal) j -
            finiteGapDrift (Finset.Icc l u) (fun i => X i r.toNNReal) j) :
    ∀ t : Time, ∀ j ∈ Finset.Ico l u,
      realGaps (fun i => Y i t) j ≤ realGaps (fun i => X i t) j := by
  intro T j hj
  have hi0 (i : Finset.Ico l u) : (i : ℤ) ∈ Finset.Icc l u := by
    have := i.property
    simp only [Finset.mem_Ico] at this
    simp only [Finset.mem_Icc]
    omega
  have hi1 (i : Finset.Ico l u) : (i : ℤ) + 1 ∈ Finset.Icc l u := by
    have := i.property
    simp only [Finset.mem_Ico] at this
    simp only [Finset.mem_Icc]
    omega
  obtain ⟨ε, hε, hεX⟩ := exists_uniform_positive_lower_bound
    (fun i : Finset.Ico l u => fun t => realGaps (fun k => X k t) i)
    (fun i => (hXc (i + 1) (hi1 i)).sub (hXc i (hi0 i)))
    (fun i t => sub_pos.mpr (hXo t (Finset.mem_Icc.mp (hi0 i))
      (Finset.mem_Icc.mp (hi1 i)) (by omega))) T
  let L := 2 * ((Finset.Icc l u).card : ℝ) / ε ^ 2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hYo (t : Time) : StrictMonoOn (fun i => Y i t) (Set.Icc l u) :=
    (strictMono_int_of_lt_succ (fun j => sub_pos.mp (hYreg.1 t j))).strictMonoOn _
  have hdom (t : Time) (i : ℤ) (hi : i ∈ Finset.Ico l u) :
      infiniteGapDrift (fun k => Y k t) i ≤ finiteGapDrift (Finset.Icc l u) (fun k => Y k t) i := by
    obtain ⟨D, M, hc⟩ := hYreg.2.2 t
    have hreg : RegularGaps κ ρ p (realGaps (fun k => Y k t)) := ⟨hYreg.1 t, D, M, hc t le_rfl⟩
    have hi' : i ∈ Finset.Icc l u := by simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Icc]; omega
    have hi1' : i + 1 ∈ Finset.Icc l u := by simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Icc]; omega
    rw [hreg.infiniteGapDrift_eq_internal_sub_exterior hκ hρ hi' hi1']
    exact sub_le_self _ (infiniteExteriorGapCompression_nonneg (hYreg.1 t i).le)
  exact finite_gap_comparison_with_external_drift β hβ X Y
    (fun t i => infiniteGapDrift (fun k => Y k t) i) hXc hXo hYo
    (fun i hi => hYreg.continuous_infiniteGapDrift hκ hκ₁ hρ i) hdom T ε L hε hL
    (fun q r _ _ hq hr i hi => finiteGapDrift_lipschitz_gap_l1 q r ε hε hq hr hi)
    (fun t ht i hi => hεX ⟨i, hi⟩ t ht) hzero heq T le_rfl j hj

/-- Subtracting adjacent original regular Dyson equations cancels the common drift shift
exactly and retains the same gap Brownian motion. -/
theorem RegularDysonSolution.ae_adjacent_gap_equation
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B Y : Particles Ω} {β κ ρ p γ : ℝ} {b : ℤ → ℝ}
    (hY : RegularDysonSolution P F B β κ ρ p γ b Y) :
    ∀ᵐ ω ∂P, ∀ i : ℤ, ∀ T : Time,
      IntervalIntegrable (fun r : ℝ => infiniteGapDrift (fun j => Y j r.toNNReal ω) i)
        volume 0 (T : ℝ) ∧
      realGaps (fun j => Y j T ω) i = realGaps b i + (B (i + 1) T ω - B i T ω) +
        β / 2 * ∫ r in (0 : ℝ)..(T : ℝ), infiniteGapDrift (fun j => Y j r.toNNReal ω) i := by
  filter_upwards [hY.2] with ω hω
  obtain ⟨hcont, hreg, hpv, heq⟩ := hω
  intro i T
  have h0 := heq i T
  have h1 := heq (i + 1) T
  have hfun :
      (fun r : ℝ => (principalDrift (fun j => Y j r.toNNReal ω) (i + 1) - γ) -
        (principalDrift (fun j => Y j r.toNNReal ω) i - γ)) =
      (fun r : ℝ => infiniteGapDrift (fun j => Y j r.toNNReal ω) i) := by
    funext r
    dsimp only [infiniteGapDrift]
    ring
  have hint : IntervalIntegrable
      (fun r : ℝ => infiniteGapDrift (fun j => Y j r.toNNReal ω) i) volume 0 (T : ℝ) := by
    rw [← hfun]
    exact h1.1.sub h0.1
  refine ⟨hint, ?_⟩
  have hInt :
      (∫ r in (0 : ℝ)..(T : ℝ), infiniteGapDrift (fun j => Y j r.toNNReal ω) i) =
      (∫ r in (0 : ℝ)..(T : ℝ), principalDrift (fun j => Y j r.toNNReal ω) (i + 1) - γ) -
      (∫ r in (0 : ℝ)..(T : ℝ), principalDrift (fun j => Y j r.toNNReal ω) i - γ) := by
    rw [← hfun, intervalIntegral.integral_sub h1.1 h0.1]
  change Y (i + 1) T ω - Y i T ω = b (i + 1) - b i + _ + _
  rw [hInt, h1.2, h0.2]
  ring

/-- Assiotis–Li, Lemma 8.14(ii), `J=ℤ`: a supplied regular shifted or unshifted system
has smaller internal gaps than the same-noise finite system from larger initial gaps.
The comparison is simultaneous for all real times and all internal labels. -/
theorem FiniteDysonSolution.gap_comparison_regular
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F G : Filtration Time m} {B X Y : Particles Ω}
    {β κ ρ p γ : ℝ} {l u : ℤ} {a b : ℤ → ℝ}
    (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ)
    (hstart : ∀ j ∈ Finset.Ico l u, realGaps b j ≤ realGaps a j)
    (hX : FiniteDysonSolution P F B β (Finset.Icc l u) a X)
    (hY : RegularDysonSolution P G B β κ ρ p γ b Y) :
    ∀ᵐ ω ∂P, ∀ t : Time, ∀ j ∈ Finset.Ico l u,
      realGaps (fun i => Y i t ω) j ≤ realGaps (fun i => X i t ω) j := by
  filter_upwards [hX.2, hY.2, hX.ae_adjacent_gap_equation, hY.ae_adjacent_gap_equation]
    with ω hx hy hxe hye
  have hi0 {j : ℤ} (hj : j ∈ Finset.Ico l u) : j ∈ Finset.Icc l u := by
    simp only [Finset.mem_Ico] at hj
    simp only [Finset.mem_Icc]
    omega
  have hi1 {j : ℤ} (hj : j ∈ Finset.Ico l u) : j + 1 ∈ Finset.Icc l u := by
    simp only [Finset.mem_Ico] at hj
    simp only [Finset.mem_Icc]
    omega
  have hzero (j : ℤ) (hj : j ∈ Finset.Ico l u) :
      realGaps (fun i => Y i 0 ω) j - realGaps (fun i => X i 0 ω) j = realGaps b j - realGaps a j := by
    have heX := (hxe j (hi0 hj) (hi1 hj) 0).2
    have heY := (hye j 0).2
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, add_zero] at heX heY
    linarith
  apply finite_regular_gap_paths_comparison β hβ hκ hκ₁ hρ
    (fun i t => X i t ω) (fun i t => Y i t ω) hx.1
    (fun t i hi j hj hij => hx.2.1 t i j (Finset.mem_Icc.mpr hi) (Finset.mem_Icc.mpr hj) hij)
    hy.2.1
  · intro j hj
    have h := hzero j hj
    linarith [hstart j hj]
  · intro j hj t
    have heX := hxe j (hi0 hj) (hi1 hj) t
    have heY := hye j t
    rw [intervalIntegral.integral_sub heY.1 heX.1, hzero j hj, heY.2, heX.2]
    ring

end
end InfiniteDyson
