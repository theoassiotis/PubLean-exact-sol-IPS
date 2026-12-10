module

public import InfiniteDyson.RegularStieltjesSeries
public import InfiniteDyson.StieltjesAnalyticLimit

/-! The regular Stieltjes divided difference and the two covariance densities,
including coincident spectral arguments and reflection in (8.76)–(8.77). -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators Topology NNReal

namespace InfiniteDyson

noncomputable section

theorem tendsto_labelBlock_atTop : Tendsto labelBlock atTop atTop := by
  apply tendsto_atTop.mpr
  intro I
  change ∀ᶠ N : ℕ in atTop, ∀ i ∈ I, i ∈ labelBlock N
  apply (eventually_all_finset I).mpr
  intro i _
  filter_upwards [eventually_ge_atTop i.natAbs] with N hN
  have hcast : (i.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  rw [Int.natCast_natAbs] at hcast
  simpa only [labelBlock, Finset.mem_Icc] using abs_le.mp hcast

theorem tendsto_sum_labelBlock {f : ℤ → ℂ} (hf : Summable f) :
    Tendsto (fun N => ∑ i ∈ labelBlock N, f i) atTop (𝓝 (∑' i, f i)) :=
  hf.hasSum.comp tendsto_labelBlock_atTop

theorem real_sub_ne_zero_of_im_ne_zero (x : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (x : ℂ) - z ≠ 0 := by
  intro h
  have hi := congrArg Complex.im (sub_eq_zero.mp h)
  exact hz (by simpa only [Complex.ofReal_im] using hi.symm)

theorem isOpen_nonrealSpectral : IsOpen {z : ℂ | z.im ≠ 0} :=
  (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl

/-- Paired convergence is locally uniform on every open spectral set. -/
theorem RegularGaps.stieltjesPartial_tendstoLocallyUniformlyOn
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) (U : Set ℂ) (hU : IsOpen U) :
    TendstoLocallyUniformlyOn (fun N z => stieltjesPartial x N z)
      (stieltjes x) atTop U := by
  obtain ⟨hx, D, M, hc⟩ := h
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K _ hK
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    ((continuous_const : Continuous (fun _ : ℂ => (x 0 : ℂ))).sub continuous_id).continuousOn
  exact stieltjesPartial_tendstoUniformlyOn_of_gapControls hκ hρ
    (x := fun _ : ℂ => x) (z := id) (fun _ _ => hx) (fun _ _ => hc) hA

/-- The symmetric transform has the absolute square-resolvent derivative. -/
theorem RegularGaps.deriv_stieltjes
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) {z : ℂ} (hz : z.im ≠ 0) :
    deriv (stieltjes x) z = ∑' i : ℤ, resolvent (x i) z ^ 2 := by
  have hc := h.stieltjesPartial_tendstoLocallyUniformlyOn hκ hρ _ isOpen_nonrealSpectral
  have hd : ∀ᶠ N : ℕ in atTop,
      DifferentiableOn ℂ (stieltjesPartial x N) {z : ℂ | z.im ≠ 0} := by
    apply Eventually.of_forall
    intro N v hv
    exact (hasDerivAt_finiteStieltjes (labelBlock N) x
      (fun i _ => real_sub_ne_zero_of_im_ne_zero (x i) hv)).differentiableAt.differentiableWithinAt
  have ht := (hc.deriv hd isOpen_nonrealSpectral).tendsto_at hz
  have he (N : ℕ) : deriv (stieltjesPartial x N) z =
      ∑ i ∈ labelBlock N, resolvent (x i) z ^ 2 :=
    deriv_finiteStieltjes (labelBlock N) x
      (fun i _ => real_sub_ne_zero_of_im_ne_zero (x i) hz)
  have ht' : Tendsto (fun N => ∑ i ∈ labelBlock N, resolvent (x i) z ^ 2)
      atTop (𝓝 (deriv (stieltjes x) z)) :=
    ht.congr' (Eventually.of_forall he)
  have hs : Summable (fun i : ℤ => resolvent (x i) z ^ 2) := by
    simpa only [pow_zero, mul_one] using
      (h.summable_norm_resolvent_product_powers hκ hρ z z 2 0 (by norm_num)).of_norm
  exact tendsto_nhds_unique ht' (tendsto_sum_labelBlock hs)

/-- The regular divided difference is the absolute product series, also on its diagonal. -/
theorem RegularGaps.dividedDifference_stieltjes
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    dividedDifference (stieltjes x) z w =
      ∑' i : ℤ, resolvent (x i) z * resolvent (x i) w := by
  by_cases hzw : z = w
  · subst w
    simpa only [dividedDifference, ite_true, pow_two] using h.deriv_stieltjes hκ hρ hz
  · simp only [dividedDifference, ite_eq_right hzw]
    have ht := ((h.stieltjesPartial_tendsto hκ hρ z).sub
      (h.stieltjesPartial_tendsto hκ hρ w)).div_const (z - w)
    have he (N : ℕ) :
        (stieltjesPartial x N z - stieltjesPartial x N w) / (z - w) =
          ∑ i ∈ labelBlock N, resolvent (x i) z * resolvent (x i) w := by
      simpa only [dividedDifference, ite_eq_right hzw, finiteStieltjes, stieltjesPartial] using
        dividedDifference_finiteStieltjes (labelBlock N) x
          (fun i _ => real_sub_ne_zero_of_im_ne_zero (x i) hz)
          (fun i _ => real_sub_ne_zero_of_im_ne_zero (x i) hw)
    exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall he))
      (tendsto_sum_labelBlock (h.summable_norm_resolvent_product hκ hρ z w).of_norm)

theorem RegularGaps.stieltjes_star
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) (z : ℂ) :
    star (stieltjes x (star z)) = stieltjes x z := by
  have ht := (continuous_star.tendsto (stieltjes x (star z))).comp
    (h.stieltjesPartial_tendsto hκ hρ (star z))
  have he (N : ℕ) : star (stieltjesPartial x N (star z)) = stieltjesPartial x N z := by
    simp [stieltjesPartial, resolvent]
  exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall he))
    (h.stieltjesPartial_tendsto hκ hρ z)

theorem RegularGaps.reflected_stieltjes
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) : reflected (stieltjes x) = stieltjes x := by
  funext z
  by_cases hz : z.im < 0
  · simpa only [reflected, ite_eq_left hz] using h.stieltjes_star hκ hρ z
  · simp only [reflected, ite_eq_right hz]

/-- Absolute product-resolvent sums converge locally uniformly in a spectral
variable, including when the fixed other argument is in the lower half-plane. -/
theorem RegularGaps.product_powers_tendstoLocallyUniformlyOn_left
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) (w : ℂ) (r l : ℕ) (hrl : 2 ≤ r + l)
    (U : Set ℂ) (hU : IsOpen U) :
    TendstoLocallyUniformlyOn
      (fun I : Finset ℤ => fun z => ∑ i ∈ I, resolvent (x i) z ^ r * resolvent (x i) w ^ l)
      (fun z => ∑' i : ℤ, resolvent (x i) z ^ r * resolvent (x i) w ^ l) atTop U := by
  obtain ⟨hx, D, M, hc⟩ := h
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K _ hK
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    ((continuous_const : Continuous (fun _ : ℂ => (x 0 : ℂ))).sub continuous_id).continuousOn
  exact resolvent_product_powers_tendstoUniformlyOn_tsum_of_gapControls hκ hρ
    (x := fun _ : ℂ => x) (z := id) (w := fun _ => w)
    (fun _ _ => hx) (fun _ _ => hc) hA (B := ‖(x 0 : ℂ) - w‖)
    (fun _ _ => le_rfl) r l hrl

/-- Differentiation of the absolutely convergent product series in its first
argument; the finite derivative limits are controlled by the same tail bounds. -/
theorem RegularGaps.deriv_tsum_resolvent_mul_powers
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) (w : ℂ) (l : ℕ) (hl : 1 ≤ l)
    {z : ℂ} (hz : z.im ≠ 0) :
    deriv (fun v => ∑' i : ℤ, resolvent (x i) v * resolvent (x i) w ^ l) z =
      ∑' i : ℤ, resolvent (x i) z ^ 2 * resolvent (x i) w ^ l := by
  have hc : TendstoLocallyUniformlyOn
      (fun I : Finset ℤ => fun v => ∑ i ∈ I, resolvent (x i) v * resolvent (x i) w ^ l)
      (fun v => ∑' i : ℤ, resolvent (x i) v * resolvent (x i) w ^ l)
      atTop {v : ℂ | v.im ≠ 0} := by
    simpa only [pow_one] using h.product_powers_tendstoLocallyUniformlyOn_left hκ hρ
      w 1 l (by omega) _ isOpen_nonrealSpectral
  have hD (I : Finset ℤ) {v : ℂ} (hv : v.im ≠ 0) :
      HasDerivAt (fun u => ∑ i ∈ I, resolvent (x i) u * resolvent (x i) w ^ l)
        (∑ i ∈ I, resolvent (x i) v ^ 2 * resolvent (x i) w ^ l) v := by
    convert! (HasDerivAt.fun_sum (u := I) fun i _ =>
      (hasDerivAt_resolvent (x i) (real_sub_ne_zero_of_im_ne_zero (x i) hv)).mul_const
        (resolvent (x i) w ^ l)) using 1
  have hd := hc.deriv (Eventually.of_forall fun I v hv =>
    (hD I hv).differentiableAt.differentiableWithinAt) isOpen_nonrealSpectral
  have ht : Tendsto
      (fun I : Finset ℤ => ∑ i ∈ I, resolvent (x i) z ^ 2 * resolvent (x i) w ^ l)
      atTop (𝓝 (deriv (fun v => ∑' i : ℤ, resolvent (x i) v * resolvent (x i) w ^ l) z)) :=
    (hd.tendsto_at hz).congr' (Eventually.of_forall fun I => (hD I hz).deriv)
  exact tendsto_nhds_unique ht
    (h.summable_norm_resolvent_product_powers hκ hρ z w 2 l (by omega)).of_norm.hasSum

theorem RegularGaps.deriv_tsum_resolvent_product_right
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) (z : ℂ) {w : ℂ} (hw : w.im ≠ 0) :
    deriv (fun v => ∑' i : ℤ, resolvent (x i) z * resolvent (x i) v) w =
      ∑' i : ℤ, resolvent (x i) z * resolvent (x i) w ^ 2 := by
  have he : (fun v => ∑' i : ℤ, resolvent (x i) z * resolvent (x i) v) =
      (fun v => ∑' i : ℤ, resolvent (x i) v * resolvent (x i) z ^ 1) := by
    funext v
    apply tsum_congr
    intro i
    simp only [pow_one, mul_comm]
  rw [he, h.deriv_tsum_resolvent_mul_powers hκ hρ z 1 le_rfl hw]
  apply tsum_congr
  intro i
  simp only [pow_one, mul_comm]

theorem RegularGaps.deriv_dividedDifference_stieltjes_right
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    deriv (dividedDifference (stieltjes x) z) w =
      ∑' i : ℤ, resolvent (x i) z * resolvent (x i) w ^ 2 := by
  have he : dividedDifference (stieltjes x) z =ᶠ[𝓝 w]
      (fun v => ∑' i : ℤ, resolvent (x i) z * resolvent (x i) v) := by
    filter_upwards [isOpen_nonrealSpectral.mem_nhds hw] with v hv
    exact h.dividedDifference_stieltjes hκ hρ hz hv
  rw [he.deriv_eq]
  exact h.deriv_tsum_resolvent_product_right hκ hρ z hw

/-- Exact covariance-density identity (8.76)–(8.77), valid on and off the diagonal
and with either spectral argument in either open half-plane. -/
theorem RegularGaps.covarianceDensity_stieltjes
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    covarianceDensity (stieltjes x) z w =
      ∑' i : ℤ, resolvent (x i) z ^ 2 * resolvent (x i) w ^ 2 := by
  rw [covarianceDensity, h.reflected_stieltjes hκ hρ]
  have he : (fun v => deriv (dividedDifference (stieltjes x) v) w) =ᶠ[𝓝 z]
      (fun v => ∑' i : ℤ, resolvent (x i) v * resolvent (x i) w ^ 2) := by
    filter_upwards [isOpen_nonrealSpectral.mem_nhds hz] with v hv
    exact h.deriv_dividedDifference_stieltjes_right hκ hρ hv hw
  rw [he.deriv_eq]
  exact h.deriv_tsum_resolvent_mul_powers hκ hρ w 2 (by norm_num) hz

/-- The bilinear source bracket density. -/
theorem RegularGaps.covarianceDensity_stieltjes_upper
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) {z w : ℂ}
    (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    covarianceDensity (stieltjes x) z w =
      ∑' i : ℤ, resolvent (x i) z ^ 2 * resolvent (x i) w ^ 2 :=
  h.covarianceDensity_stieltjes hκ hρ (ne_of_gt hz) (ne_of_gt hw)

/-- The Hermitian source bracket density, with its exact reflected argument. -/
theorem RegularGaps.covarianceDensity_stieltjes_reflected
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) {z w : ℂ}
    (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    covarianceDensity (stieltjes x) z (star w) =
      ∑' i : ℤ, resolvent (x i) z ^ 2 * resolvent (x i) (star w) ^ 2 := by
  apply h.covarianceDensity_stieltjes hκ hρ (ne_of_gt hz)
  simpa only [Complex.star_def, Complex.conj_im, neg_ne_zero] using ne_of_gt hw

/-- Gap continuity together with one anchor gives continuity of every labelled particle. -/
theorem RegularGapPath.continuous_particle {κ ρ p : ℝ} {x : Time → ℤ → ℝ}
    (h : RegularGapPath κ ρ p x) (hanchor : Continuous (fun t => x t 0)) (i : ℤ) :
    Continuous (fun t => x t i) := by
  by_cases hi : 0 ≤ i
  · have hs : Continuous (fun t => ∑ j ∈ Finset.Ico 0 i, realGaps (x t) j) :=
      continuous_finsetSum _ fun j _ => h.2.1 j
    apply (hanchor.add hs).congr
    intro t
    dsimp only [Pi.add_apply]
    have he := sum_realGaps_Ico (x t) hi
    linarith
  · have hs : Continuous (fun t => ∑ j ∈ Finset.Ico i 0, realGaps (x t) j) :=
      continuous_finsetSum _ fun j _ => h.2.1 j
    apply (hanchor.sub hs).congr
    intro t
    dsimp only [Pi.sub_apply]
    have he := sum_realGaps_Ico (x t) (le_of_not_ge hi)
    linarith

theorem RegularGapPath.regularGaps_at {κ ρ p : ℝ} {x : Time → ℤ → ℝ}
    (h : RegularGapPath κ ρ p x) (t : Time) : RegularGaps κ ρ p (realGaps (x t)) := by
  obtain ⟨D, M, hc⟩ := h.2.2 t
  exact ⟨h.1 t, D, M, hc t le_rfl⟩

/-- Joint continuity of the regular covariance density, including continuous
reflection in the second spectral argument. -/
theorem RegularGapPath.continuousOn_covarianceDensity_stieltjes_comp
    {κ ρ p : ℝ} {x : Time → ℤ → ℝ} (h : RegularGapPath κ ρ p x)
    (hanchor : Continuous (fun t => x t 0)) (hκ : 0 < κ) (hρ : 0 < ρ)
    (σ : ℂ → ℂ) (hσ : Continuous σ)
    (hσn : ∀ w ∈ upperHalfPlane, (σ w).im ≠ 0) :
    ContinuousOn (fun q : Time × (ℂ × ℂ) =>
      covarianceDensity (stieltjes (x q.1)) q.2.1 (σ q.2.2))
      (Set.univ ×ˢ (upperHalfPlane ×ˢ upperHalfPlane)) := by
  have hc := h.resolvent_product_powers_tendstoLocallyUniformlyOn hanchor hκ hρ
    σ hσ 2 2 (by norm_num)
  have hfinite (I : Finset ℤ) : ContinuousOn
      (fun q : Time × (ℂ × ℂ) =>
        ∑ i ∈ I, resolvent (x q.1 i) q.2.1 ^ 2 * resolvent (x q.1 i) (σ q.2.2) ^ 2)
      (Set.univ ×ˢ (upperHalfPlane ×ˢ upperHalfPlane)) := by
    apply continuousOn_finsetSum
    intro i _
    have hp : Continuous (fun q : Time × (ℂ × ℂ) => (x q.1 i : ℂ)) :=
      Complex.continuous_ofReal.comp ((h.continuous_particle hanchor i).comp continuous_fst)
    have hz : ContinuousOn (fun q : Time × (ℂ × ℂ) => resolvent (x q.1 i) q.2.1)
        (Set.univ ×ˢ (upperHalfPlane ×ˢ upperHalfPlane)) :=
      (hp.sub (continuous_fst.comp continuous_snd)).continuousOn.inv₀
        (fun q hq => real_sub_ne_zero_of_mem_upperHalfPlane (x q.1 i) hq.2.1)
    have hw : ContinuousOn (fun q : Time × (ℂ × ℂ) => resolvent (x q.1 i) (σ q.2.2))
        (Set.univ ×ˢ (upperHalfPlane ×ˢ upperHalfPlane)) :=
      (hp.sub (hσ.comp (continuous_snd.comp continuous_snd))).continuousOn.inv₀
        (fun q hq => real_sub_ne_zero_of_im_ne_zero (x q.1 i) (hσn q.2.2 hq.2.2))
    exact (hz.pow 2).mul (hw.pow 2)
  apply (hc.continuousOn (Eventually.of_forall hfinite).frequently).congr
  intro q hq
  exact (h.regularGaps_at q.1).covarianceDensity_stieltjes hκ hρ
    (ne_of_gt hq.2.1) (hσn q.2.2 hq.2.2)

theorem continuous_timeSlice_pair_of_continuousOn
    {f : Time → (ℂ × ℂ) → ℂ}
    (hf : ContinuousOn (fun q : Time × (ℂ × ℂ) => f q.1 q.2)
      (Set.univ ×ˢ (upperHalfPlane ×ˢ upperHalfPlane)))
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    Continuous (fun t => f t (z, w)) := by
  apply continuousOn_univ.mp
  exact hf.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun t _ => ⟨mem_univ t, hz, hw⟩)

theorem RegularGapPath.continuous_covarianceDensity_stieltjes_comp
    {κ ρ p : ℝ} {x : Time → ℤ → ℝ} (h : RegularGapPath κ ρ p x)
    (hanchor : Continuous (fun t => x t 0)) (hκ : 0 < κ) (hρ : 0 < ρ)
    (σ : ℂ → ℂ) (hσ : Continuous σ)
    (hσn : ∀ w ∈ upperHalfPlane, (σ w).im ≠ 0)
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    Continuous (fun t => covarianceDensity (stieltjes (x t)) z (σ w)) :=
  continuous_timeSlice_pair_of_continuousOn
    (f := fun t q => covarianceDensity (stieltjes (x t)) q.1 (σ q.2))
    (h.continuousOn_covarianceDensity_stieltjes_comp hanchor hκ hρ σ hσ hσn) hz hw

/-- The ordinary-time integrability required by the bilinear and Hermitian
bracket definitions, on every finite real interval. -/
theorem RegularGapPath.intervalIntegrable_covarianceDensity_stieltjes
    {κ ρ p : ℝ} {x : Time → ℤ → ℝ} (h : RegularGapPath κ ρ p x)
    (hanchor : Continuous (fun t => x t 0)) (hκ : 0 < κ) (hρ : 0 < ρ)
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) (a b : ℝ) :
    IntervalIntegrable (fun r => covarianceDensity (stieltjes (x r.toNNReal)) z w) volume a b ∧
      IntervalIntegrable (fun r => covarianceDensity (stieltjes (x r.toNNReal)) z (star w)) volume a b := by
  have hi := h.continuous_covarianceDensity_stieltjes_comp hanchor hκ hρ id continuous_id
    (fun v hv => ne_of_gt hv) hz hw
  have hs := h.continuous_covarianceDensity_stieltjes_comp hanchor hκ hρ star continuous_star
    (fun v hv => by
      simpa only [Complex.star_def, Complex.conj_im, neg_ne_zero] using ne_of_gt hv) hz hw
  exact ⟨(hi.comp continuous_real_toNNReal).intervalIntegrable a b,
    (hs.comp continuous_real_toNNReal).intervalIntegrable a b⟩

end
end InfiniteDyson
