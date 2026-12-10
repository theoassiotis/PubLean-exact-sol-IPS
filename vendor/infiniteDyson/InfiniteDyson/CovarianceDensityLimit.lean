module

public import InfiniteDyson.RegularStieltjesCovariance
public import InfiniteDyson.FiniteStieltjesBrackets
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! Finite-to-regular covariance-density limits for Proposition 8.24. The
diagonal uses the third spectral derivative, and distinct arguments use the
exact Cauchy divided-difference expression. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

def thirdSpectralDerivative (f : ℂ → ℂ) : ℂ → ℂ := deriv (deriv (deriv f))

theorem covarianceDensity_finiteStieltjes_offDiagonal
    (I : Finset ℤ) (x : ℤ → ℝ) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) (hzw : z ≠ w) :
    covarianceDensity (finiteStieltjes I x) z w =
      (deriv (finiteStieltjes I x) z + deriv (finiteStieltjes I x) w) / (z - w) ^ 2 -
        2 * (finiteStieltjes I x z - finiteStieltjes I x w) / (z - w) ^ 3 := by
  have hnz i (_ : i ∈ I) := real_sub_ne_zero_of_im_ne_zero (x i) hz
  have hnw i (_ : i ∈ I) := real_sub_ne_zero_of_im_ne_zero (x i) hw
  rw [covarianceDensity_finiteStieltjes I x hnz hnw,
    deriv_finiteStieltjes I x hnz, deriv_finiteStieltjes I x hnw]
  have ht (i : ℤ) (hi : i ∈ I) :
      resolvent (x i) z ^ 2 * resolvent (x i) w ^ 2 =
        (resolvent (x i) z ^ 2 + resolvent (x i) w ^ 2) / (z - w) ^ 2 -
          2 * (resolvent (x i) z - resolvent (x i) w) / (z - w) ^ 3 := by
    dsimp only [resolvent]
    field_simp [hnz i hi, hnw i hi, sub_ne_zero.mpr hzw]
    ring
  have hs := Finset.sum_congr rfl (fun i hi => ht i hi)
  simpa only [finiteStieltjes, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, Finset.sum_add_distrib] using hs

theorem covarianceDensity_finiteStieltjes_eq_thirdDerivative
    (I : Finset ℤ) (x : ℤ → ℝ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    covarianceDensity (finiteStieltjes I x) z z =
      thirdSpectralDerivative (finiteStieltjes I x) z / 6 := by
  have hdRaw := iterated_spectralDerivative_finiteStieltjes
    (Q := Unit) I (fun _ => x) () 3 hz
  norm_num [Nat.factorial] at hdRaw
  have hd : thirdSpectralDerivative (finiteStieltjes I x) z =
      6 * ∑ i ∈ I, resolvent (x i) z ^ 4 := by
    simpa [thirdSpectralDerivative, spectralDerivative, Function.iterate_succ_apply'] using hdRaw
  calc
    _ = ∑ i ∈ I, resolvent (x i) z ^ 2 * resolvent (x i) z ^ 2 :=
      covarianceDensity_finiteStieltjes I x
        (fun i _ => real_sub_ne_zero_of_mem_upperHalfPlane (x i) hz)
        (fun i _ => real_sub_ne_zero_of_mem_upperHalfPlane (x i) hz)
    _ = ∑ i ∈ I, resolvent (x i) z ^ 4 := Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [hd]; ring

theorem RegularGaps.deriv_stieltjesPartial_tendsto
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun N => deriv (finiteStieltjes (labelBlock N) x) z) atTop
      (𝓝 (deriv (stieltjes x) z)) := by
  rw [h.deriv_stieltjes hκ hρ hz]
  have hs : Summable (fun i : ℤ => resolvent (x i) z ^ 2) := by
    simpa only [pow_zero, mul_one] using
      (h.summable_norm_resolvent_product_powers hκ hρ z z 2 0 (by norm_num)).of_norm
  exact (tendsto_sum_labelBlock hs).congr' (Eventually.of_forall fun N =>
    (deriv_finiteStieltjes (labelBlock N) x
      (fun i _ => real_sub_ne_zero_of_im_ne_zero (x i) hz)).symm)

theorem RegularGaps.covarianceDensity_stieltjesPartial_tendsto
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    Tendsto (fun N => covarianceDensity (finiteStieltjes (labelBlock N) x) z w)
      atTop (𝓝 (covarianceDensity (stieltjes x) z w)) := by
  rw [h.covarianceDensity_stieltjes hκ hρ hz hw]
  exact (tendsto_sum_labelBlock
    (h.summable_norm_resolvent_sq_product hκ hρ z w).of_norm).congr'
      (Eventually.of_forall fun N => (covarianceDensity_finiteStieltjes (labelBlock N) x
        (fun i _ => real_sub_ne_zero_of_im_ne_zero (x i) hz)
        (fun i _ => real_sub_ne_zero_of_im_ne_zero (x i) hw)).symm)

theorem RegularGaps.covarianceDensity_stieltjes_offDiagonal
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) (hzw : z ≠ w) :
    covarianceDensity (stieltjes x) z w =
      (deriv (stieltjes x) z + deriv (stieltjes x) w) / (z - w) ^ 2 -
        2 * (stieltjes x z - stieltjes x w) / (z - w) ^ 3 := by
  have hc := h.covarianceDensity_stieltjesPartial_tendsto hκ hρ hz hw
  have hd := ((h.deriv_stieltjesPartial_tendsto hκ hρ hz).add
    (h.deriv_stieltjesPartial_tendsto hκ hρ hw)).div_const ((z - w) ^ 2)
  have hv := (((h.stieltjesPartial_tendsto hκ hρ z).sub
    (h.stieltjesPartial_tendsto hκ hρ w)).const_mul (2 : ℂ)).div_const ((z - w) ^ 3)
  have he (N : ℕ) := covarianceDensity_finiteStieltjes_offDiagonal (labelBlock N) x hz hw hzw
  have hc' := hc.congr' (Eventually.of_forall he)
  exact tendsto_nhds_unique hc' (hd.sub hv)

theorem RegularGaps.covarianceDensity_stieltjes_diagonal
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    covarianceDensity (stieltjes x) z z = thirdSpectralDerivative (stieltjes x) z / 6 := by
  have h0 := h.stieltjesPartial_tendstoLocallyUniformlyOn hκ hρ upperHalfPlane isOpen_upperHalfPlane
  have hF (N : ℕ) : DifferentiableOn ℂ (stieltjesPartial x N) upperHalfPlane :=
    differentiableOn_finiteStieltjes (labelBlock N) x
  have h1 := h0.deriv (Eventually.of_forall hF) isOpen_upperHalfPlane
  have h2 := h1.deriv (Eventually.of_forall fun N => (hF N).deriv isOpen_upperHalfPlane)
    isOpen_upperHalfPlane
  have h3 := h2.deriv (Eventually.of_forall fun N =>
    ((hF N).deriv isOpen_upperHalfPlane).deriv isOpen_upperHalfPlane) isOpen_upperHalfPlane
  have hd := (h3.tendsto_at hz).div_const (6 : ℂ)
  have hc := h.covarianceDensity_stieltjesPartial_tendsto hκ hρ (ne_of_gt hz) (ne_of_gt hz)
  have he (N : ℕ) := covarianceDensity_finiteStieltjes_eq_thirdDerivative (labelBlock N) x hz
  exact tendsto_nhds_unique (hc.congr' (Eventually.of_forall he)) hd

theorem finiteStieltjes_star (I : Finset ℤ) (x : ℤ → ℝ) (z : ℂ) :
    finiteStieltjes I x (star z) = star (finiteStieltjes I x z) := by
  simp [finiteStieltjes, resolvent]

theorem deriv_finiteStieltjes_star (I : Finset ℤ) (x : ℤ → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    deriv (finiteStieltjes I x) (star z) = star (deriv (finiteStieltjes I x) z) := by
  have hs : (star z).im ≠ 0 := by
    simpa only [Complex.star_def, Complex.conj_im, neg_ne_zero] using hz
  rw [deriv_finiteStieltjes I x (fun i _ => real_sub_ne_zero_of_im_ne_zero (x i) hs),
    deriv_finiteStieltjes I x (fun i _ => real_sub_ne_zero_of_im_ne_zero (x i) hz)]
  simp [resolvent]

theorem RegularGaps.deriv_stieltjes_star
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) {z : ℂ} (hz : z.im ≠ 0) :
    deriv (stieltjes x) (star z) = star (deriv (stieltjes x) z) := by
  have hs : (star z).im ≠ 0 := by
    simpa only [Complex.star_def, Complex.conj_im, neg_ne_zero] using hz
  rw [h.deriv_stieltjes hκ hρ hs, h.deriv_stieltjes hκ hρ hz, tsum_star]
  apply tsum_congr
  intro i
  simp [resolvent]

theorem locallyUniformOn_complex_div_const
    {α ι : Type*} [TopologicalSpace α] {F : ι → α → ℂ} {f : α → ℂ}
    {l : Filter ι} {U : Set α} (h : TendstoLocallyUniformlyOn F f l U) (c : ℂ) :
    TendstoLocallyUniformlyOn (fun n t => F n t / c) (fun t => f t / c) l U :=
  (uniformContinuous_div_const' c).comp_tendstoLocallyUniformlyOn h

theorem locallyUniformOn_complex_const_mul
    {α ι : Type*} [TopologicalSpace α] {F : ι → α → ℂ} {f : α → ℂ}
    {l : Filter ι} {U : Set α} (h : TendstoLocallyUniformlyOn F f l U) (c : ℂ) :
    TendstoLocallyUniformlyOn (fun n t => c * F n t) (fun t => c * f t) l U :=
  (uniformContinuous_mul_left' c).comp_tendstoLocallyUniformlyOn h

theorem locallyUniformOn_complex_star
    {α ι : Type*} [TopologicalSpace α] {F : ι → α → ℂ} {f : α → ℂ}
    {l : Filter ι} {U : Set α} (h : TendstoLocallyUniformlyOn F f l U) :
    TendstoLocallyUniformlyOn (fun n t => star (F n t)) (fun t => star (f t)) l U :=
  Complex.conjLIE.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn h

/-- The coupled field limit transfers the exact fixed-argument data needed for
both distinct and coincident covariance arguments. Constant offsets disappear
from the first and third spectral derivatives. -/
theorem finiteStieltjes_spectralData_tendstoLocallyUniformlyOn
    (I : ℕ → Finset ℤ) (xN : ℕ → Time → ℤ → ℝ) (x : Time → ℤ → ℝ) (γ : ℝ)
    (hconv : TendstoLocallyUniformlyOn
      (fun N (q : Time × ℂ) => finiteStieltjes (I N) (xN N q.1) q.2)
      (fun q => stieltjes (x q.1) q.2 + γ) atTop (univ ×ˢ upperHalfPlane))
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    TendstoLocallyUniformlyOn
      (fun N t => finiteStieltjes (I N) (xN N t) z)
      (fun t => stieltjes (x t) z + γ) atTop univ ∧
    TendstoLocallyUniformlyOn
      (fun N t => deriv (finiteStieltjes (I N) (xN N t)) z)
      (fun t => deriv (stieltjes (x t)) z) atTop univ ∧
    TendstoLocallyUniformlyOn
      (fun N t => thirdSpectralDerivative (finiteStieltjes (I N) (xN N t)) z)
      (fun t => thirdSpectralDerivative (stieltjes (x t)) z) atTop univ := by
  have hF : ∀ᶠ N : ℕ in atTop, ∀ t,
      DifferentiableOn ℂ (finiteStieltjes (I N) (xN N t)) upperHalfPlane :=
    Eventually.of_forall fun N t => differentiableOn_finiteStieltjes (I N) (xN N t)
  have hMap : MapsTo (fun t : Time => (t, z)) univ (univ ×ˢ upperHalfPlane) :=
    fun t _ => ⟨mem_univ t, hz⟩
  have hC : ContinuousOn (fun t : Time => (t, z)) univ :=
    (continuous_id.prodMk continuous_const).continuousOn
  have h0 := hconv.comp (fun t : Time => (t, z)) hMap hC
  have h1 := (tendstoLocallyUniformlyOn_iterated_spectralDerivative isOpen_upperHalfPlane
    (f := fun t z => stieltjes (x t) z + γ) hF hconv 1).comp (fun t : Time => (t, z)) hMap hC
  have h3 := (tendstoLocallyUniformlyOn_iterated_spectralDerivative isOpen_upperHalfPlane
    (f := fun t z => stieltjes (x t) z + γ) hF hconv 3).comp (fun t : Time => (t, z)) hMap hC
  refine ⟨h0, ?_, ?_⟩
  · simpa only [Function.comp_def, Function.iterate_one, spectralDerivative, deriv_add_const] using h1
  · simpa only [Function.comp_def, Function.iterate_succ_apply', Function.iterate_zero,
      Function.id_def, spectralDerivative, deriv_add_const', thirdSpectralDerivative] using h3

/-- Bilinear covariance densities converge locally uniformly in time at every
fixed pair of upper-half-plane arguments, including the diagonal. -/
theorem covarianceDensity_finiteStieltjes_tendstoLocallyUniformlyOn
    (I : ℕ → Finset ℤ) (xN : ℕ → Time → ℤ → ℝ) (x : Time → ℤ → ℝ) (γ : ℝ)
    {κ ρ p : ℝ} (hreg : ∀ t, RegularGaps κ ρ p (realGaps (x t)))
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hconv : TendstoLocallyUniformlyOn
      (fun N (q : Time × ℂ) => finiteStieltjes (I N) (xN N q.1) q.2)
      (fun q => stieltjes (x q.1) q.2 + γ) atTop (univ ×ˢ upperHalfPlane))
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    TendstoLocallyUniformlyOn
      (fun N t => covarianceDensity (finiteStieltjes (I N) (xN N t)) z w)
      (fun t => covarianceDensity (stieltjes (x t)) z w) atTop univ := by
  obtain ⟨h0z, h1z, h3z⟩ := finiteStieltjes_spectralData_tendstoLocallyUniformlyOn I xN x γ hconv hz
  by_cases hzw : z = w
  · subst w
    exact ((locallyUniformOn_complex_div_const h3z 6).congr
      (fun N t _ => (covarianceDensity_finiteStieltjes_eq_thirdDerivative (I N) (xN N t) hz).symm)).congr_right
        (fun t _ => ((hreg t).covarianceDensity_stieltjes_diagonal hκ hρ hz).symm)
  · obtain ⟨h0w, h1w, _⟩ := finiteStieltjes_spectralData_tendstoLocallyUniformlyOn I xN x γ hconv hw
    have hd := locallyUniformOn_complex_div_const (h1z.fun_add h1w) ((z - w) ^ 2)
    have hv := locallyUniformOn_complex_div_const
      (locallyUniformOn_complex_const_mul (h0z.fun_sub h0w) 2) ((z - w) ^ 3)
    apply ((hd.fun_sub hv).congr (fun N t _ =>
      (covarianceDensity_finiteStieltjes_offDiagonal (I N) (xN N t)
        (ne_of_gt hz) (ne_of_gt hw) hzw).symm)).congr_right
    intro t _
    simpa only [add_sub_add_right_eq_sub] using
      ((hreg t).covarianceDensity_stieltjes_offDiagonal hκ hρ (ne_of_gt hz) (ne_of_gt hw) hzw).symm

/-- The Hermitian density limit uses the reflected lower-half-plane argument.
It is obtained from upper-half-plane data by exact real-pole conjugation. -/
theorem covarianceDensity_finiteStieltjes_reflected_tendstoLocallyUniformlyOn
    (I : ℕ → Finset ℤ) (xN : ℕ → Time → ℤ → ℝ) (x : Time → ℤ → ℝ) (γ : ℝ)
    {κ ρ p : ℝ} (hreg : ∀ t, RegularGaps κ ρ p (realGaps (x t)))
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hconv : TendstoLocallyUniformlyOn
      (fun N (q : Time × ℂ) => finiteStieltjes (I N) (xN N q.1) q.2)
      (fun q => stieltjes (x q.1) q.2 + γ) atTop (univ ×ˢ upperHalfPlane))
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    TendstoLocallyUniformlyOn
      (fun N t => covarianceDensity (finiteStieltjes (I N) (xN N t)) z (star w))
      (fun t => covarianceDensity (stieltjes (x t)) z (star w)) atTop univ := by
  obtain ⟨h0z, h1z, _⟩ := finiteStieltjes_spectralData_tendstoLocallyUniformlyOn I xN x γ hconv hz
  obtain ⟨h0w, h1w, _⟩ := finiteStieltjes_spectralData_tendstoLocallyUniformlyOn I xN x γ hconv hw
  have hSstar (t : Time) : stieltjes (x t) (star w) = star (stieltjes (x t) w) := by
    simpa only [star_star] using congrArg star ((hreg t).stieltjes_star hκ hρ w)
  have h0s : TendstoLocallyUniformlyOn
      (fun N t => finiteStieltjes (I N) (xN N t) (star w))
      (fun t => stieltjes (x t) (star w) + γ) atTop univ := by
    apply ((locallyUniformOn_complex_star h0w).congr
      (fun N t _ => (finiteStieltjes_star (I N) (xN N t) w).symm)).congr_right
    intro t _
    change star (stieltjes (x t) w + (γ : ℂ)) = stieltjes (x t) (star w) + (γ : ℂ)
    rw [star_add, hSstar t]
    simp
  have h1s : TendstoLocallyUniformlyOn
      (fun N t => deriv (finiteStieltjes (I N) (xN N t)) (star w))
      (fun t => deriv (stieltjes (x t)) (star w)) atTop univ :=
    ((locallyUniformOn_complex_star h1w).congr
      (fun N t _ => (deriv_finiteStieltjes_star (I N) (xN N t) (ne_of_gt hw)).symm)).congr_right
      (fun t _ => ((hreg t).deriv_stieltjes_star hκ hρ (ne_of_gt hw)).symm)
  have hws : (star w).im ≠ 0 := by
    simpa only [Complex.star_def, Complex.conj_im, neg_ne_zero] using ne_of_gt hw
  have hzw : z ≠ star w := by
    intro he
    have him := congrArg Complex.im he
    simp only [Complex.star_def, Complex.conj_im] at him
    have hz' : 0 < z.im := hz
    have hw' : 0 < w.im := hw
    linarith
  have hd := locallyUniformOn_complex_div_const (h1z.fun_add h1s) ((z - star w) ^ 2)
  have hv := locallyUniformOn_complex_div_const
    (locallyUniformOn_complex_const_mul (h0z.fun_sub h0s) 2) ((z - star w) ^ 3)
  apply ((hd.fun_sub hv).congr (fun N t _ =>
    (covarianceDensity_finiteStieltjes_offDiagonal (I N) (xN N t)
      (ne_of_gt hz) hws hzw).symm)).congr_right
  intro t _
  simpa only [add_sub_add_right_eq_sub] using
    ((hreg t).covarianceDensity_stieltjes_offDiagonal hκ hρ (ne_of_gt hz) hws hzw).symm

theorem covarianceDensity_finiteStieltjes_tendstoUniformlyOn_prefix
    (I : ℕ → Finset ℤ) (xN : ℕ → Time → ℤ → ℝ) (x : Time → ℤ → ℝ) (γ : ℝ)
    {κ ρ p : ℝ} (hreg : ∀ t, RegularGaps κ ρ p (realGaps (x t)))
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hconv : TendstoLocallyUniformlyOn
      (fun N (q : Time × ℂ) => finiteStieltjes (I N) (xN N q.1) q.2)
      (fun q => stieltjes (x q.1) q.2 + γ) atTop (univ ×ˢ upperHalfPlane))
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) (T : Time) :
    TendstoUniformlyOn
      (fun N t => covarianceDensity (finiteStieltjes (I N) (xN N t)) z w)
      (fun t => covarianceDensity (stieltjes (x t)) z w) atTop (Icc 0 T) ∧
    TendstoUniformlyOn
      (fun N t => covarianceDensity (finiteStieltjes (I N) (xN N t)) z (star w))
      (fun t => covarianceDensity (stieltjes (x t)) z (star w)) atTop (Icc 0 T) := by
  have hb := covarianceDensity_finiteStieltjes_tendstoLocallyUniformlyOn I xN x γ hreg hκ hρ hconv hz hw
  have hh := covarianceDensity_finiteStieltjes_reflected_tendstoLocallyUniformlyOn I xN x γ hreg hκ hρ hconv hz hw
  exact ⟨(tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hb
      (Icc 0 T) (subset_univ _) isCompact_Icc,
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hh
      (Icc 0 T) (subset_univ _) isCompact_Icc⟩

/-- The actual coupled limit supplies both covariance-density prefix
limits on one event, simultaneously for all fixed spectral pairs and horizons. -/
theorem CoupledLimit.ae_covarianceDensity_tendstoUniformlyOn_prefix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω} {X : Particles Ω} {γ κ ρ p : ℝ}
    (hlim : CoupledLimit P a XN X γ)
    (hreg : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t i => X i t ω))
    (hκ : 0 < κ) (hρ : 0 < ρ) :
    ∀ᵐ ω ∂P, ∀ z ∈ upperHalfPlane, ∀ w ∈ upperHalfPlane, ∀ T : Time,
      TendstoUniformlyOn
        (fun N t => covarianceDensity (finiteStieltjes (a N).labels (fun i => XN N i t ω)) z w)
        (fun t => covarianceDensity (stieltjes (fun i => X i t ω)) z w) atTop (Icc 0 T) ∧
      TendstoUniformlyOn
        (fun N t => covarianceDensity (finiteStieltjes (a N).labels (fun i => XN N i t ω)) z (star w))
        (fun t => covarianceDensity (stieltjes (fun i => X i t ω)) z (star w)) atTop (Icc 0 T) := by
  filter_upwards [hlim, hreg] with ω hω hr z hz w hw T
  exact covarianceDensity_finiteStieltjes_tendstoUniformlyOn_prefix
    (fun N => (a N).labels) (fun N t i => XN N i t ω) (fun t i => X i t ω) γ
    (fun t => hr.regularGaps_at t) hκ hρ (by simpa only [shiftedStieltjes] using hω.2.2) hz hw T

def covarianceTimePrimitive (D : Time → ℂ) (t : Time) : ℂ :=
  ∫ r in (0 : ℝ)..(t : ℝ), D r.toNNReal

/-- Uniform density convergence on a bounded prefix passes to all variable
upper endpoints of its actual ordinary-time integrals. -/
theorem covarianceTimePrimitive_tendstoUniformlyOn_prefix
    {F : ℕ → Time → ℂ} {f : Time → ℂ} (hF : ∀ N, Continuous (F N)) (hf : Continuous f)
    (T : Time) (hconv : TendstoUniformlyOn F f atTop (Icc 0 T)) :
    TendstoUniformlyOn (fun N t => covarianceTimePrimitive (F N) t)
      (covarianceTimePrimitive f) atTop (Icc 0 T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let C : ℝ := (T : ℝ) + 1
  have hC : 0 < C := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv (ε / C) (div_pos hε hC)]
    with N hnear t ht
  rw [dist_eq_norm, covarianceTimePrimitive, covarianceTimePrimitive,
    ← intervalIntegral.integral_sub
      (f := fun r : ℝ => f r.toNNReal) (g := fun r : ℝ => F N r.toNNReal)
      ((hf.comp continuous_real_toNNReal).intervalIntegrable _ _)
      (((hF N).comp continuous_real_toNNReal).intervalIntegrable _ _)]
  calc
    _ ≤ ε / C * |(t : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      rw [uIoc_of_le t.coe_nonneg] at hr
      have hrT : r.toNNReal ≤ T :=
        (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht.2
      have hn := hnear r.toNNReal (show r.toNNReal ∈ Icc 0 T from ⟨bot_le, hrT⟩)
      have hn' : ‖f r.toNNReal - F N r.toNNReal‖ < ε / C := by
        simpa only [dist_eq_norm] using hn
      exact hn'.le
    _ < ε := by
      rw [sub_zero, abs_of_nonneg t.coe_nonneg]
      have htC : (t : ℝ) < C := (show (t : ℝ) ≤ (T : ℝ) from ht.2).trans_lt (lt_add_one _)
      calc
        _ < ε / C * C := mul_lt_mul_of_pos_left htC (div_pos hε hC)
        _ = ε := div_mul_cancel₀ _ hC.ne'

theorem covarianceDensity_primitives_tendstoUniformlyOn_prefix
    (I : ℕ → Finset ℤ) (xN : ℕ → Time → ℤ → ℝ) (x : Time → ℤ → ℝ) (γ : ℝ)
    (hxN : ∀ N i, i ∈ I N → Continuous (fun t => xN N t i))
    {κ ρ p : ℝ} (hreg : RegularGapPath κ ρ p x)
    (hanchor : Continuous (fun t => x t 0)) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hconv : TendstoLocallyUniformlyOn
      (fun N (q : Time × ℂ) => finiteStieltjes (I N) (xN N q.1) q.2)
      (fun q => stieltjes (x q.1) q.2 + γ) atTop (univ ×ˢ upperHalfPlane))
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) (T : Time) :
    TendstoUniformlyOn
      (fun N t => covarianceTimePrimitive (fun s => covarianceDensity (finiteStieltjes (I N) (xN N s)) z w) t)
      (covarianceTimePrimitive (fun s => covarianceDensity (stieltjes (x s)) z w)) atTop (Icc 0 T) ∧
    TendstoUniformlyOn
      (fun N t => covarianceTimePrimitive (fun s => covarianceDensity (finiteStieltjes (I N) (xN N s)) z (star w)) t)
      (covarianceTimePrimitive (fun s => covarianceDensity (stieltjes (x s)) z (star w))) atTop (Icc 0 T) := by
  obtain ⟨hb, hh⟩ := covarianceDensity_finiteStieltjes_tendstoUniformlyOn_prefix I xN x γ
    (fun t => hreg.regularGaps_at t) hκ hρ hconv hz hw T
  have hF (N : ℕ) := continuous_covarianceDensity_finiteStieltjes (I N) (xN N) (hxN N)
    (fun a => real_sub_ne_zero_of_mem_upperHalfPlane a hz)
    (fun a => real_sub_ne_zero_of_mem_upperHalfPlane a hw)
  have hFs (N : ℕ) := continuous_covarianceDensity_finiteStieltjes (I N) (xN N) (hxN N)
    (fun a => real_sub_ne_zero_of_mem_upperHalfPlane a hz)
    (fun a => real_sub_star_ne_zero_of_mem_upperHalfPlane a hw)
  have hf := hreg.continuous_covarianceDensity_stieltjes_comp hanchor hκ hρ id continuous_id
    (fun v hv => ne_of_gt hv) hz hw
  have hfs := hreg.continuous_covarianceDensity_stieltjes_comp hanchor hκ hρ star continuous_star
    (fun v hv => by simpa only [Complex.star_def, Complex.conj_im, neg_ne_zero] using ne_of_gt hv) hz hw
  exact ⟨covarianceTimePrimitive_tendstoUniformlyOn_prefix hF hf T hb,
    covarianceTimePrimitive_tendstoUniformlyOn_prefix hFs hfs T hh⟩

/-- Under the actual finite and regular solution contracts, the coupled field
limit passes to the raw compensators in `HasStieltjesBrackets`. -/
theorem CoupledLimit.ae_integratedCovariance_tendstoUniformlyOn_prefix
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time m} {B X : Particles Ω} {β κ ρ p γ : ℝ} {x₀ : ℤ → ℝ}
    {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω}
    (hlim : CoupledLimit P a XN X γ)
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hX : RegularDysonSolution P F B β κ ρ p γ x₀ X)
    (hκ : 0 < κ) (hρ : 0 < ρ) :
    ∀ᵐ ω ∂P, ∀ z ∈ upperHalfPlane, ∀ w ∈ upperHalfPlane, ∀ T : Time,
      TendstoUniformlyOn
        (fun N (t : Time) => ∫ r in (0 : ℝ)..(t : ℝ),
          covarianceDensity (finiteStieltjes (a N).labels (fun i => XN N i r.toNNReal ω)) z w)
        (fun t => integratedCovariance X t ω z w) atTop (Icc 0 T) ∧
      TendstoUniformlyOn
        (fun N (t : Time) => ∫ r in (0 : ℝ)..(t : ℝ),
          covarianceDensity (finiteStieltjes (a N).labels (fun i => XN N i r.toNNReal ω)) z (star w))
        (fun t => integratedCovariance X t ω z (star w)) atTop (Icc 0 T) := by
  have hfinite := ae_all_iff.mpr fun N => (hXN N).2
  filter_upwards [hlim, hX.2, hfinite] with ω hl hr hN z hz w hw T
  have h := covarianceDensity_primitives_tendstoUniformlyOn_prefix
    (fun N => (a N).labels) (fun N t i => XN N i t ω) (fun t i => X i t ω) γ
    (fun N i hi => (hN N).1 i hi) hr.2.1 (hr.1 0) hκ hρ
    (by simpa only [shiftedStieltjes] using hl.2.2) hz hw T
  dsimp only [covarianceTimePrimitive, integratedCovariance] at h ⊢
  exact h

end
end InfiniteDyson
