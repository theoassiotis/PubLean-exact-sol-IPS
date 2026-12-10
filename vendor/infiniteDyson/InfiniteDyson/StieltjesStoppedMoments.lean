module

public import InfiniteDyson.StieltjesLocalization
public import InfiniteDyson.MartingaleFourthMoment
public import InfiniteDyson.StieltjesFieldLimit
public import Mathlib.Analysis.Complex.OperatorNorm

/-! Uniform fourth moments for the actual stopped finite Stieltjes noises.
Assiotis–Li, Lemma 8.23, arXiv:2609.26386v1. This is the fixed-spectral-value
estimate needed for the pointwise martingales and brackets. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators

namespace InfiniteDyson

noncomputable section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration Time m} {B X : Particles Ω} {β : ℝ} {I : Finset ℤ} {x : ℤ → ℝ}

/-- Capping time on a fixed sample preserves path continuity. -/
theorem continuous_stoppedProcess_of_continuous {E : Type*} [TopologicalSpace E]
    {f : Time → Ω → E} {τ : Ω → WithTop Time} {ω : Ω}
    (h : Continuous (fun t => f t ω)) : Continuous (fun t => stoppedProcess f τ t ω) := by
  by_cases htop : τ ω = ⊤
  · have he : (fun t => stoppedProcess f τ t ω) = fun t => f t ω := by
      funext t
      apply stoppedProcess_eq_of_le
      rw [htop]
      exact le_top
    rwa [he]
  · lift τ ω to Time using htop with v hv
    have he : (fun t => stoppedProcess f τ t ω) = fun t => f (min t v) ω := by
      funext t
      change f (min (t : WithTop Time) (τ ω)).untopA ω = _
      rw [← hv, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    rw [he]
    exact h.comp (continuous_id.min (continuous_const : Continuous (fun _ : Time => v)))

omit m [IsProbabilityMeasure P] in
/-- A projected bracket density is bounded by the complex Hermitian diagonal,
with precisely the square of the projection's operator norm. -/
theorem projected_covariance_diagonal_le (I : Finset ℤ) (X : Particles Ω)
    (L : ℂ →L[ℝ] ℝ) {η R : ℝ} (hη : 0 < η) {z : ℂ} (hz : η ≤ z.im)
    (t : Time) (ω : Ω) (hR : ‖finiteStieltjes I (fun i => X i t ω) z‖ ≤ R) :
    (∑ i : I, projectedResolventNoise X i L z t ω * projectedResolventNoise X i L z t ω) ≤
      ‖L‖ ^ 2 * (η⁻¹ ^ 3 * R) := by
  calc
    _ ≤ ∑ i : I, ‖L‖ ^ 2 * ‖resolvent (X i t ω) z‖ ^ 4 := by
      apply Finset.sum_le_sum
      intro i _
      let q := resolvent (X i t ω) z
      have hle : ‖projectedResolventNoise X i L z t ω‖ ≤ ‖L‖ * ‖q‖ ^ 2 := by
        change ‖L (-(q ^ 2))‖ ≤ ‖L‖ * ‖q‖ ^ 2
        have he := L.le_opNorm (-(q ^ 2))
        rw [norm_neg, Complex.norm_pow] at he
        exact he
      calc
        _ = ‖projectedResolventNoise X i L z t ω‖ ^ 2 := by simp [Real.norm_eq_abs, pow_two]
        _ ≤ (‖L‖ * ‖q‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = _ := by dsimp [q]; ring
    _ = ‖L‖ ^ 2 * ∑ i ∈ I, ‖resolvent (X i t ω) z‖ ^ 4 := by
      rw [Finset.mul_sum]
      exact Finset.sum_attach I (fun i : ℤ => ‖L‖ ^ 2 * ‖resolvent (X i t ω) z‖ ^ 4)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ((sum_norm_resolvent_pow_four_le I _ hη hz).trans ?_) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hR))
        (by positivity)

omit m [IsProbabilityMeasure P] in
/-- The fourth-moment bound used for the stopped projections, independent of
the finite number of particles and of the system's initial configuration. -/
def stieltjesMomentCap (η R : ℝ) (T : Time) (L : ℂ →L[ℝ] ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 * (‖L‖ ^ 2 * (η⁻¹ ^ 3 * R) * (T : ℝ)) + 1) ^ 2) *
    fourthMomentGeometricConstant) ^ (1 / 4 : ℝ)

theorem stieltjesMomentCap_ne_top (η R : ℝ) (T : Time) (L : ℂ →L[ℝ] ℝ) :
    stieltjesMomentCap η R T L ≠ ⊤ := by
  unfold stieltjesMomentCap
  exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne

theorem FiniteDysonSolution.stopped_resolvent_component_eLpNorm_four_le
    (hB : BrownianFamily P F B) (hX : FiniteDysonSolution P F B β I x X)
    (L : ℂ →L[ℝ] ℝ) {η R : ℝ} (hη : 0 < η) (hR : 0 ≤ R)
    {z : ℂ} (hz : η ≤ z.im) (τ : Ω → WithTop Time) (hτ : IsStoppingTime F τ) (T : Time)
    (hBound : ∀ᵐ ω ∂P, ∀ t : Time, 0 < t → t ≤ T → (t : WithTop Time) ≤ τ ω →
      ‖finiteStieltjes I (fun i => X i t ω) z‖ ≤ R) (s : Time) (hs : s ≤ T) :
    eLpNorm (stoppedProcess (hX.finiteResolventItoComponent hB L (hη.trans_le hz)) τ s) 4 P ≤
      stieltjesMomentCap η R T L := by
  have hz' : z ∈ upperHalfPlane := hη.trans_le hz
  let M := hX.finiteResolventItoComponent hB L hz'
  let K (t : Time) (ω : Ω) :=
    ∑ i : I, projectedResolventNoise X i L z t ω * projectedResolventNoise X i L z t ω
  let A (t : Time) (ω : Ω) := ∫ r in Ioc (0 : ℝ) (t : ℝ), K r.toNNReal ω
  have hM := hX.finiteResolventItoComponent_martingale hB L hz'
  have hMc := hX.finiteResolventItoComponent_ae hB L hz'
  obtain ⟨U, hUp, hUm, hUc, hUe⟩ := exists_stronglyProgressive_martingale_version F M hM
    (hMc.mono fun _ h => h.1)
  obtain ⟨Q, hQm, hQc, hQe⟩ := hX.exists_projected_stieltjes_product_martingale hB L L hz' hz'
  obtain ⟨V, hVp, hVm, hVc, hVe⟩ := exists_stronglyProgressive_martingale_version F Q hQm hQc
  let Uτ := stoppedProcess U τ
  let Vτ := stoppedProcess V τ
  let D (t : Time) (ω : Ω) := Uτ t ω ^ 2 - Vτ t ω
  have hUτm : Martingale Uτ F P := continuous_martingale_stoppedProcess F U hUm hUc hUp τ hτ
  have hVτm : Martingale Vτ F P := continuous_martingale_stoppedProcess F V hVm hVc hVp τ hτ
  have hUτc : ∀ᵐ ω ∂P, Continuous (fun t => Uτ t ω) := by
    filter_upwards [hUc] with ω hω
    exact continuous_stoppedProcess_of_continuous hω
  have hVτc : ∀ᵐ ω ∂P, Continuous (fun t => Vτ t ω) := by
    filter_upwards [hVc] with ω hω
    exact continuous_stoppedProcess_of_continuous hω
  have hUτL (t : Time) : MemLp (Uτ t) 2 P := by
    let σ ω := min (t : WithTop Time) (τ ω)
    have hσ : IsStoppingTime F σ := (isStoppingTime_const F t).min hτ
    have he := continuous_martingale_stoppedValue_ae_eq_condExp hUm hUp hUc hσ
      (T := t) (fun _ => min_le_left _ _)
    have hL : MemLp (U (t + 1)) 2 P :=
      (hX.finiteResolventItoComponent_memLp hB L hz' (t + 1)).ae_eq
        (hUe.mono fun _ h => (h (t + 1)).symm)
    exact (hL.condExp one_le_two).ae_eq he.symm
  have hUτ0 : ∀ᵐ ω ∂P, Uτ 0 ω = 0 := by
    filter_upwards [hUe, hMc] with ω hu hm
    rw [show Uτ 0 ω = U 0 ω from stoppedProcess_eq_of_le (by simp), hu]
    exact hm.2
  have hDe : ∀ᵐ ω ∂P, ∀ t : Time, D t ω = stoppedProcess A τ t ω := by
    filter_upwards [hUe, hVe, hQe] with ω hu hv hq
    intro t
    change U (min (t : WithTop Time) (τ ω)).untopA ω ^ 2 -
      V (min (t : WithTop Time) (τ ω)).untopA ω = A (min (t : WithTop Time) (τ ω)).untopA ω
    rw [hu, hv, hq]
    dsimp only [A, K, M]
    ring
  have hKc := hX.ae_continuous_projected_covariance L L hz' hz'
  let C := ‖L‖ ^ 2 * (η⁻¹ ^ 3 * R) * (T : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : ∀ᵐ ω ∂P, Monotone (fun t => D t ω) ∧ ∀ t ≤ T, 0 ≤ D t ω ∧ D t ω ≤ C := by
    filter_upwards [hDe, hKc, hBound] with ω he hc hbound
    let v (t : Time) := (min (t : WithTop Time) (τ ω)).untopA
    have hv₁ (t : Time) : v t ≤ t := WithTop.untopA_le (min_le_left _ _)
    have hv₂ (t : Time) : (v t : WithTop Time) ≤ τ ω := by
      have hfin : min (t : WithTop Time) (τ ω) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
      dsimp only [v]
      rw [WithTop.untopA_eq_untop hfin, WithTop.coe_untop]
      exact min_le_right _ _
    have hvmono : Monotone v := by
      intro t u htu
      have hfin : min (u : WithTop Time) (τ ω) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
      exact WithTop.untopA_mono hfin (min_le_min (WithTop.coe_le_coe.mpr htu) le_rfl)
    have hrep (t : Time) : D t ω = ∫ r in (0 : ℝ)..(v t : ℝ), K r.toNNReal ω := by
      rw [he t, intervalIntegral.integral_of_le (v t).coe_nonneg]
      rfl
    have hc' : Continuous (fun r : ℝ => K r.toNNReal ω) := hc.comp continuous_real_toNNReal
    have hKn (u : ℝ) : 0 ≤ K u.toNNReal ω :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine ⟨?_, ?_⟩
    · intro t u htu
      change D t ω ≤ D u ω
      rw [hrep t, hrep u]
      exact intervalIntegral.integral_mono_interval le_rfl (v t).coe_nonneg (by exact_mod_cast hvmono htu)
        (ae_of_all _ hKn) (hc'.intervalIntegrable _ _)
    · intro t ht
      rw [hrep t]
      refine ⟨intervalIntegral.integral_nonneg_of_forall (v t).coe_nonneg hKn, ?_⟩
      calc
        _ ≤ ∫ _ in (0 : ℝ)..(v t : ℝ), ‖L‖ ^ 2 * (η⁻¹ ^ 3 * R) := by
          apply intervalIntegral.integral_mono_on_of_le_Ioo (v t).coe_nonneg
            (hc'.intervalIntegrable _ _) intervalIntegrable_const
          intro r hr
          have hpos : 0 < r.toNNReal := Real.toNNReal_pos.mpr hr.1
          have hrv : r.toNNReal ≤ v t := (Real.toNNReal_le_iff_le_coe).mpr hr.2.le
          exact projected_covariance_diagonal_le I X L hη hz _ _
            (hbound _ hpos (hrv.trans ((hv₁ t).trans ht)) ((WithTop.coe_le_coe.mpr hrv).trans (hv₂ t)))
        _ = (v t : ℝ) * (‖L‖ ^ 2 * (η⁻¹ ^ 3 * R)) := by simp; ring
        _ ≤ C := by
          dsimp only [C]
          rw [mul_comm (v t : ℝ)]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hv₁ t).trans ht) (by positivity)
  have hcomp : (fun t ω => Uτ t ω ^ 2 - D t ω) = Vτ := by
    funext t ω
    dsimp [D]
    ring
  have hcompc : ∀ᵐ ω ∂P, Continuous (fun t => Uτ t ω ^ 2 - D t ω) := by
    filter_upwards [hVτc] with ω hω
    have he : (fun t => Uτ t ω ^ 2 - D t ω) = (fun t => Vτ t ω) :=
      congrArg (fun (f : Time → Ω → ℝ) => fun t => f t ω) hcomp
    rwa [he]
  have hLevel : 0 < Real.sqrt (2 * C + 1) := Real.sqrt_pos.mpr (by positivity)
  have hLevelSq : (Real.sqrt (2 * C + 1)) ^ 2 = 2 * C + 1 := Real.sq_sqrt (by positivity)
  have hcap : C ≤ (Real.sqrt (2 * C + 1)) ^ 2 / 2 := by rw [hLevelSq]; linarith
  have hmoment := martingale_eLpNorm_four_le_of_bounded_compensator hUτm hUτc hUτL
    (hcomp.symm ▸ hVτm) hcompc hUτ0 hLevel hcap hD s hs
  have hUτe : stoppedProcess M τ s =ᵐ[P] Uτ s := by
    filter_upwards [hUe] with ω he
    exact (he _).symm
  rw [eLpNorm_congr_ae hUτe]
  rw [show Real.sqrt (2 * C + 1) ^ 4 = (2 * C + 1) ^ 2 by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hLevelSq]] at hmoment
  exact hmoment

/-- Fourth moments for the actual progressive finite Burgers noise. A single
finite cap works for the two real projections at the same stopping time. -/
theorem FiniteDysonSolution.stopped_finiteProgressiveBurgersNoise_eLpNorm_four_le
    (hB : BrownianFamily P F B) (hX : FiniteDysonSolution P F B β I x X)
    {η R : ℝ} (hη : 0 < η) (hR : 0 ≤ R)
    {z : ℂ} (hz : η ≤ z.im) (τ : Ω → WithTop Time) (hτ : IsStoppingTime F τ) (T : Time)
    (hBound : ∀ᵐ ω ∂P, ∀ t : Time, 0 < t → t ≤ T → (t : WithTop Time) ≤ τ ω →
      ‖finiteStieltjes I (fun i => X i t ω) z‖ ≤ R) (s : Time) (hs : s ≤ T) :
    eLpNorm (stoppedProcess (fun t ω => finiteProgressiveBurgersNoise β I X t ω z) τ s) 4 P ≤
      stieltjesMomentCap η R T Complex.reCLM + stieltjesMomentCap η R T Complex.imCLM := by
  have hz' : z ∈ upperHalfPlane := hη.trans_le hz
  let U := fun t ω => finiteProgressiveBurgersNoise β I X t ω z
  let f := stoppedProcess U τ s
  have hUp : IsStronglyProgressive F U := progressiveVersion_isStronglyProgressive F _
    (hX.stronglyAdapted_finiteBurgersNoise hz')
  have hf : AEStronglyMeasurable f P := (hUp.stronglyMeasurable_stoppedProcess hτ s).aestronglyMeasurable
  have he : ∀ᵐ ω ∂P, ∀ t, U t ω = hX.finiteStieltjesIto hB hz' t ω := by
    filter_upwards [hX.ae_finiteProgressiveBurgersNoise_eq_residual,
      hX.ae_finiteBurgersNoise_eq_residual, hX.ae_finiteBurgersNoise_eq_ito hB hz']
      with ω hp hr hi
    intro t
    exact (hp t z hz').trans ((hr t z hz').symm.trans (hi t))
  have heR : (fun ω => (f ω).re) =ᵐ[P]
      stoppedProcess (hX.finiteResolventItoComponent hB Complex.reCLM hz') τ s := by
    filter_upwards [he] with ω hω
    exact congrArg Complex.re (hω _)
  have heI : (fun ω => (f ω).im) =ᵐ[P]
      stoppedProcess (hX.finiteResolventItoComponent hB Complex.imCLM hz') τ s := by
    filter_upwards [he] with ω hω
    exact congrArg Complex.im (hω _)
  have hRe := hX.stopped_resolvent_component_eLpNorm_four_le hB Complex.reCLM hη hR hz τ hτ T hBound s hs
  have hIm := hX.stopped_resolvent_component_eLpNorm_four_le hB Complex.imCLM hη hR hz τ hτ T hBound s hs
  have hfmR : AEStronglyMeasurable (fun ω => (f ω).re) P := Complex.continuous_re.comp_aestronglyMeasurable hf
  have hfmI : AEStronglyMeasurable (fun ω => (f ω).im) P := Complex.continuous_im.comp_aestronglyMeasurable hf
  calc
    _ ≤ eLpNorm (fun ω => ‖(f ω).re‖ + ‖(f ω).im‖) 4 P :=
      eLpNorm_mono_ae_real hf (Eventually.of_forall fun ω => by
        simpa only [Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im (f ω))
    _ ≤ eLpNorm (fun ω => ‖(f ω).re‖) 4 P + eLpNorm (fun ω => ‖(f ω).im‖) 4 P :=
      eLpNorm_add_le (by norm_num)
    _ = eLpNorm (stoppedProcess (hX.finiteResolventItoComponent hB Complex.reCLM hz') τ s) 4 P +
        eLpNorm (stoppedProcess (hX.finiteResolventItoComponent hB Complex.imCLM hz') τ s) 4 P := by
      rw [eLpNorm_norm _ hfmR, eLpNorm_norm _ hfmI, eLpNorm_congr_ae heR, eLpNorm_congr_ae heI]
    _ ≤ _ := add_le_add hRe hIm

end
end InfiniteDyson
