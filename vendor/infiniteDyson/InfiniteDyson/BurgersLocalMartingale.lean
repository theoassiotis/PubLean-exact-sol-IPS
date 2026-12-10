module

public import InfiniteDyson.CovarianceDensityLimit
public import InfiniteDyson.RegularParticleVersion
public import InfiniteDyson.StieltjesFieldLimit
public import InfiniteDyson.StieltjesMartingaleLimit
public import InfiniteDyson.ContinuousOptionalStopping

/-! The localized stochastic passage in Proposition 8.24. The common stopping
times, numerical fourth-moment bounds, and bounded stopped finite compensators
remain explicit inputs. The martingales and all analytic passages are proved. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators

namespace InfiniteDyson
noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration Time m} {B X : Particles Ω} {β : ℝ} {I : Finset ℤ} {x : ℤ → ℝ}

def finiteIntegratedCovariance (I : Finset ℤ) (X : Particles Ω)
    (z w : ℂ) (t : Time) (ω : Ω) : ℂ :=
  ∫ r in (0 : ℝ)..(t : ℝ),
    covarianceDensity (finiteStieltjes I (fun i => X i r.toNNReal ω)) z w

/-- Only the quantitative localization input is left open. Each spectral pair
uses the same stopping sequence for both finite noises and both products. -/
def CommonBurgersLocalization (P : Measure Ω) (F : Filtration Time m)
    (β : ℝ) (a : ℕ → FiniteRow) (XN : ℕ → Particles Ω) : Prop :=
  ∀ z ∈ upperHalfPlane, ∀ w ∈ upperHalfPlane,
    ∃ τ : ℕ → Ω → WithTop Time,
      (∀ k, IsStoppingTime F (τ k)) ∧
      (∀ᵐ ω ∂P, Monotone (fun k => τ k ω) ∧
        Tendsto (fun k => τ k ω) atTop (𝓝 ⊤)) ∧
      ∀ k t, ∃ C_z C_w C_A C_D : ℝ≥0,
        (∀ N, eLpNorm (stoppedProcess
          (fun s ω => finiteProgressiveBurgersNoise β (a N).labels (XN N) s ω z) (τ k) t) 4 P ≤ C_z) ∧
        (∀ N, eLpNorm (stoppedProcess
          (fun s ω => finiteProgressiveBurgersNoise β (a N).labels (XN N) s ω w) (τ k) t) 4 P ≤ C_w) ∧
        (∀ N, ∀ᵐ ω ∂P, ‖stoppedProcess
          (finiteIntegratedCovariance (a N).labels (XN N) z w) (τ k) t ω‖ ≤ C_A) ∧
        (∀ N, ∀ᵐ ω ∂P, ‖stoppedProcess
          (finiteIntegratedCovariance (a N).labels (XN N) z (star w)) (τ k) t ω‖ ≤ C_D)

theorem FiniteDysonSolution.ae_finiteProgressiveBurgersNoise_eq_ito
    (hB : BrownianFamily P F B) (hX : FiniteDysonSolution P F B β I x X)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ∀ᵐ ω ∂P, ∀ t, finiteProgressiveBurgersNoise β I X t ω z =
      hX.finiteStieltjesIto hB hz t ω := by
  filter_upwards [hX.ae_finiteProgressiveBurgersNoise_eq_residual,
    hX.ae_finiteBurgersNoise_eq_residual, hX.ae_finiteBurgersNoise_eq_ito hB hz]
    with ω hp hb hi t
  exact (hp t z hz).trans ((hb t z hz).symm.trans (hi t))

theorem FiniteDysonSolution.ae_continuous_finiteProgressiveBurgersNoise
    (hB : BrownianFamily P F B) (hX : FiniteDysonSolution P F B β I x X)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ∀ᵐ ω ∂P, Continuous (fun t => finiteProgressiveBurgersNoise β I X t ω z) := by
  filter_upwards [hX.ae_finiteProgressiveBurgersNoise_eq_ito hB hz,
    hX.ae_finite_stieltjes_ito hB hz] with ω he hc
  simpa only [he] using hc.1

theorem FiniteDysonSolution.exists_progressive_finite_bracket_martingales
    (hB : BrownianFamily P F B) (hX : FiniteDysonSolution P F B β I x X)
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    ∃ V W : Time → Ω → ℂ,
      Martingale V F P ∧ Martingale W F P ∧
      IsStronglyProgressive F V ∧ IsStronglyProgressive F W ∧
      (∀ᵐ ω ∂P, Continuous (fun t => V t ω) ∧ Continuous (fun t => W t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t,
        V t ω = finiteProgressiveBurgersNoise β I X t ω z *
          finiteProgressiveBurgersNoise β I X t ω w - finiteIntegratedCovariance I X z w t ω ∧
        W t ω = finiteProgressiveBurgersNoise β I X t ω z *
          star (finiteProgressiveBurgersNoise β I X t ω w) -
            finiteIntegratedCovariance I X z (star w) t ω := by
  obtain ⟨V, W, hVm, hWm, hc, he⟩ := hX.exists_finite_stieltjes_bracket_martingales hB hz hw
  obtain ⟨V', hVp, hVm', hVc, hVe⟩ :=
    exists_stronglyProgressive_martingale_version F V hVm (hc.mono fun _ h => h.1)
  obtain ⟨W', hWp, hWm', hWc, hWe⟩ :=
    exists_stronglyProgressive_martingale_version F W hWm (hc.mono fun _ h => h.2)
  refine ⟨V', W', hVm', hWm', hVp, hWp, ?_, ?_⟩
  · filter_upwards [hVc, hWc] with ω hv hw
    exact ⟨hv, hw⟩
  · filter_upwards [he, hVe, hWe, hX.ae_finiteProgressiveBurgersNoise_eq_ito hB hz,
      hX.ae_finiteProgressiveBurgersNoise_eq_ito hB hw] with ω h hV hW hz' hw'
    intro t
    simpa only [hV, hW, hz', hw', finiteIntegratedCovariance] using h t

/-- The probabilistic passage, separated from the Stieltjes formulas. Common
all-time a.e. convergence permits evaluating at the common random stopped time. -/
theorem localMartingale_triple_of_common_stopped_fourth_moments
    {fN gN VN WN AN DN : ℕ → Time → Ω → ℂ} {f g A D : Time → Ω → ℂ}
    (hfm : ∀ N, Martingale (fN N) F P)
    (hfc : ∀ N, ∀ᵐ ω ∂P, Continuous (fun t => fN N t ω))
    (hfp : ∀ N, IsStronglyProgressive F (fN N))
    (hgp : ∀ N, IsStronglyProgressive F (gN N))
    (hVm : ∀ N, Martingale (VN N) F P) (hWm : ∀ N, Martingale (WN N) F P)
    (hVp : ∀ N, IsStronglyProgressive F (VN N))
    (hWp : ∀ N, IsStronglyProgressive F (WN N))
    (hVc : ∀ N, ∀ᵐ ω ∂P, Continuous (fun t => VN N t ω))
    (hWc : ∀ N, ∀ᵐ ω ∂P, Continuous (fun t => WN N t ω))
    (hVe : ∀ N, ∀ᵐ ω ∂P, ∀ t, VN N t ω = fN N t ω * gN N t ω - AN N t ω)
    (hWe : ∀ N, ∀ᵐ ω ∂P, ∀ t, WN N t ω = fN N t ω * star (gN N t ω) - DN N t ω)
    (hfp' : IsStronglyProgressive F f) (hgp' : IsStronglyProgressive F g)
    (hAp : IsStronglyProgressive F A) (hDp : IsStronglyProgressive F D)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => f t ω) ∧ Continuous (fun t => g t ω) ∧
      Continuous (fun t => A t ω) ∧ Continuous (fun t => D t ω))
    (hconv : ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun N => fN N t ω) atTop (𝓝 (f t ω)) ∧
      Tendsto (fun N => gN N t ω) atTop (𝓝 (g t ω)) ∧
      Tendsto (fun N => AN N t ω) atTop (𝓝 (A t ω)) ∧
      Tendsto (fun N => DN N t ω) atTop (𝓝 (D t ω)))
    (τ : ℕ → Ω → WithTop Time) (hτ : ∀ k, IsStoppingTime F (τ k))
    (hτtop : ∀ᵐ ω ∂P, Monotone (fun k => τ k ω) ∧
      Tendsto (fun k => τ k ω) atTop (𝓝 ⊤))
    (hcap : ∀ k t, ∃ C_f C_g C_A C_D : ℝ≥0,
      (∀ N, eLpNorm (stoppedProcess (fN N) (τ k) t) 4 P ≤ C_f) ∧
      (∀ N, eLpNorm (stoppedProcess (gN N) (τ k) t) 4 P ≤ C_g) ∧
      (∀ N, ∀ᵐ ω ∂P, ‖stoppedProcess (AN N) (τ k) t ω‖ ≤ C_A) ∧
      (∀ N, ∀ᵐ ω ∂P, ‖stoppedProcess (DN N) (τ k) t ω‖ ≤ C_D)) :
    ComplexLocalMartingale P F f ∧
      ComplexLocalMartingale P F (fun t ω => f t ω * g t ω - A t ω) ∧
      ComplexLocalMartingale P F (fun t ω => f t ω * star (g t ω) - D t ω) := by
  have heV (k t N) : stoppedProcess (VN N) (τ k) t =ᵐ[P]
      stoppedProcess (fN N) (τ k) t * stoppedProcess (gN N) (τ k) t -
        stoppedProcess (AN N) (τ k) t :=
    (hVe N).mono fun ω h => h _
  have heW (k t N) : stoppedProcess (WN N) (τ k) t =ᵐ[P]
      stoppedProcess (fN N) (τ k) t * star (stoppedProcess (gN N) (τ k) t) -
        stoppedProcess (DN N) (τ k) t :=
    (hWe N).mono fun ω h => h _
  have hUI (k t) :
      UniformIntegrable (fun N => stoppedProcess (fN N) (τ k) t) 1 P ∧
      UniformIntegrable (fun N => stoppedProcess (VN N) (τ k) t) 1 P ∧
      UniformIntegrable (fun N => stoppedProcess (WN N) (τ k) t) 1 P := by
    obtain ⟨Cf, Cg, CA, CD, hf, hg, hA, hD⟩ := hcap k t
    have hfs (N) : AEStronglyMeasurable (stoppedProcess (fN N) (τ k) t) P :=
      (((hfp N).stronglyAdapted_stoppedProcess (hτ k) t).mono (F.le t)).aestronglyMeasurable
    have hgs (N) : AEStronglyMeasurable (stoppedProcess (gN N) (τ k) t) P :=
      (((hgp N).stronglyAdapted_stoppedProcess (hτ k) t).mono (F.le t)).aestronglyMeasurable
    have hAs (N) : AEStronglyMeasurable (stoppedProcess (AN N) (τ k) t) P := by
      apply ((hfs N).mul (hgs N)).sub
        ((((hVp N).stronglyAdapted_stoppedProcess (hτ k) t).mono (F.le t)).aestronglyMeasurable) |>.congr
      filter_upwards [heV k t N] with ω he
      simp only [Pi.sub_apply, Pi.mul_apply] at he ⊢
      rw [he]
      ring
    have hDs (N) : AEStronglyMeasurable (stoppedProcess (DN N) (τ k) t) P := by
      apply ((hfs N).mul (hgs N).star).sub
        ((((hWp N).stronglyAdapted_stoppedProcess (hτ k) t).mono (F.le t)).aestronglyMeasurable) |>.congr
      filter_upwards [heW k t N] with ω he
      simp only [Pi.sub_apply, Pi.mul_apply] at he ⊢
      rw [he]
      ring
    have hA2 (N) : eLpNorm (stoppedProcess (AN N) (τ k) t) 2 P ≤ CA := by
      simpa only [measure_univ, ENNReal.one_rpow, one_mul, ENNReal.ofReal_coe_nnreal] using
        (eLpNorm_le_of_ae_bound (p := 2) (hAs N) (hA N))
    have hD2 (N) : eLpNorm (stoppedProcess (DN N) (τ k) t) 2 P ≤ CD := by
      simpa only [measure_univ, ENNReal.one_rpow, one_mul, ENNReal.ofReal_coe_nnreal] using
        (eLpNorm_le_of_ae_bound (p := 2) (hDs N) (hD N))
    have hp := uniformIntegrable_compensated_products_of_eLpNorm_four_le
      hfs hgs hAs hDs Cf Cg CA CD hf hg hA2 hD2
    exact ⟨uniformIntegrable_one_of_eLpNorm_two_le hfs Cf (fun N =>
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 4)).trans (hf N)),
      (uniformIntegrable_congr_ae (heV k t)).mpr hp.1,
      (uniformIntegrable_congr_ae (heW k t)).mpr hp.2⟩
  have hVlim : ∀ k t, ∀ᵐ ω ∂P, Tendsto
      (fun N => stoppedProcess (VN N) (τ k) t ω) atTop
      (𝓝 (stoppedProcess (fun t ω => f t ω * g t ω - A t ω) (τ k) t ω)) := by
    intro k t
    filter_upwards [hconv, ae_all_iff.mpr hVe] with ω h he
    simp only [stoppedProcess, he]
    exact ((h _).1.mul (h _).2.1).sub (h _).2.2.1
  have hWlim : ∀ k t, ∀ᵐ ω ∂P, Tendsto
      (fun N => stoppedProcess (WN N) (τ k) t ω) atTop
      (𝓝 (stoppedProcess (fun t ω => f t ω * star (g t ω) - D t ω) (τ k) t ω)) := by
    intro k t
    filter_upwards [hconv, ae_all_iff.mpr hWe] with ω h he
    simp only [stoppedProcess, he]
    exact ((h _).1.mul ((continuous_star.tendsto _).comp (h _).2.1)).sub (h _).2.2.2
  have hstar : IsStronglyProgressive F (fun t ω => star (g t ω)) :=
    fun T => continuous_star.comp_stronglyMeasurable (hgp' T)
  refine ⟨?_, ?_, ?_⟩
  · exact complexLocalMartingale_of_common_stopped_limits hfp'.stronglyAdapted.adapted
      (hc.mono fun _ h => h.1) τ hτ hτtop
      (fun k N => continuous_martingale_stoppedProcess F _ (hfm N) (hfc N) (hfp N) _ (hτ k))
      (fun k => hfp'.stronglyAdapted_stoppedProcess (hτ k)) (fun k t => (hUI k t).1)
      (fun k t => hconv.mono fun ω h => (h _).1)
  · exact complexLocalMartingale_of_common_stopped_limits
      (hfp'.mul hgp' |>.sub hAp).stronglyAdapted.adapted
      (hc.mono fun _ h => (h.1.mul h.2.1).sub h.2.2.1) τ hτ hτtop
      (fun k N => continuous_martingale_stoppedProcess F _ (hVm N) (hVc N) (hVp N) _ (hτ k))
      (fun k => (hfp'.mul hgp' |>.sub hAp).stronglyAdapted_stoppedProcess (hτ k))
      (fun k t => (hUI k t).2.1) hVlim
  · exact complexLocalMartingale_of_common_stopped_limits
      (hfp'.mul hstar |>.sub hDp).stronglyAdapted.adapted
      (hc.mono fun _ h => (h.1.mul (continuous_star.comp h.2.1)).sub h.2.2.2) τ hτ hτtop
      (fun k N => continuous_martingale_stoppedProcess F _ (hWm N) (hWc N) (hWp N) _ (hτ k))
      (fun k => (hfp'.mul hstar |>.sub hDp).stronglyAdapted_stoppedProcess (hτ k))
      (fun k t => (hUI k t).2.2) hWlim

set_option maxHeartbeats 400000 in
/-- Exact Proposition 8.24 conclusion, conditional only on the numerical
common localization input. The particle version here is actually progressive
and regular everywhere; the final wrapper constructs such a version. -/
theorem burgersEquation_of_common_stopped_fourth_moments
    {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω} {κ ρ p γ : ℝ} {x₀ : ℤ → ℝ}
    (hB : BrownianFamily P F B)
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hX : RegularDysonSolution P F B β κ ρ p γ x₀ X)
    (hlim : CoupledLimit P a XN X γ)
    (hXp : ∀ i, IsStronglyProgressive F (X i))
    (hXr : ∀ t ω, RegularGaps κ ρ p (realGaps (fun i => X i t ω)))
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hloc : CommonBurgersLocalization P F β a XN) :
    BurgersEquation P F β γ X
      (progressiveBurgersNoiseLimit β (fun N => (a N).labels) XN) := by
  let U := progressiveBurgersNoiseLimit β (fun N => (a N).labels) XN
  have ha := ae_progressiveBurgersNoiseLimit_of_coupledLimit hXN hlim
  have hi := hlim.ae_integratedCovariance_tendstoUniformlyOn_prefix hXN hX hκ hρ
  have hUp {z : ℂ} (hz : z ∈ upperHalfPlane) : IsStronglyProgressive F (fun t ω => U t ω z) :=
    isStronglyProgressive_progressiveBurgersNoiseLimit hXN hz
  have hpair (z : ℂ) (hz : z ∈ upperHalfPlane) (w : ℂ) (hw : w ∈ upperHalfPlane) :
      ComplexLocalMartingale P F (fun t ω => U t ω z) ∧
      ComplexLocalMartingale P F
        (fun t ω => U t ω z * U t ω w - integratedCovariance X t ω z w) ∧
      ComplexLocalMartingale P F
        (fun t ω => U t ω z * star (U t ω w) - integratedCovariance X t ω z (star w)) := by
    obtain ⟨τ, hτ, hτtop, hcap⟩ := hloc z hz w hw
    choose V W hVm hWm hVp hWp hc he using fun N =>
      (hXN N).exists_progressive_finite_bracket_martingales hB hz hw
    have hwstar : (star w).im ≠ 0 := by
      simpa only [Complex.star_def, Complex.conj_im, neg_ne_zero] using ne_of_gt hw
    have hcont : ∀ᵐ ω ∂P,
        Continuous (fun t => U t ω z) ∧ Continuous (fun t => U t ω w) ∧
        Continuous (fun t => integratedCovariance X t ω z w) ∧
        Continuous (fun t => integratedCovariance X t ω z (star w)) := by
      filter_upwards [ha, hX.2] with ω hω hr
      have hI := fun s t => hr.2.1.intervalIntegrable_covarianceDensity_stieltjes
        (hr.1 0) hκ hρ hz hw s t
      exact ⟨continuous_timeSlice_of_continuousOn (f := fun t => U t ω) hω.2.1.1 hz,
        continuous_timeSlice_of_continuousOn (f := fun t => U t ω) hω.2.1.1 hw,
        (intervalIntegral.continuous_primitive (fun s t => (hI s t).1) 0).comp NNReal.continuous_coe,
        (intervalIntegral.continuous_primitive (fun s t => (hI s t).2) 0).comp NNReal.continuous_coe⟩
    have hconv : ∀ᵐ ω ∂P, ∀ t,
        Tendsto (fun N => finiteProgressiveBurgersNoise β (a N).labels (XN N) t ω z)
          atTop (𝓝 (U t ω z)) ∧
        Tendsto (fun N => finiteProgressiveBurgersNoise β (a N).labels (XN N) t ω w)
          atTop (𝓝 (U t ω w)) ∧
        Tendsto (fun N => finiteIntegratedCovariance (a N).labels (XN N) z w t ω)
          atTop (𝓝 (integratedCovariance X t ω z w)) ∧
        Tendsto (fun N => finiteIntegratedCovariance (a N).labels (XN N) z (star w) t ω)
          atTop (𝓝 (integratedCovariance X t ω z (star w))) := by
      filter_upwards [ha, hi] with ω hω hI
      intro t
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hpoint := hω.2.2.1.tendsto_at
          (show (t, z) ∈ (univ : Set Time) ×ˢ upperHalfPlane from ⟨mem_univ t, hz⟩)
        simpa only [U] using hpoint
      · have hpoint := hω.2.2.1.tendsto_at
          (show (t, w) ∈ (univ : Set Time) ×ˢ upperHalfPlane from ⟨mem_univ t, hw⟩)
        simpa only [U] using hpoint
      · simpa only [finiteIntegratedCovariance] using
          (hI z hz w hw t).1.tendsto_at (show t ∈ Icc (0 : Time) t from ⟨bot_le, le_rfl⟩)
      · simpa only [finiteIntegratedCovariance] using
          (hI z hz w hw t).2.tendsto_at (show t ∈ Icc (0 : Time) t from ⟨bot_le, le_rfl⟩)
    exact localMartingale_triple_of_common_stopped_fourth_moments
      (fun N => (hXN N).finiteProgressiveBurgersNoise_martingale hB hz)
      (fun N => (hXN N).ae_continuous_finiteProgressiveBurgersNoise hB hz)
      (fun N => progressiveVersion_isStronglyProgressive F _
        ((hXN N).stronglyAdapted_finiteBurgersNoise hz))
      (fun N => progressiveVersion_isStronglyProgressive F _
        ((hXN N).stronglyAdapted_finiteBurgersNoise hw))
      hVm hWm hVp hWp (fun N => (hc N).mono fun _ h => h.1)
      (fun N => (hc N).mono fun _ h => h.2)
      (fun N => (he N).mono fun _ h t => (h t).1)
      (fun N => (he N).mono fun _ h t => (h t).2)
      (hUp hz) (hUp hw)
      (integratedCovariance_isStronglyProgressive hXp hXr hκ hρ (ne_of_gt hz) (ne_of_gt hw))
      (integratedCovariance_isStronglyProgressive hXp hXr hκ hρ (ne_of_gt hz) hwstar)
      hcont hconv τ hτ hτtop hcap
  refine ⟨fun z hz => (hpair z hz z hz).1, ?_, ?_⟩
  · intro z hz w hw
    refine ⟨?_, (hpair z hz w hw).2⟩
    filter_upwards [hX.2] with ω hω
    intro t w' hw'
    have hI := hω.2.1.intervalIntegrable_covarianceDensity_stieltjes (hω.1 0) hκ hρ hz hw 0 t
    rcases (Set.mem_insert_iff.mp hw') with h | h
    · simpa only [h] using hI.1
    · simpa only [Set.mem_singleton_iff.mp h] using hI.2
  · filter_upwards [ha] with ω hω
    exact ⟨hω.2.1, hω.1, hω.2.2.2⟩

/-- Version-selection wrapper with the solution assumptions. The
extra input is precisely `CommonBurgersLocalization` for the finite sequence. -/
theorem RegularDysonSolution.exists_burgersEquation_of_common_stopped_fourth_moments
    {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω} {κ ρ p γ : ℝ} {x₀ : ℤ → ℝ}
    (hX : RegularDysonSolution P F B β κ ρ p γ x₀ X)
    (hStrong : StrongFor P B X) (hp : 0 ≤ p)
    (h₀ : RegularGaps κ ρ p (realGaps x₀))
    (hB : BrownianFamily P F B)
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hlim : CoupledLimit P a XN X γ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hloc : CommonBurgersLocalization P F β a XN) :
    ∃ Y : Particles Ω, ∃ U : Time → Ω → ℂ → ℂ,
      RegularDysonSolution P F B β κ ρ p γ x₀ Y ∧ StrongFor P B Y ∧
      (∀ᵐ ω ∂P, ∀ i t, Y i t ω = X i t ω) ∧
      CoupledLimit P a XN Y γ ∧ BurgersEquation P F β γ Y U := by
  let Y := InfiniteDyson.regularParticleVersion κ ρ p x₀ X
  have hY : RegularDysonSolution P F B β κ ρ p γ x₀ Y := hX.regularParticleVersion hp
  have hYlim : CoupledLimit P a XN Y γ := hlim.regularParticleVersion x₀
    (hX.2.mono fun _ h => h.1) (hX.2.mono fun _ h => h.2.1)
  refine ⟨Y, progressiveBurgersNoiseLimit β (fun N => (a N).labels) XN,
    hY, hStrong.regularParticleVersion hp x₀, ?_, hYlim, ?_⟩
  · exact regularParticleVersion_indistinguishable x₀ X
      (hX.2.mono fun _ h => h.1) (hX.2.mono fun _ h t => h.2.1.regularGaps_at t)
  · exact burgersEquation_of_common_stopped_fourth_moments hB hXN hY hYlim
      (regularParticleVersion_isStronglyProgressive F hp x₀ X hX.1)
      (regularParticleVersion_regular h₀ X) hκ hρ hloc

end
end InfiniteDyson
