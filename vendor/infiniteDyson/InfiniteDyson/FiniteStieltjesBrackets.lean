module

public import InfiniteDyson.FiniteStieltjesProcess

/-! Both finite stochastic Stieltjes covariations in Assiotis–Li,
arXiv:2609.26386v1, Lemma 8.22, (8.67)–(8.71). The martingale versions below
use the original filtration and agree with the actual compensators on one
probability-one event for all times. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InfiniteDyson

noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration Time m} {B X : Particles Ω} {β : ℝ} {I : Finset ℤ} {x : ℤ → ℝ}

omit [IsProbabilityMeasure P] in
/-- Finite Cauchy–Schwarz controls the second moment of a driver sum. -/
theorem integral_sq_fintype_sum_le {ι : Type*} [Fintype ι]
    (J : ι → Ω → ℝ) (hJ : ∀ j, MemLp (J j) 2 P) (A : ι → ℝ)
    (hA : ∀ j, (∫ ω, J j ω ^ 2 ∂P) ≤ A j) :
    (∫ ω, (∑ j, J j ω) ^ 2 ∂P) ≤ (Fintype.card ι : ℝ) * ∑ j, A j := by
  have hsum : MemLp (fun ω => ∑ j, J j ω) 2 P :=
    memLp_finsetSum Finset.univ (fun j _ => hJ j)
  calc
    _ ≤ ∫ ω, (Fintype.card ι : ℝ) * ∑ j, J j ω ^ 2 ∂P := by
      apply integral_mono hsum.integrable_sq
        ((integrable_finsetSum _ fun j _ => (hJ j).integrable_sq).const_mul _)
      intro ω
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : ι => (1 : ℝ)) (fun j => J j ω)
    _ = (Fintype.card ι : ℝ) * ∑ j, ∫ ω, J j ω ^ 2 ∂P := by
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hJ j).integrable_sq)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hA j)) (by positivity)

/-- Each finite projected Stieltjes noise has finite second moment. -/
theorem FiniteDysonSolution.finiteResolventItoComponent_memLp
    (hB : BrownianFamily P F B) (hX : FiniteDysonSolution P F B β I x X)
    (L : ℂ →L[ℝ] ℝ) {z : ℂ} (hz : z ∈ upperHalfPlane) (T : Time) :
    MemLp (hX.finiteResolventItoComponent hB L hz T) 2 P := by
  exact memLp_finsetSum Finset.univ (fun i _ =>
    (hX.projected_resolvent_ito hB i.property L hz).2.1 T)

/-- The finite-component moment cap is derived from bounded scalar Itô
coefficients and Cauchy–Schwarz, rather than supplied as a stochastic premise. -/
theorem FiniteDysonSolution.finiteResolventItoComponent_second_moment_cap
    (hB : BrownianFamily P F B) (hX : FiniteDysonSolution P F B β I x X)
    (L : ℂ →L[ℝ] ℝ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ∀ T, ∃ A : ℝ≥0, ∀ s, s ≤ T →
      (∫ ω, hX.finiteResolventItoComponent hB L hz s ω ^ 2 ∂P) ≤ (A : ℝ) := by
  let C : ℝ≥0 := ⟨‖L‖ * z.im⁻¹ ^ 2, by positivity⟩
  have hb (i : I) : ∀ᵐ ω ∂P, ∀ t, ‖projectedResolventNoise X i L z t ω‖ ≤ (C : ℝ) :=
    Eventually.of_forall fun ω t => norm_projectedResolventNoise_le X i L hz t ω
  intro T
  refine ⟨(Fintype.card I : ℝ≥0) * ∑ _i : I, C ^ 2 * T, ?_⟩
  intro s hs
  have hcap (i : I) : (∫ ω, hX.projectedResolventIto hB i.property L hz s ω ^ 2 ∂P) ≤
      (C : ℝ) ^ 2 * T := by
    apply (continuousLocalIto_energy_le_of_bounded (hB.1 i).1 F (hB.stronglyAdapted i)
      (hB.increment_indep_past i) (projectedResolventNoise X i L z)
      (hX.projectedResolventNoise_adapted i.property L hz)
      (hX.ae_continuous_projectedResolventNoise i.property L hz) C s (hb i)).trans
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (sq_nonneg _)
  have he := integral_sq_fintype_sum_le
    (fun i : I => hX.projectedResolventIto hB i.property L hz s)
    (fun i => (hX.projected_resolvent_ito hB i.property L hz).2.1 s)
    (fun _ => (C : ℝ) ^ 2 * T) hcap
  simpa only [finiteResolventItoComponent, NNReal.coe_mul, NNReal.coe_sum,
    NNReal.coe_pow, NNReal.coe_natCast] using he

/-- Real projected bracket witnesses, with every finite-sum L² obligation
proved from the bounded resolvent coefficients. -/
theorem FiniteDysonSolution.exists_projected_stieltjes_product_martingale
    (hB : BrownianFamily P F B) (hX : FiniteDysonSolution P F B β I x X)
    (L M : ℂ →L[ℝ] ℝ) {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    ∃ V : Time → Ω → ℝ, Martingale V F P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => V t ω)) ∧
      ∀ᵐ ω ∂P, ∀ T,
        V T ω = hX.finiteResolventItoComponent hB L hz T ω *
          hX.finiteResolventItoComponent hB M hw T ω -
          ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ i : I,
            projectedResolventNoise X i L z r.toNNReal ω *
              projectedResolventNoise X i M w r.toNNReal ω := by
  let K := fun i : I => projectedResolventNoise X i L z
  let H := fun i : I => projectedResolventNoise X i M w
  let C : ℝ≥0 := ⟨‖L‖ * z.im⁻¹ ^ 2, by positivity⟩
  let D : ℝ≥0 := ⟨‖M‖ * w.im⁻¹ ^ 2, by positivity⟩
  have hKa := fun i : I => hX.projectedResolventNoise_adapted i.property L hz
  have hHa := fun i : I => hX.projectedResolventNoise_adapted i.property M hw
  have hKc := fun i : I => hX.ae_continuous_projectedResolventNoise i.property L hz
  have hHc := fun i : I => hX.ae_continuous_projectedResolventNoise i.property M hw
  have hXI (S) :
      (fun ω => hX.finiteResolventItoComponent hB L hz S ω -
        hX.finiteResolventItoComponent hB L hz 0 ω) =ᵐ[P] fun ω => ∑ i : I,
          continuousLocalIto (hB.1 i).1 F (hB.stronglyAdapted i) (hB.increment_indep_past i)
            (K i) (hKa i) (hKc i) S ω := by
    filter_upwards [hX.finiteResolventItoComponent_ae hB L hz] with ω hω
    rw [hω.2, sub_zero]
    rfl
  have hYI (S) :
      (fun ω => hX.finiteResolventItoComponent hB M hw S ω -
        hX.finiteResolventItoComponent hB M hw 0 ω) =ᵐ[P] fun ω => ∑ i : I,
          continuousLocalIto (hB.1 i).1 F (hB.stronglyAdapted i) (hB.increment_indep_past i)
            (H i) (hHa i) (hHc i) S ω := by
    filter_upwards [hX.finiteResolventItoComponent_ae hB M hw] with ω hω
    rw [hω.2, sub_zero]
    rfl
  obtain ⟨V, hVm, hVc, hVe⟩ := exists_compensated_product_martingale_of_uniform_second_moments
    (fun i : I => B i) (fun i => (hB.1 i).1) F
    (fun i => hB.stronglyAdapted i) (fun i => hB.increment_indep_past i)
    (fun i j hij s t _ => hB.increments_indep (fun he => hij (Subtype.ext he)) s t)
    (fun i j _ => hB.pair_increment_indep_past i j)
    (hX.finiteResolventItoComponent hB L hz) (hX.finiteResolventItoComponent hB M hw)
    (hX.finiteResolventItoComponent_martingale hB L hz).stronglyAdapted
    (hX.finiteResolventItoComponent_martingale hB M hw).stronglyAdapted
    ((hX.finiteResolventItoComponent_ae hB L hz).mono fun _ h => h.1)
    ((hX.finiteResolventItoComponent_ae hB M hw).mono fun _ h => h.1)
    K H hKa hHa hKc hHc (fun _ => C) (fun _ => D)
    (fun i => Eventually.of_forall fun ω t => norm_projectedResolventNoise_le X i L hz t ω)
    (fun i => Eventually.of_forall fun ω t => norm_projectedResolventNoise_le X i M hw t ω)
    hXI hYI
    (hX.finiteResolventItoComponent_memLp hB L hz)
    (hX.finiteResolventItoComponent_memLp hB M hw)
    (hX.finiteResolventItoComponent_second_moment_cap hB L hz)
    (hX.finiteResolventItoComponent_second_moment_cap hB M hw)
  refine ⟨V, hVm, hVc, ?_⟩
  filter_upwards [hVe, hX.finiteResolventItoComponent_ae hB L hz,
    hX.finiteResolventItoComponent_ae hB M hw] with ω hv hl hm
  simpa only [hl.2, hm.2, zero_mul, sub_zero] using hv

/-- Reflection of a real-pole resolvent, used in the Hermitian bracket. -/
theorem resolvent_star (a : ℝ) (z : ℂ) :
    resolvent a (star z) = star (resolvent a z) := by
  simp [resolvent]

/-- The reflected spectral argument has no real pole. -/
theorem real_sub_star_ne_zero_of_mem_upperHalfPlane (a : ℝ) {z : ℂ}
    (hz : z ∈ upperHalfPlane) : (a : ℂ) - star z ≠ 0 := by
  intro h
  apply real_sub_ne_zero_of_mem_upperHalfPlane a hz
  simpa using congrArg star h

/-- The bilinear finite bracket density is the sum of products of the two
complex Brownian coefficients, as in (8.67)–(8.71). -/
theorem covarianceDensity_finiteStieltjes_eq_noise_sum (J : Finset ℤ) (q : ℤ → ℝ)
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    covarianceDensity (finiteStieltjes J q) z w =
      ∑ i : J, (-(resolvent (q i) z ^ 2)) * (-(resolvent (q i) w ^ 2)) := by
  rw [covarianceDensity_finiteStieltjes J q
    (fun i _ => real_sub_ne_zero_of_mem_upperHalfPlane (q i) hz)
    (fun i _ => real_sub_ne_zero_of_mem_upperHalfPlane (q i) hw)]
  simp only [neg_mul_neg]
  exact (Finset.sum_attach J _).symm

/-- The Hermitian finite bracket uses the reflected branch of the covariance density, rather than a separate density definition. -/

theorem covarianceDensity_finiteStieltjes_reflected_eq_noise_sum
    (J : Finset ℤ) (q : ℤ → ℝ) {z w : ℂ}
    (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    covarianceDensity (finiteStieltjes J q) z (star w) =
      ∑ i : J, (-(resolvent (q i) z ^ 2)) * star (-(resolvent (q i) w ^ 2)) := by
  rw [covarianceDensity_finiteStieltjes J q
    (fun i _ => real_sub_ne_zero_of_mem_upperHalfPlane (q i) hz)
    (fun i _ => real_sub_star_ne_zero_of_mem_upperHalfPlane (q i) hw)]
  simp only [resolvent_star, star_neg, star_pow, neg_mul_neg]
  exact (Finset.sum_attach J _).symm

/-- Exact bilinear diagonal value of the finite density. -/
theorem covarianceDensity_finiteStieltjes_diagonal (J : Finset ℤ) (q : ℤ → ℝ)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    covarianceDensity (finiteStieltjes J q) z z = ∑ i ∈ J, resolvent (q i) z ^ 4 := by
  rw [covarianceDensity_finiteStieltjes J q
    (fun i _ => real_sub_ne_zero_of_mem_upperHalfPlane (q i) hz)
    (fun i _ => real_sub_ne_zero_of_mem_upperHalfPlane (q i) hz)]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact nonnegative Hermitian diagonal value in the finite bracket. -/
theorem covarianceDensity_finiteStieltjes_reflected_diagonal (J : Finset ℤ) (q : ℤ → ℝ)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    covarianceDensity (finiteStieltjes J q) z (star z) =
      ((∑ i ∈ J, ‖resolvent (q i) z‖ ^ 4 : ℝ) : ℂ) := by
  rw [covarianceDensity_finiteStieltjes J q
    (fun i _ => real_sub_ne_zero_of_mem_upperHalfPlane (q i) hz)
    (fun i _ => real_sub_star_ne_zero_of_mem_upperHalfPlane (q i) hz), Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [resolvent_star, ← mul_pow, Complex.star_def, Complex.mul_conj']
  push_cast
  ring

/-- Continuity of the finite covariance density along continuous
active real particle paths, for any two spectral arguments away from real poles. -/
theorem continuous_covarianceDensity_finiteStieltjes (J : Finset ℤ)
    (q : Time → ℤ → ℝ) (hc : ∀ i ∈ J, Continuous (fun t => q t i))
    {z w : ℂ} (hz : ∀ a : ℝ, (a : ℂ) - z ≠ 0) (hw : ∀ a : ℝ, (a : ℂ) - w ≠ 0) :
    Continuous (fun t => covarianceDensity (finiteStieltjes J (q t)) z w) := by
  have hr (v : ℂ) (hv : ∀ a : ℝ, (a : ℂ) - v ≠ 0) (i : ℤ) (hi : i ∈ J) :
      Continuous (fun t => resolvent (q t i) v) :=
    ((Complex.continuous_ofReal.comp (hc i hi)).sub continuous_const).inv₀ (fun t => hv (q t i))
  have he : (fun t => covarianceDensity (finiteStieltjes J (q t)) z w) =
      fun t => ∑ i ∈ J, resolvent (q t i) z ^ 2 * resolvent (q t i) w ^ 2 :=
    funext fun t => covarianceDensity_finiteStieltjes J (q t)
      (fun i _ => hz (q t i)) (fun i _ => hw (q t i))
  rw [he]
  exact continuous_finsetSum J fun i hi => ((hr z hz i hi).pow 2).mul ((hr w hw i hi).pow 2)

omit [IsProbabilityMeasure P] in
/-- Both finite densities have pathwise integrals on every pair of real
endpoints, simultaneously. This supplies the bracket-integrability obligation. -/
theorem FiniteDysonSolution.ae_intervalIntegrable_finite_covariance
    (hX : FiniteDysonSolution P F B β I x X) {z w : ℂ}
    (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r : ℝ =>
        covarianceDensity (finiteStieltjes I (fun i => X i r.toNNReal ω)) z w) volume s t ∧
      IntervalIntegrable (fun r : ℝ =>
        covarianceDensity (finiteStieltjes I (fun i => X i r.toNNReal ω)) z (star w)) volume s t := by
  filter_upwards [hX.2] with ω hω
  intro s t
  have hc := fun i hi => hω.1 i hi
  exact ⟨((continuous_covarianceDensity_finiteStieltjes I (fun u i => X i u ω) hc
    (fun a => real_sub_ne_zero_of_mem_upperHalfPlane a hz)
    (fun a => real_sub_ne_zero_of_mem_upperHalfPlane a hw)).comp
      continuous_real_toNNReal).intervalIntegrable s t,
    ((continuous_covarianceDensity_finiteStieltjes I (fun u i => X i u ω) hc
    (fun a => real_sub_ne_zero_of_mem_upperHalfPlane a hz)
    (fun a => real_sub_star_ne_zero_of_mem_upperHalfPlane a hw)).comp
      continuous_real_toNNReal).intervalIntegrable s t⟩

omit [IsProbabilityMeasure P] in
/-- Continuity of each real projected bracket density. -/
theorem FiniteDysonSolution.ae_continuous_projected_covariance
    (hX : FiniteDysonSolution P F B β I x X) (L M : ℂ →L[ℝ] ℝ)
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    ∀ᵐ ω ∂P, Continuous (fun t => ∑ i : I,
      projectedResolventNoise X i L z t ω * projectedResolventNoise X i M w t ω) := by
  filter_upwards [ae_all_iff.2 (fun i : I => hX.ae_continuous_projectedResolventNoise i.property L hz),
    ae_all_iff.2 (fun i : I => hX.ae_continuous_projectedResolventNoise i.property M hw)]
    with ω hl hm
  exact continuous_finsetSum _ fun i _ => (hl i).mul (hm i)

/-- The real projected bracket density associated to the two Brownian coefficients. -/
def projectedStieltjesCovariance (J : Finset ℤ) (Y : Particles Ω)
    (L M : ℂ →L[ℝ] ℝ) (z w : ℂ) (t : Time) (ω : Ω) : ℝ :=
  ∑ i : J, projectedResolventNoise Y i L z t ω * projectedResolventNoise Y i M w t ω

omit m in
/-- The four real covariance densities reconstruct the bilinear and
Hermitian branches of the finite complex covariance density. -/
theorem finite_covariance_components (J : Finset ℤ) (Y : Particles Ω)
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) (t : Time) (ω : Ω) :
    let C := covarianceDensity (finiteStieltjes J (fun i => Y i t ω)) z w
    let H := covarianceDensity (finiteStieltjes J (fun i => Y i t ω)) z (star w)
    let D := fun L M => projectedStieltjesCovariance J Y L M z w t ω
    C.re = D Complex.reCLM Complex.reCLM - D Complex.imCLM Complex.imCLM ∧
    C.im = D Complex.reCLM Complex.imCLM + D Complex.imCLM Complex.reCLM ∧
    H.re = D Complex.reCLM Complex.reCLM + D Complex.imCLM Complex.imCLM ∧
    H.im = D Complex.imCLM Complex.reCLM - D Complex.reCLM Complex.imCLM := by
  dsimp only
  rw [covarianceDensity_finiteStieltjes_eq_noise_sum J _ hz hw,
    covarianceDensity_finiteStieltjes_reflected_eq_noise_sum J _ hz hw]
  simp [projectedStieltjesCovariance, projectedResolventNoise,
    Complex.mul_re, Complex.mul_im,
    Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sub_eq_add_neg, add_comm]
  simp only [← map_pow (starRingEnd ℂ), Complex.conj_re, Complex.conj_im]
  simp [Finset.sum_neg_distrib]

omit [IsProbabilityMeasure P] in
/-- Real and imaginary parts commute with the actual finite bracket
integrals, including the reflected branch, on one event for every horizon. -/
theorem FiniteDysonSolution.ae_finite_covariance_integral_components
    (hX : FiniteDysonSolution P F B β I x X) {z w : ℂ}
    (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    ∀ᵐ ω ∂P, ∀ T : Time,
      let C := ∫ r in (0 : ℝ)..(T : ℝ),
        covarianceDensity (finiteStieltjes I (fun i => X i r.toNNReal ω)) z w
      let H := ∫ r in (0 : ℝ)..(T : ℝ),
        covarianceDensity (finiteStieltjes I (fun i => X i r.toNNReal ω)) z (star w)
      let D := fun L M => ∫ r in Ioc (0 : ℝ) (T : ℝ),
        projectedStieltjesCovariance I X L M z w r.toNNReal ω
      C.re = D Complex.reCLM Complex.reCLM - D Complex.imCLM Complex.imCLM ∧
      C.im = D Complex.reCLM Complex.imCLM + D Complex.imCLM Complex.reCLM ∧
      H.re = D Complex.reCLM Complex.reCLM + D Complex.imCLM Complex.imCLM ∧
      H.im = D Complex.imCLM Complex.reCLM - D Complex.reCLM Complex.imCLM := by
  filter_upwards [hX.ae_intervalIntegrable_finite_covariance hz hw,
    hX.ae_continuous_projected_covariance Complex.reCLM Complex.reCLM hz hw,
    hX.ae_continuous_projected_covariance Complex.imCLM Complex.imCLM hz hw,
    hX.ae_continuous_projected_covariance Complex.reCLM Complex.imCLM hz hw,
    hX.ae_continuous_projected_covariance Complex.imCLM Complex.reCLM hz hw]
    with ω hc hrr hii hri hir
  intro T
  let C := fun r : ℝ => covarianceDensity (finiteStieltjes I (fun i => X i r.toNNReal ω)) z w
  let H := fun r : ℝ => covarianceDensity (finiteStieltjes I (fun i => X i r.toNNReal ω)) z (star w)
  let D := fun (L M : ℂ →L[ℝ] ℝ) (r : ℝ) =>
    projectedStieltjesCovariance I X L M z w r.toNNReal ω
  have hrr' : IntervalIntegrable (D Complex.reCLM Complex.reCLM) volume 0 (T : ℝ) :=
    (hrr.comp continuous_real_toNNReal).intervalIntegrable _ _
  have hii' : IntervalIntegrable (D Complex.imCLM Complex.imCLM) volume 0 (T : ℝ) :=
    (hii.comp continuous_real_toNNReal).intervalIntegrable _ _
  have hri' : IntervalIntegrable (D Complex.reCLM Complex.imCLM) volume 0 (T : ℝ) :=
    (hri.comp continuous_real_toNNReal).intervalIntegrable _ _
  have hir' : IntervalIntegrable (D Complex.imCLM Complex.reCLM) volume 0 (T : ℝ) :=
    (hir.comp continuous_real_toNNReal).intervalIntegrable _ _
  have hCre (r : ℝ) : (C r).re = D Complex.reCLM Complex.reCLM r - D Complex.imCLM Complex.imCLM r :=
    (finite_covariance_components I X hz hw r.toNNReal ω).1
  have hCim (r : ℝ) : (C r).im = D Complex.reCLM Complex.imCLM r + D Complex.imCLM Complex.reCLM r :=
    (finite_covariance_components I X hz hw r.toNNReal ω).2.1
  have hHre (r : ℝ) : (H r).re = D Complex.reCLM Complex.reCLM r + D Complex.imCLM Complex.imCLM r :=
    (finite_covariance_components I X hz hw r.toNNReal ω).2.2.1
  have hHim (r : ℝ) : (H r).im = D Complex.imCLM Complex.reCLM r - D Complex.reCLM Complex.imCLM r :=
    (finite_covariance_components I X hz hw r.toNNReal ω).2.2.2
  dsimp only
  constructor
  · change Complex.reCLM (∫ r in (0 : ℝ)..(T : ℝ), C r) = _
    rw [← Complex.reCLM.intervalIntegral_comp_comm (hc 0 T).1]
    change (∫ r in (0 : ℝ)..(T : ℝ), (C r).re) = _
    simp_rw [hCre]
    rw [intervalIntegral.integral_sub hrr' hii',
      intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_of_le T.coe_nonneg]
  constructor
  · change Complex.imCLM (∫ r in (0 : ℝ)..(T : ℝ), C r) = _
    rw [← Complex.imCLM.intervalIntegral_comp_comm (hc 0 T).1]
    change (∫ r in (0 : ℝ)..(T : ℝ), (C r).im) = _
    simp_rw [hCim]
    rw [intervalIntegral.integral_add hri' hir',
      intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_of_le T.coe_nonneg]
  constructor
  · change Complex.reCLM (∫ r in (0 : ℝ)..(T : ℝ), H r) = _
    rw [← Complex.reCLM.intervalIntegral_comp_comm (hc 0 T).2]
    change (∫ r in (0 : ℝ)..(T : ℝ), (H r).re) = _
    simp_rw [hHre]
    rw [intervalIntegral.integral_add hrr' hii',
      intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_of_le T.coe_nonneg]
  · change Complex.imCLM (∫ r in (0 : ℝ)..(T : ℝ), H r) = _
    rw [← Complex.imCLM.intervalIntegral_comp_comm (hc 0 T).2]
    change (∫ r in (0 : ℝ)..(T : ℝ), (H r).im) = _
    simp_rw [hHim]
    rw [intervalIntegral.integral_sub hir' hri',
      intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_of_le T.coe_nonneg]

private theorem continuous_complex_pair (f g : Time → ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => (⟨f t, g t⟩ : ℂ)) := by
  have hc := (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).const_mul Complex.I)
  convert hc using 1
  funext t
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- Both stochastic covariations of the finite Stieltjes noise, as actual
continuous complex martingale witnesses in the original filtration. The
witnesses equal the bilinear and Hermitian compensated products simultaneously
for all times on one probability-one event. All finite-sum energy bounds are
proved internally; no filtration completion or moment premise is added. -/
theorem FiniteDysonSolution.exists_finite_stieltjes_bracket_martingales
    (hB : BrownianFamily P F B) (hX : FiniteDysonSolution P F B β I x X)
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    ∃ V W : Time → Ω → ℂ, Martingale V F P ∧ Martingale W F P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => V t ω) ∧ Continuous (fun t => W t ω)) ∧
      ∀ᵐ ω ∂P, ∀ T : Time,
        V T ω = hX.finiteStieltjesIto hB hz T ω * hX.finiteStieltjesIto hB hw T ω -
          (∫ r in (0 : ℝ)..(T : ℝ),
            covarianceDensity (finiteStieltjes I (fun i => X i r.toNNReal ω)) z w) ∧
        W T ω = hX.finiteStieltjesIto hB hz T ω * star (hX.finiteStieltjesIto hB hw T ω) -
          (∫ r in (0 : ℝ)..(T : ℝ),
            covarianceDensity (finiteStieltjes I (fun i => X i r.toNNReal ω)) z (star w)) := by
  obtain ⟨R, hRm, hRc, hRe⟩ := hX.exists_projected_stieltjes_product_martingale hB
    Complex.reCLM Complex.reCLM hz hw
  obtain ⟨S, hSm, hSc, hSe⟩ := hX.exists_projected_stieltjes_product_martingale hB
    Complex.imCLM Complex.imCLM hz hw
  obtain ⟨A, hAm, hAc, hAe⟩ := hX.exists_projected_stieltjes_product_martingale hB
    Complex.reCLM Complex.imCLM hz hw
  obtain ⟨D, hDm, hDc, hDe⟩ := hX.exists_projected_stieltjes_product_martingale hB
    Complex.imCLM Complex.reCLM hz hw
  let V := fun t ω => (⟨R t ω - S t ω, A t ω + D t ω⟩ : ℂ)
  let W := fun t ω => (⟨R t ω + S t ω, D t ω - A t ω⟩ : ℂ)
  have hVm : Martingale V F P := by
    convert! martingale_complex_of_real (hRm.sub hSm) (hAm.add hDm) using 1
  have hWm : Martingale W F P := by
    convert! martingale_complex_of_real (hRm.add hSm) (hDm.sub hAm) using 1
  refine ⟨V, W, hVm, hWm, ?_, ?_⟩
  · filter_upwards [hRc, hSc, hAc, hDc] with ω hr hs ha hd
    exact ⟨continuous_complex_pair _ _ (hr.sub hs) (ha.add hd),
      continuous_complex_pair _ _ (hr.add hs) (hd.sub ha)⟩
  · filter_upwards [hRe, hSe, hAe, hDe,
      hX.ae_finite_covariance_integral_components hz hw] with ω hr hs ha hd hi
    intro T
    have hrT := hr T
    have hsT := hs T
    have haT := ha T
    have hdT := hd T
    have hiT := hi T
    dsimp only at hiT
    simp only [projectedStieltjesCovariance, Complex.star_def] at hiT
    constructor
    · apply Complex.ext
      · simp only [V, finiteStieltjesIto, Complex.sub_re, Complex.mul_re]
        rw [hrT, hsT, hiT.1]
        ring
      · simp only [V, finiteStieltjesIto, Complex.sub_im, Complex.mul_im]
        rw [haT, hdT, hiT.2.1]
        ring
    · apply Complex.ext
      · simp only [W, finiteStieltjesIto, Complex.sub_re, Complex.mul_re,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        rw [hrT, hsT, hiT.2.2.1]
        ring
      · simp only [W, finiteStieltjesIto, Complex.sub_im, Complex.mul_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        rw [hdT, haT, hiT.2.2.2]
        ring

/-- On the Hermitian diagonal, the real bracket compensates the squared
modulus of the finite Stieltjes noise, with density exactly the sum of fourth
powers of resolvent norms. -/
theorem FiniteDysonSolution.exists_finite_stieltjes_norm_sq_martingale
    (hB : BrownianFamily P F B) (hX : FiniteDysonSolution P F B β I x X)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ∃ V : Time → Ω → ℝ, Martingale V F P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => V t ω)) ∧
      ∀ᵐ ω ∂P, ∀ T : Time,
        V T ω = ‖hX.finiteStieltjesIto hB hz T ω‖ ^ 2 -
          ∫ r in (0 : ℝ)..(T : ℝ), ∑ i ∈ I, ‖resolvent (X i r.toNNReal ω) z‖ ^ 4 := by
  obtain ⟨_, W, _, hWm, hWc, hWe⟩ := hX.exists_finite_stieltjes_bracket_martingales hB hz hz
  refine ⟨fun t ω => (W t ω).re,
    MatrixBougerol.CharacteristicIncrementLaw.martingale_continuousLinearMap F W hWm Complex.reCLM,
    hWc.mono (fun _ h => Complex.continuous_re.comp h.2), ?_⟩
  filter_upwards [hWe, hX.ae_intervalIntegrable_finite_covariance hz hz] with ω he hc
  intro T
  have hnorm (a : ℂ) : (a * star a).re = ‖a‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hI :
      (∫ r in (0 : ℝ)..(T : ℝ),
        covarianceDensity (finiteStieltjes I (fun i => X i r.toNNReal ω)) z (star z)).re =
      ∫ r in (0 : ℝ)..(T : ℝ), ∑ i ∈ I, ‖resolvent (X i r.toNNReal ω) z‖ ^ 4 := by
    change Complex.reCLM (∫ r in (0 : ℝ)..(T : ℝ),
      covarianceDensity (finiteStieltjes I (fun i => X i r.toNNReal ω)) z (star z)) = _
    rw [← Complex.reCLM.intervalIntegral_comp_comm (hc 0 T).2]
    apply intervalIntegral.integral_congr
    intro r _
    change (covarianceDensity (finiteStieltjes I (fun i => X i r.toNNReal ω)) z (star z)).re = _
    simpa only [Complex.ofReal_re] using congrArg Complex.re
      (covarianceDensity_finiteStieltjes_reflected_diagonal I (fun i => X i r.toNNReal ω) hz)
  have h := congrArg Complex.re (he T).2
  simpa only [Complex.sub_re, hnorm, hI] using h

end
end InfiniteDyson
