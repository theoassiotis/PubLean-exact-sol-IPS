module

public import ExactSolIPS.LocalMartingaleMean
public import ExactSolIPS.PolynomialDynkin

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace ExactSolIPS

noncomputable section

def pathPolynomial {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1)
    (f : Polynomial ℂ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  f.eval (P.path t ω 0 : ℂ)

/-- An integrable envelope for polynomial tests, on each compact time horizon.
This is a sufficient moment input for dominated removal of localization. -/
def PolynomialPathEnvelope {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1) : Prop :=
  ∀ (f : Polynomial ℂ) (T : ℝ≥0), ∃ G : Ω → ℝ, Integrable G P.law ∧
    ∀ᵐ ω ∂P.law, ∀ t ≤ T, ‖pathPolynomial P f t ω‖ ≤ G ω

/-- The local martingale furnished by localized Itô for a polynomial test. -/
def localDynkinResidual {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1)
    (C₀ : Coefficients) (f : Polynomial ℂ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  pathPolynomial P f t ω -
    ∫ s in (0 : ℝ)..(t : ℝ), pathPolynomial P (polynomialGenerator C₀ f) s.toNNReal ω

/-- The localized stochastic generator identity, stated for real and imaginary
parts to use the project's real local martingale predicate. -/
def HasPolynomialLocalDynkin {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1)
    (C₀ : Coefficients) : Prop :=
  ∀ f : Polynomial ℂ,
    IsLocalMartingale P.law P.filtration (fun t ω => (localDynkinResidual P C₀ f t ω).re) ∧
    IsLocalMartingale P.law P.filtration (fun t ω => (localDynkinResidual P C₀ f t ω).im)

theorem pathPolynomial_stronglyMeasurable {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1)
    (f : Polynomial ℂ) (t : ℝ≥0) : StronglyMeasurable (pathPolynomial P f t) :=
  (polynomial_test_continuous f).comp_stronglyMeasurable
    ((P.adapted t).mono (P.filtration.le t))

/-- On a bounded state range, the compact-time envelope is deterministic.
This applies to a scalar process with two finite physical endpoints. -/
theorem polynomialPathEnvelope_of_bounded_path {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1)
    {a b : ℝ} (hRange : ∀ᵐ ω ∂P.law, ∀ t, P.path t ω 0 ∈ Icc a b) :
    PolynomialPathEnvelope P := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  intro f T
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (f.continuous.comp Complex.continuous_ofReal).continuousOn
  exact ⟨fun _ => G, integrable_const G, hRange.mono fun ω hω t _ => hG _ (hω t)⟩

theorem PolynomialPathEnvelope.integrable {Ω : Type*} [MeasurableSpace Ω] {P : Process Ω 1}
    (h : PolynomialPathEnvelope P) (f : Polynomial ℂ) (t : ℝ≥0) :
    Integrable (pathPolynomial P f t) P.law := by
  obtain ⟨G, hG, hBound⟩ := h f t
  exact hG.mono' (pathPolynomial_stronglyMeasurable P f t).aestronglyMeasurable
    (hBound.mono fun _ hω => hω t le_rfl)

theorem PolynomialPathEnvelope.continuous_mean {Ω : Type*} [MeasurableSpace Ω] {P : Process Ω 1}
    (h : PolynomialPathEnvelope P) (f : Polynomial ℂ) :
    Continuous (fun t : ℝ => ∫ ω, pathPolynomial P f t.toNNReal ω ∂P.law) := by
  rw [continuous_iff_continuousAt]
  intro t
  let T := t.toNNReal + 1
  obtain ⟨G, hG, hBound⟩ := h f T
  have ht : t.toNNReal < T := lt_add_of_pos_right _ zero_lt_one
  have hNear : ∀ᶠ s : ℝ in 𝓝 t, s.toNNReal ≤ T := by
    have H : ∀ᶠ s : ℝ in 𝓝 t, s.toNNReal < T :=
      continuous_real_toNNReal.continuousAt.tendsto (Iio_mem_nhds ht)
    exact H.mono fun _ h => le_of_lt h
  exact tendsto_integral_filter_of_dominated_convergence G
    (Eventually.of_forall fun s => (pathPolynomial_stronglyMeasurable P f s.toNNReal).aestronglyMeasurable)
    (hNear.mono fun s hs => hBound.mono fun _ hω => hω s.toNNReal hs)
    hG (P.continuous.mono fun ω hω =>
      (((polynomial_test_continuous f).comp hω).comp continuous_real_toNNReal).tendsto t)

private theorem pathPolynomial_joint_aeStronglyMeasurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Process Ω 1) (f : Polynomial ℂ) (ν : Measure ℝ) :
    AEStronglyMeasurable (fun s : ℝ × Ω => pathPolynomial P f s.1.toNNReal s.2) (ν.prod P.law) := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  have hBad : P.law {ω | ¬ Continuous (fun t => P.path t ω)} = 0 := ae_iff.mp P.continuous
  obtain ⟨S, hSub, hS, hNull⟩ := exists_measurable_superset_of_null hBad
  classical
  let Y : ℝ → Ω → ℂ := fun s => Sᶜ.indicator (pathPolynomial P f s.toNNReal)
  have hFixed (s : ℝ) : StronglyMeasurable (Y s) :=
    (pathPolynomial_stronglyMeasurable P f s.toNNReal).indicator hS.compl
  have hPoint (ω : Ω) : Continuous (fun s : ℝ => Y s ω) := by
    by_cases hω : ω ∈ S
    · simpa only [Y, indicator_of_notMem (notMem_compl_iff.mpr hω)] using
        (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
    · have hω' : Continuous (fun t => P.path t ω) := by
        by_contra hn
        exact hω (hSub hn)
      simp only [Y, indicator_of_mem (mem_compl hω)]
      exact ((polynomial_test_continuous f).comp hω').comp continuous_real_toNNReal
  have hMeas := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hPoint hFixed
  apply hMeas.aestronglyMeasurable.congr
  have hGood : ∀ᵐ ω ∂P.law, ω ∈ Sᶜ := compl_mem_ae_iff.mpr hNull
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ν) (ν := P.law)).ae hGood] with z hz
  exact indicator_of_mem hz _

theorem PolynomialPathEnvelope.integral_interval_swap
    {Ω : Type*} [MeasurableSpace Ω] {P : Process Ω 1}
    (h : PolynomialPathEnvelope P) (f : Polynomial ℂ) (T : ℝ≥0) :
    Integrable (fun ω => ∫ s in (0 : ℝ)..(T : ℝ), pathPolynomial P f s.toNNReal ω) P.law ∧
    (∫ ω, (∫ s in (0 : ℝ)..(T : ℝ), pathPolynomial P f s.toNNReal ω) ∂P.law) =
      ∫ s in (0 : ℝ)..(T : ℝ), ∫ ω, pathPolynomial P f s.toNNReal ω ∂P.law := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  let ν : Measure ℝ := volume.restrict (Ioc 0 (T : ℝ))
  obtain ⟨G, hG, hBound⟩ := h f T
  have hProd : Integrable (fun z : ℝ × Ω => pathPolynomial P f z.1.toNNReal z.2)
      (ν.prod P.law) := by
    refine (hG.comp_snd ν).mono' (pathPolynomial_joint_aeStronglyMeasurable P f ν) ?_
    have hTime : ∀ᵐ s ∂ν, s ∈ Ioc 0 (T : ℝ) := ae_restrict_mem measurableSet_Ioc
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := P.law)).ae hTime,
      (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := P.law)).ae hBound] with z hz hω
    exact hω _ (Real.toNNReal_le_iff_le_coe.mpr hz.2)
  refine ⟨?_, ?_⟩
  · simpa only [intervalIntegral.integral_of_le T.coe_nonneg] using hProd.integral_prod_right
  · simp only [intervalIntegral.integral_of_le T.coe_nonneg]
    exact (integral_integral_swap hProd).symm

/-- The envelope controlling the two terms of the Dynkin residual. -/
private theorem localDynkinResidual_bound {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1)
    (C₀ : Coefficients) (f : Polynomial ℂ) (T : ℝ≥0) (G H : Ω → ℝ)
    (hG : ∀ᵐ ω ∂P.law, ∀ t ≤ T, ‖pathPolynomial P f t ω‖ ≤ G ω)
    (hH : ∀ᵐ ω ∂P.law, ∀ t ≤ T, ‖pathPolynomial P (polynomialGenerator C₀ f) t ω‖ ≤ H ω) :
    ∀ᵐ ω ∂P.law, ∀ t ≤ T, ‖localDynkinResidual P C₀ f t ω‖ ≤ G ω + (T : ℝ) * H ω := by
  filter_upwards [hG, hH] with ω hg hh
  intro t ht
  have hHnonneg : 0 ≤ H ω := (norm_nonneg _).trans (hh 0 zero_le)
  have hIntegral :
      ‖∫ s in (0 : ℝ)..(t : ℝ), pathPolynomial P (polynomialGenerator C₀ f) s.toNNReal ω‖
        ≤ H ω * (t : ℝ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := (t : ℝ)) (C := H ω)
      (f := fun s => pathPolynomial P (polynomialGenerator C₀ f) s.toNNReal ω)
      (fun s hs => ?_)
    · simpa only [sub_zero, abs_of_nonneg t.coe_nonneg] using h
    · rw [uIoc_of_le t.coe_nonneg] at hs
      exact hh s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht)
  unfold localDynkinResidual
  calc
    _ ≤ ‖pathPolynomial P f t ω‖ +
        ‖∫ s in (0 : ℝ)..(t : ℝ), pathPolynomial P (polynomialGenerator C₀ f) s.toNNReal ω‖ :=
      norm_sub_le _ _
    _ ≤ G ω + H ω * (t : ℝ) := add_le_add (hg t ht) hIntegral
    _ ≤ _ := by
      rw [mul_comm (T : ℝ)]
      have htR : (t : ℝ) ≤ (T : ℝ) := ht
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htR hHnonneg)

/-- The stopped Itô residual has constant expectation after localization is
removed. This supplies the polynomial expectation equation along the path. -/
theorem integral_pathPolynomial_dynkin {Ω : Type*} [MeasurableSpace Ω]
    {P : Process Ω 1} {C₀ : Coefficients}
    (hEnvelope : PolynomialPathEnvelope P) (hLocal : HasPolynomialLocalDynkin P C₀)
    (f : Polynomial ℂ) (T : ℝ≥0) :
    (∫ ω, pathPolynomial P f T ω ∂P.law) =
      (∫ ω, pathPolynomial P f 0 ω ∂P.law) +
      ∫ s in (0 : ℝ)..(T : ℝ), ∫ ω, pathPolynomial P (polynomialGenerator C₀ f) s.toNNReal ω ∂P.law := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  obtain ⟨G, hG, hGBound⟩ := hEnvelope f T
  obtain ⟨H, hH, hHBound⟩ := hEnvelope (polynomialGenerator C₀ f) T
  have hEnvelopeResidual : Integrable (fun ω => G ω + (T : ℝ) * H ω) P.law :=
    hG.add (hH.const_mul (T : ℝ))
  have hBound := localDynkinResidual_bound P C₀ f T G H hGBound hHBound
  have hRe := (hLocal f).1.integral_eq_of_pathBound T hEnvelopeResidual
    (hBound.mono fun _ hω t ht => (RCLike.norm_re_le_norm _).trans (hω t ht))
  have hIm := (hLocal f).2.integral_eq_of_pathBound T hEnvelopeResidual
    (hBound.mono fun _ hω t ht => (RCLike.norm_im_le_norm _).trans (hω t ht))
  have hInt (t : ℝ≥0) : Integrable (localDynkinResidual P C₀ f t) P.law :=
    (hEnvelope.integrable f t).sub
      (hEnvelope.integral_interval_swap (polynomialGenerator C₀ f) t).1
  have hMean : (∫ ω, localDynkinResidual P C₀ f T ω ∂P.law) =
      ∫ ω, localDynkinResidual P C₀ f 0 ω ∂P.law := by
    apply Complex.ext
    · exact (integral_re (hInt T)).symm.trans (hRe.trans (integral_re (hInt 0)))
    · exact (integral_im (hInt T)).symm.trans (hIm.trans (integral_im (hInt 0)))
  have hZero (ω : Ω) : localDynkinResidual P C₀ f 0 ω = pathPolynomial P f 0 ω := by
    simp [localDynkinResidual]
  simp_rw [hZero] at hMean
  unfold localDynkinResidual at hMean
  rw [integral_sub (hEnvelope.integrable f T)
    (hEnvelope.integral_interval_swap (polynomialGenerator C₀ f) T).1,
    (hEnvelope.integral_interval_swap (polynomialGenerator C₀ f) T).2] at hMean
  exact sub_eq_iff_eq_add.mp hMean

/-- Localized scalar Itô and an integrable polynomial path envelope imply
the exact forward moment hypothesis of Lemma 3.3 for the canonical law. -/
theorem ScalarTransitions.polynomialDynkinLaw_of_localDynkin
    {I : Interval} {C₀ : Coefficients} (p : ScalarTransitions I C₀)
    (hEnvelope : ∀ x ∈ I.carrier, PolynomialPathEnvelope (p.law x))
    (hLocal : ∀ x ∈ I.carrier, HasPolynomialLocalDynkin (p.law x) C₀) :
    PolynomialDynkinLaw p := by
  intro x hx f
  let P := p.law x
  have hStart : ∀ᵐ ω ∂P.law, P.path 0 ω 0 = x :=
    ((p.dynamics x hx).2).mono (fun _ h => h.1)
  have htMap (t : ℝ≥0) : Measure.map (P.path t) P.law = p.transition t (fun _ => x) :=
    (p.markov x hx).scalar_marginal p hx hStart t
  have hY (t : ℝ≥0) : Measurable (P.path t) :=
    (P.adapted t).measurable.mono (P.filtration.le t) le_rfl
  have hEq (t : ℝ) (g : Polynomial ℂ) :
      transitionMoment p x t g = ∫ ω, pathPolynomial P g t.toNNReal ω ∂P.law := by
    rw [transitionMoment, ← htMap]
    exact integral_map (hY t.toNNReal).aemeasurable
      (polynomial_test_continuous g).measurable.aestronglyMeasurable
  refine ⟨fun t => ?_, ?_, fun t ht => ?_⟩
  · rw [← htMap]
    exact (integrable_map_measure (polynomial_test_continuous f).measurable.aestronglyMeasurable
      (hY t).aemeasurable).mpr ((hEnvelope x hx).integrable f t)
  · simp_rw [hEq]
    exact (hEnvelope x hx).continuous_mean f
  · have h := integral_pathPolynomial_dynkin (P := P) (hEnvelope x hx) (hLocal x hx) f t.toNNReal
    have h₀ : (∫ ω, pathPolynomial P f 0 ω ∂P.law) = f.eval (x : ℂ) := by
      simpa only [Real.toNNReal_zero] using
        (hEq 0 f).symm.trans (transitionMoment_zero p x hx f)
    rw [h₀, Real.coe_toNNReal t ht] at h
    simp_rw [hEq]
    exact h

end
end ExactSolIPS
