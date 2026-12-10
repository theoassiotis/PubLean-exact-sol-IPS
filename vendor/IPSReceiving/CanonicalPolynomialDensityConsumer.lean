import ExactSolIPS.CompactStoppedDynkinBridge
import ActualPolynomialDensityConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularDensity

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal Topology Interval

noncomputable section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {N : ℕ} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}

/-- Lemma 3.3 for the canonical positive-time Lebesgue version constructed in
Interlacing Diffusions, with the exact generator at each IPS level. -/
theorem canonicalPolynomialDensityMoment_of_standing (h : Standing I C N) (i : Fin N)
    (H : LifetimeScalarKernelFamily (C.atLevel N (i.val + 1)).a
      (C.atLevel N (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t)
    (x : I.carrier) (f : Polynomial ℂ) :
    let R := scalarRegularOfPositive I (C.atLevel N (i.val + 1)) h.1
    let p := actualLifetimeRegularDensity H R hNull hc hk t x.val
    IntegrableOn (fun y => (p y : ℂ) * f.eval (y : ℂ)) I.carrier volume ∧
      (polynomialFlow (C.atLevel N (i.val + 1)) (t : ℂ) f).eval (x.val : ℂ) =
        ∫ y in I.carrier, (p y : ℂ) * f.eval (y : ℂ) := by
  let R := scalarRegularOfPositive I (C.atLevel N (i.val + 1)) h.1
  let p := actualLifetimeRegularDensity H R hNull hc hk t x.val
  have hProperties := actualLifetimeRegularDensity_properties H R hNull hc hk ht
  have hMeasured : AEMeasurable p volume := ((actualLifetimeRegularDensity_measurable H R hNull hc hk).comp
    (measurable_const.prodMk measurable_id :
      Measurable (fun y : ℝ => ((x, (⟨t, ht⟩ : {s : ℝ≥0 // 0 < s})), y)))).aemeasurable
  exact actualLevelPolynomialDensityMoment h i (H.interior x) p hMeasured
    (Eventually.of_forall fun y => hProperties.2.1 x y) (hProperties.1 x).2 f

#print axioms canonicalPolynomialDensityMoment_of_standing
