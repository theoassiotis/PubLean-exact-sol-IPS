import ExactSolIPS.CompactStoppedDynkinBridge
import CompactFamilyConsumer
import ScalarFellerConsumer
import InterlacingDiffusions.Analysis.ScalarDiffusionLifetimeLaw

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology Interval

noncomputable section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {C : Coefficients} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (S : ScalarInteriorFamily μ B hB F hBa hind C.a C.b E)

/-- The actual nonarriving scalar diffusion satisfies (33) for any of its
nonnegative Lebesgue density representatives. Positive-time density
identification can be obtained from the upstream lifetime kernel family. -/
theorem actualPolynomialDensityMoment (hInfinite : ∀ᵐ ω ∂μ, S.lifetime ω = ⊤)
    (hI : MeasurableSet I) (ha : ∀ z ∈ I, 0 ≤ C.a z) {t : ℝ≥0}
    (d : ℝ → ℝ) (hd : AEMeasurable d volume) (hn : 0 ≤ᵐ[volume] d)
    (hDensity : S.killedLaw t = volume.withDensity (fun y => ENNReal.ofReal (d y)))
    (f : Polynomial ℂ) :
    IntegrableOn (fun y => (d y : ℂ) * f.eval (y : ℂ)) I volume ∧
    (polynomialFlow C (t : ℂ) f).eval (x : ℂ) = ∫ y in I, (d y : ℂ) * f.eval (y : ℂ) := by
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => (S.clock n ω : WithTop ℝ≥0)
  have hCompact := gluedCompactStoppedDynkin S hInfinite ha
  have hFlow := integral_pathPolynomial_eq_polynomialFlow_of_compact_stops
    τ hCompact.1 hCompact.2 f (t := (t : ℝ)) t.coe_nonneg
  simp only [Real.toNNReal_coe] at hFlow
  have hSurvives : ∀ᵐ ω ∂μ, ω ∈ {ω | (t : WithTop ℝ≥0) < S.lifetime ω} := by
    filter_upwards [hInfinite] with ω hω
    rw [hω]
    exact WithTop.coe_lt_top t
  have hLaw : S.killedLaw t = Measure.map (S.path t) μ := by
    rw [Stochastic.ScalarInteriorFamily.killedLaw, Measure.restrict_eq_self_of_ae_mem hSurvives]
  have hMeas : Measurable (S.path t) := ((S.path_adapted t).mono (F.le t)).measurable
  have hInterior : ∀ᵐ ω ∂μ, S.path t ω ∈ I := by
    filter_upwards [S.path_mem_before_lifetime, hSurvives] with ω hω hs
    exact hω t hs
  have hSupport : ∀ᵐ y ∂(S.killedLaw t), y ∈ I := by
    rw [hLaw]
    exact (ae_map_iff (p := fun y => y ∈ I) hMeas.aemeasurable hI).2 hInterior
  have hDensI : S.killedLaw t = (volume.restrict I).withDensity (fun y => ENNReal.ofReal (d y)) := by
    calc
      _ = (S.killedLaw t).restrict I := (Measure.restrict_eq_self_of_ae_mem hSupport).symm
      _ = _ := by rw [hDensity, restrict_withDensity hI]
  have hdn : 0 ≤ᵐ[volume.restrict I] d := ae_restrict_of_ae hn
  have hWeight := polynomial_integral_withDensity (volume.restrict I) d hd.restrict hdn f
  rw [← hDensI] at hWeight
  let g : ℝ → ℂ := fun y => f.eval (y : ℂ)
  have hG : Continuous g := f.continuous.comp Complex.continuous_ofReal
  have hGMeasure : Integrable g (S.killedLaw t) := by
    rw [hLaw, integrable_map_measure (g := g) hG.aestronglyMeasurable hMeas.aemeasurable]
    exact hFlow.1
  refine ⟨hWeight.1.mp hGMeasure, ?_⟩
  calc
    _ = ∫ ω, g (S.path t ω) ∂μ := hFlow.2.symm
    _ = ∫ y, g y ∂(S.killedLaw t) := by
      rw [hLaw, integral_map hMeas.aemeasurable hG.aestronglyMeasurable]
    _ = _ := hWeight.2

/-- Lemma 3.3 on the actual upstream diffusion for each generator of
Definition 1.1, with the density identified by its actual marginal law. -/
theorem actualLevelPolynomialDensityMoment {J : Interval} {D : Coefficients} {N : ℕ}
    (h : Standing J D N) (i : Fin N) {z : ℝ} {H : ScalarInteriorExhaustion J.carrier z}
    (G : ScalarInteriorFamily μ B hB F hBa hind (D.atLevel N (i.val + 1)).a
      (D.atLevel N (i.val + 1)).b H) {t : ℝ≥0}
    (d : ℝ → ℝ) (hd : AEMeasurable d volume) (hn : 0 ≤ᵐ[volume] d)
    (hDensity : G.killedLaw t = volume.withDensity (fun y => ENNReal.ofReal (d y)))
    (f : Polynomial ℂ) :
    IntegrableOn (fun y => (d y : ℂ) * f.eval (y : ℂ)) J.carrier volume ∧
    (polynomialFlow (D.atLevel N (i.val + 1)) (t : ℂ) f).eval (z : ℂ) =
      ∫ y in J.carrier, (d y : ℂ) * f.eval (y : ℂ) :=
  actualPolynomialDensityMoment G (levelLifetime_eq_top_of_standing h i G)
    J.measurableSet_carrier (fun y hy => (h.1 y hy).le) d hd hn hDensity f

#print axioms actualPolynomialDensityMoment
#print axioms actualLevelPolynomialDensityMoment
