import ExactSolIPS.CompactStoppedDynkinBridge
import CompactPrefixConsumer
import InterlacingDiffusions.Analysis.ScalarDiffusionInteriorLifetime

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped NNReal Topology Interval

noncomputable section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {C : Coefficients} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (S : ScalarInteriorFamily μ B hB F hBa hind C.a C.b E)

/-- Use the actual stitched scalar path of the upstream construction on the
same Brownian basis, with a.s. continuity obtained from nonattainment. -/
def nonarrivingFamilyProcess (hInfinite : ∀ᵐ ω ∂μ, S.lifetime ω = ⊤) : Process Ω 1 where
  law := μ
  probabilityLaw := inferInstance
  filtration := F
  path t ω _ := S.path t ω
  adapted t := (continuous_pi fun _ : Fin 1 => continuous_id).comp_stronglyMeasurable (S.path_adapted t)
  continuous := by
    filter_upwards [hInfinite, S.path_continuousAt_before_lifetime] with ω hω h
    exact continuous_pi fun _ => continuous_iff_continuousAt.mpr fun t => h t (hω ▸ WithTop.coe_lt_top t)

/-- Compact chart Itô identities for the actual glued path, transferred on the
common prefix event, with the actual upstream clocks and cofinality. -/
theorem gluedCompactStoppedDynkin
    (hInfinite : ∀ᵐ ω ∂μ, S.lifetime ω = ⊤) (ha : ∀ z ∈ I, 0 ≤ C.a z) :
    let P := nonarrivingFamilyProcess S hInfinite
    let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => (S.clock n ω : WithTop ℝ≥0)
    (∀ᵐ ω ∂P.law, Monotone (fun n => τ n ω) ∧ ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) < τ n ω) ∧
      ∀ n, HasCompactStoppedPolynomialDynkin P C x (τ n) := by
  dsimp only
  constructor
  · filter_upwards [hInfinite, S.consistency_event] with ω hω h
    refine ⟨fun i j hij => WithTop.coe_le_coe.mpr (h i j hij).1, fun t => ?_⟩
    have ht : (t : WithTop ℝ≥0) < S.lifetime ω := by rw [hω]; exact WithTop.coe_lt_top t
    obtain ⟨n, hn⟩ := (S.clock_lt_lifetime_coverage ω t).mp ht
    exact ⟨n, WithTop.coe_lt_coe.mpr hn⟩
  · intro n
    have hChart := chartCompactStoppedDynkin (S.prefix_data n) (S.noise_cap n) (S.noise_bound n)
      (scalarInteriorHorizon_pos n) (E.lower_initial n) (E.upper_initial n)
      (fun z hz => ha z (E.inside n hz))
    refine HasCompactStoppedPolynomialDynkin.congr_prefix
      (P := nonarrivingFamilyProcess S hInfinite) (Q := chartProcess (S.prefix_data n))
      (τ := fun ω => (S.clock n ω : WithTop ℝ≥0)) rfl ?_ hChart
    filter_upwards [S.path_prefix] with ω hω t ht
    funext i
    exact hω n t (WithTop.coe_le_coe.mp ht)

/-- Global polynomial forward equation from the genuine glued scalar law.
Nonattainment and the link to a chosen public scalar density are separate. -/
theorem gluedPolynomialMoment
    (hInfinite : ∀ᵐ ω ∂μ, S.lifetime ω = ⊤) (ha : ∀ z ∈ I, 0 ≤ C.a z) (f : Polynomial ℂ) :
    let P := nonarrivingFamilyProcess S hInfinite
    (∀ t : ℝ≥0, Integrable (pathPolynomial P f t) μ) ∧
    Continuous (fun t : ℝ => ∫ ω, pathPolynomial P f t.toNNReal ω ∂μ) ∧
    ∀ t : ℝ, 0 ≤ t →
      (∫ ω, pathPolynomial P f t.toNNReal ω ∂μ) = f.eval (x : ℂ) +
        ∫ s in (0 : ℝ)..t, ∫ ω, pathPolynomial P (polynomialGenerator C f) s.toNNReal ω ∂μ := by
  have h := gluedCompactStoppedDynkin S hInfinite ha
  exact integral_pathPolynomial_dynkin_of_compact_stops _ h.1 h.2 f

#print axioms gluedPolynomialMoment
