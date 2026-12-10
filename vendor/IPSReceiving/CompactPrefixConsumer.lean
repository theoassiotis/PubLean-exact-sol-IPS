import ExactSolIPS.CompactStoppedDynkinBridge
import InterlacingDiffusions.Stochastic.CompactExitDynkinPrefix

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open scoped NNReal Topology

noncomputable section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {C : Coefficients} {l u x : ℝ} {T : ℝ≥0}

/-- The receiving process on exactly the chart producer's probability space. -/
def chartProcess (S : ScalarStoppedPrefixSDE μ B hB F hBa hind
    (fun z => Real.sqrt (2 * C.a z)) C.b l u x T) : Process Ω 1 where
  law := μ
  probabilityLaw := inferInstance
  filtration := F
  path t ω _ := S.path t ω
  adapted t := (continuous_pi fun _ : Fin 1 => continuous_id).comp_stronglyMeasurable (S.adapted t)
  continuous := Eventually.of_forall fun ω => continuous_pi fun _ => S.continuous_path ω

/-- Use the external stopped Itô theorem, transport its exact real generator
and obtain the input to the receiving polynomial moment localization.
The result is still on the chart's Brownian basis. -/
theorem chartCompactStoppedDynkin
    (S : ScalarStoppedPrefixSDE μ B hB F hBa hind
      (fun z => Real.sqrt (2 * C.a z)) C.b l u x T)
    (D : ℝ≥0) (hD : ∀ᵐ ω ∂μ, ∀ t, ‖S.noise t ω‖ ≤ (D : ℝ))
    (hT : 0 < T) (hl : l < x) (hu : x < u) (ha : ∀ z ∈ Icc l u, 0 ≤ C.a z) :
    HasCompactStoppedPolynomialDynkin (chartProcess S) C x
      (fun ω => (scalarInteriorExit S.path l u T ω : WithTop ℝ≥0)) := by
  let τ (ω : Ω) := scalarInteriorExit S.path l u T ω
  refine hasCompactStoppedPolynomialDynkin_of_real_prefix
    S.exit_isStoppingTime (fun ω => continuous_pi fun _ => S.continuous_path ω)
    (a := l) (b := u) ?_ ?_
  · refine Eventually.of_forall fun ω t => ?_
    change S.path (finiteStop t (τ ω : WithTop ℝ≥0)) ω ∈ Icc l u
    rw [finiteStop_coe]
    exact S.prefix_bounds hT hl hu ω (min_le_right _ _)
  · intro g hg t
    have h₀ := (S.prefix_dynkin_local D hD hT hl hu ha isOpen_univ g hg.contDiffOn
      (subset_univ _) (min t T) (min_le_right _ _)).2.2
    have hmin (ω : Ω) : min (min t T) (τ ω) = min t (τ ω) := by
      have hcap : τ ω ≤ T := boundedClosedExitTime_le (scalarInteriorSensor S.path l u) T ω
      rw [min_assoc, min_eq_right hcap]
    change (∫ ω, g (S.path (min (min t T) (τ ω)) ω) ∂μ) - g x =
      ∫ ω, (∫ s in Ioc 0 (min (min t T) (τ ω) : ℝ),
        scalarDiffusionGenerator C.a C.b g (S.path s.toNNReal ω)) ∂μ at h₀
    simp_rw [← NNReal.coe_min, hmin, scalarDiffusionGenerator] at h₀
    simpa only [chartProcess, finiteStop_coe] using sub_eq_iff_eq_add'.mp h₀

#print axioms chartCompactStoppedDynkin
