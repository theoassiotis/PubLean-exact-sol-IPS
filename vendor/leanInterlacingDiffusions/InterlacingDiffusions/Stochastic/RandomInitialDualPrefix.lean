module

public import InterlacingDiffusions.Stochastic.CompactInterlacingPrefixScalar
public import InterlacingDiffusions.Analysis.ScalarDiffusionPrefixCanonical

/-! An actual scalar diffusion from a random initial coordinate on a
deterministic compact chart. The inner exit eliminates the two auxiliary
regulators and retains the original canonical stochastic equation. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- An autonomous random-initial path with its actual canonical equation
through the chart's bounded exit. -/
structure RandomInitialInteriorPrefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (l u : ℝ) (ξ : Ω → ℝ) (T : ℝ≥0) where
  path : ℝ≥0 → Ω → ℝ
  equation : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b (scalarInteriorExit path l u T)
  equation_path : equation.path = path
  continuous_path : ∀ ω, Continuous (fun t => path t ω)
  initial : ∀ ω, path 0 ω = ξ ω

section
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {σ b : ℝ → ℝ} {l u : ℝ} {ξ : Ω → ℝ} {T : ℝ≥0}

theorem RandomInitialInteriorPrefix.adapted
    (S : RandomInitialInteriorPrefix P B hB ℱ hBa hind σ b l u ξ T) :
    StronglyAdapted ℱ S.path := S.equation_path ▸ S.equation.adapted

theorem RandomInitialInteriorPrefix.exit_isStoppingTime
    (S : RandomInitialInteriorPrefix P B hB ℱ hBa hind σ b l u ξ T) :
    IsStoppingTime ℱ (fun ω => (scalarInteriorExit S.path l u T ω : WithTop ℝ≥0)) :=
  scalarInteriorExit_isStoppingTime ℱ S.path l u T S.adapted S.continuous_path

theorem RandomInitialInteriorPrefix.prefix_bounds
    (S : RandomInitialInteriorPrefix P B hB ℱ hBa hind σ b l u ξ T)
    (hT : 0 < T) (hξ : ∀ ω, ξ ω ∈ Ioo l u) (ω : Ω) {t : ℝ≥0}
    (ht : t ≤ scalarInteriorExit S.path l u T ω) : S.path t ω ∈ Icc l u :=
  scalarInteriorExit_bounds S.path l u T ω (S.continuous_path ω) hT
    (S.initial ω ▸ (hξ ω).1) (S.initial ω ▸ (hξ ω).2) ht
end

/-- A bounded-chart construction on the supplied Brownian basis with the
actual initial random variable, and with zero pushes on the inner prefix. -/
theorem exists_randomInitialInteriorPrefix_yw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (A l u C : ℝ) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (Lb : ℝ≥0) (hbL : LipschitzOnWith Lb b (Icc A C)) (hσ : ContinuousOn σ (Icc A C))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ z ∈ Icc A C, ∀ w ∈ Icc A C,
      z ≠ w → (σ z - σ w)^2 ≤ (K : ℝ) * ρ |z-w|)
    (T : ℝ≥0) (hT : 0 < T) (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξ : ∀ ω, ξ ω ∈ Ioo l u) :
    Nonempty (RandomInitialInteriorPrefix P B hB ℱ hBa hind σ b l u ξ T) := by
  let lower : Ω → C(ℝ≥0, ℝ) := fun _ => ContinuousMap.const _ A
  let upper : Ω → C(ℝ≥0, ℝ) := fun _ => ContinuousMap.const _ C
  have hAC : A < C := hAl.trans (hlu.trans huC)
  obtain ⟨D, S, hpath, hL, hU, hwall, hinit, _⟩ :=
    exists_compact_reflected_prefix_equation hB ℱ hBa hind hnull b σ A C hAC.le Lb
      hbL hσ hρ K hnoise ξ hξa lower upper (fun _ => measurable_const)
      (fun _ => measurable_const) T (fun _ _ _ => hAC)
      (fun ω => (hAl.trans (hξ ω).1).le) (fun ω => ((hξ ω).2.trans huC).le)
      (fun _ _ _ => ⟨le_rfl, le_rfl⟩)
  let τ := scalarInteriorExit S.path l u T
  have hSc : ∀ ω, Continuous (fun t => S.path t ω) := by
    rw [hpath]
    exact fun ω => (Reflection.globalMap (D ω)).continuous
  have hpush (ω : Ω) (t : ℝ≥0) (ht : t ≤ τ ω) :
      S.lowerPush ω t = 0 ∧ S.upperPush ω t = 0 := by
    rw [hL, hU]
    apply scalar_regulators_zero_on_interior (Reflection.globalSolution (D ω)) t
    intro s hs
    have hb := scalarInteriorExit_bounds S.path l u T ω (hSc ω) hT
      (by rw [hinit]; exact (hξ ω).1) (by rw [hinit]; exact (hξ ω).2) (hs.trans ht)
    have hA : (D ω).lower s = A := by rw [(hwall ω).1]; rfl
    have hC : (D ω).upper s = C := by rw [(hwall ω).2]; rfl
    rw [hA, hC]
    rw [hpath] at hb
    exact ⟨hAl.trans_le hb.1, hb.2.trans_lt huC⟩
  have hcap (ω : Ω) : τ ω ≤ T :=
    boundedClosedExitTime_le (scalarInteriorSensor S.path l u) T ω
  let U : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b τ := {
    path := S.path
    noise := S.noise
    drift := S.drift
    adapted := S.adapted
    continuous_path := Eventually.of_forall hSc
    noise_adapted := S.noise_adapted
    noise_continuous := S.noise_continuous
    drift_adapted := S.drift_adapted
    drift_continuous := S.drift_continuous
    drift_integrable := S.drift_integrable
    noise_prefix := S.noise_prefix.mono fun ω h t ht => h t (ht.trans (hcap ω))
    drift_prefix := S.drift_prefix.mono fun ω h t ht => h t (ht.trans (hcap ω))
    integral_equation := by
      filter_upwards [S.integral_equation] with ω he t ht
      have h := he t (ht.trans (hcap ω))
      rwa [(hpush ω t ht).1, (hpush ω t ht).2, sub_self, sub_zero] at h
    }
  exact ⟨⟨S.path, U, rfl, hSc, hinit⟩⟩

end InterlacingDiffusions.Stochastic
