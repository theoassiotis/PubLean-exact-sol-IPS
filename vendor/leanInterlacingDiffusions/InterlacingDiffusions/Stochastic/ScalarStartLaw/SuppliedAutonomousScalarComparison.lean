module

public import InterlacingDiffusions.Stochastic.RandomInitialDualPrefix
public import InterlacingDiffusions.Analysis.ScalarDiffusionStoppedUniqueness

/-! Compare a supplied autonomous scalar path with a compact reflected
reference on its own Brownian basis. The actual bounded first-exit times
and stopped paths are preserved. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u : ℝ} {ξ : Ω → ℝ} {T : ℝ≥0}

/-- The common Brownian motion and initial state determine both the actual
compact exit and the path stopped at that exit. -/
theorem RandomInitialInteriorPrefix.sameChart_clock_stoppedPath_eq_of_yw
    (S U : RandomInitialInteriorPrefix P B hB ℱ hBa hind σ b l u ξ T)
    (hT : 0 < T) (hξ : ∀ ω, ξ ω ∈ Ioo l u)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K Lb : ℝ≥0)
    (hnoise : ∀ z ∈ Icc l u, ∀ w ∈ Icc l u,
      z ≠ w → (σ z - σ w)^2 ≤ (K : ℝ) * ρ |z-w|)
    (hb : LipschitzOnWith Lb b (Icc l u)) :
    ∀ᵐ ω ∂P,
      scalarInteriorExit S.path l u T ω = scalarInteriorExit U.path l u T ω ∧
      ∀ t, S.path (min t (scalarInteriorExit S.path l u T ω)) ω =
        U.path (min t (scalarInteriorExit U.path l u T ω)) ω := by
  let α := scalarInteriorExit S.path l u T
  let β := scalarInteriorExit U.path l u T
  let qS := scalarInteriorSensor S.path l u
  let qU := scalarInteriorSensor U.path l u
  let q (t : ℝ≥0) (ω : Ω) := min (qS t ω) (qU t ω)
  let κ (ω : Ω) := min (α ω) (β ω)
  have hκ : κ = boundedClosedExitTime q T := by
    funext ω
    symm
    simpa only [κ, q, α, β, scalarInteriorExit, min_self] using
      boundedClosedExitTime_min_sensor_horizon qS qU T T ω
  let X := S.equation.scalarRestrict κ (Eventually.of_forall fun ω => min_le_left (α ω) (β ω))
  let Y := U.equation.scalarRestrict κ (Eventually.of_forall fun ω => min_le_right (α ω) (β ω))
  have hX : X.path = S.path := S.equation_path
  have hY : Y.path = U.path := U.equation_path
  have hqa : StronglyAdapted ℱ q := by
    intro t
    exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      (((scalarInteriorSensor_adapted ℱ S.path l u S.adapted) t).prodMk
        ((scalarInteriorSensor_adapted ℱ U.path l u U.adapted) t))
  have hSc (ω : Ω) : Continuous (fun t => qS t ω) :=
    scalarInteriorSensor_continuous S.path l u ω (S.continuous_path ω)
  have hUc (ω : Ω) : Continuous (fun t => qU t ω) :=
    scalarInteriorSensor_continuous U.path l u ω (U.continuous_path ω)
  have h0 : X.path 0 =ᵐ[P] Y.path 0 := by
    rw [hX,hY]
    exact Eventually.of_forall fun ω => (S.initial ω).trans (U.initial ω).symm
  have he := X.pathwise_unique_of_cutoff_eq Y q T hκ hqa
    (Eventually.of_forall fun ω => (hSc ω).min (hUc ω)) hρ K hnoise
    (Eventually.of_forall fun ω t ht => hX.symm ▸ S.prefix_bounds hT hξ ω (ht.trans (min_le_left _ _)))
    (Eventually.of_forall fun ω t ht => hY.symm ▸ U.prefix_bounds hT hξ ω (ht.trans (min_le_right _ _)))
    Lb hb h0
  rw [hX,hY] at he
  filter_upwards [he] with ω hp
  have hClock : α ω = β ω := by
    apply scalar_closedExit_eq_of_shared_prefix qS qU T ω (hSc ω) (hUc ω)
    intro t ht
    change min (S.path t ω-l) (u-S.path t ω) = min (U.path t ω-l) (u-U.path t ω)
    rw [hp t ht]
  refine ⟨hClock,?_⟩
  intro t
  change S.path (min t (α ω)) ω = U.path (min t (β ω)) ω
  rw [← hClock]
  apply hp
  change min t (α ω) ≤ min (α ω) (β ω)
  rw [← hClock, min_self]
  exact min_le_right _ _

namespace ScalarStartLaw

/-- Construct the genuine compact reflected reference on a padded interval.
Both auxiliary pushes are zero through the inner exit, so that the supplied
autonomous path and the reference have the same stopped observation. The
reference retains the original stochastic equation on the whole horizon. -/
theorem exists_suppliedAutonomousScalar_reflectedComparison
    (S : RandomInitialInteriorPrefix P B hB ℱ hBa hind σ b l u ξ T)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {A C : ℝ} (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hT : 0 < T) (hξ : ∀ ω, ξ ω ∈ Ioo l u)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Icc A C)) (hσ : ContinuousOn σ (Icc A C))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ z ∈ Icc A C, ∀ w ∈ Icc A C,
      z ≠ w → (σ z - σ w)^2 ≤ (K : ℝ) * ρ |z-w|) :
    ∃ R : ReflectedPrefixEquation P B hB ℱ hBa hind σ b
        (fun _ => ContinuousMap.const _ A) (fun _ => ContinuousMap.const _ C) (fun _ => T),
      (∀ ω, R.path 0 ω = ξ ω) ∧
      (∀ ω, Continuous (fun t => R.path t ω)) ∧
      (∀ ω t, R.path t ω ∈ Icc A C) ∧
      (∀ᵐ ω ∂P,
        scalarInteriorExit S.path l u T ω = scalarInteriorExit R.path l u T ω ∧
        ∀ t, S.path (min t (scalarInteriorExit S.path l u T ω)) ω =
          R.path (min t (scalarInteriorExit R.path l u T ω)) ω) := by
  let lower : Ω → C(ℝ≥0,ℝ) := fun _ => ContinuousMap.const _ A
  let upper : Ω → C(ℝ≥0,ℝ) := fun _ => ContinuousMap.const _ C
  have hξa : StronglyMeasurable[ℱ 0] ξ := (funext S.initial) ▸ S.adapted 0
  have hAC : A < C := hAl.trans (hlu.trans huC)
  obtain ⟨D,R,hPath,hL,hU,hWall,hInit,hMem⟩ :=
    exists_compact_reflected_prefix_equation hB ℱ hBa hind hnull b σ A C hAC.le Lb
      hb hσ hρ K hnoise ξ hξa lower upper (fun _ => measurable_const)
      (fun _ => measurable_const) T (fun _ _ _ => hAC)
      (fun ω => (hAl.trans (hξ ω).1).le) (fun ω => ((hξ ω).2.trans huC).le)
      (fun _ _ _ => ⟨le_rfl,le_rfl⟩)
  let τ := scalarInteriorExit R.path l u T
  have hRc : ∀ ω, Continuous (fun t => R.path t ω) := by
    rw [hPath]
    exact fun ω => (Reflection.globalMap (D ω)).continuous
  have hPush (ω : Ω) (t : ℝ≥0) (ht : t ≤ τ ω) :
      R.lowerPush ω t = 0 ∧ R.upperPush ω t = 0 := by
    rw [hL,hU]
    apply scalar_regulators_zero_on_interior (Reflection.globalSolution (D ω)) t
    intro s hs
    have hz := scalarInteriorExit_bounds R.path l u T ω (hRc ω) hT
      (hInit ω ▸ (hξ ω).1) (hInit ω ▸ (hξ ω).2) (hs.trans ht)
    have hA : (D ω).lower s = A := by rw [(hWall ω).1]; rfl
    have hC : (D ω).upper s = C := by rw [(hWall ω).2]; rfl
    rw [hA,hC]
    rw [hPath] at hz
    exact ⟨hAl.trans_le hz.1,hz.2.trans_lt huC⟩
  have hCap (ω : Ω) : τ ω ≤ T := boundedClosedExitTime_le _ _ _
  let U : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b τ := {
    path := R.path
    noise := R.noise
    drift := R.drift
    adapted := R.adapted
    continuous_path := Eventually.of_forall hRc
    noise_adapted := R.noise_adapted
    noise_continuous := R.noise_continuous
    drift_adapted := R.drift_adapted
    drift_continuous := R.drift_continuous
    drift_integrable := R.drift_integrable
    noise_prefix := R.noise_prefix.mono fun ω h t ht => h t (ht.trans (hCap ω))
    drift_prefix := R.drift_prefix.mono fun ω h t ht => h t (ht.trans (hCap ω))
    integral_equation := by
      filter_upwards [R.integral_equation] with ω he t ht
      have h := he t (ht.trans (hCap ω))
      rwa [(hPush ω t ht).1,(hPush ω t ht).2,sub_self,sub_zero] at h }
  let Y : RandomInitialInteriorPrefix P B hB ℱ hBa hind σ b l u ξ T :=
    ⟨R.path,U,rfl,hRc,hInit⟩
  have hSub : Icc l u ⊆ Icc A C := Icc_subset_Icc hAl.le huC.le
  exact ⟨R,hInit,hRc,hMem,S.sameChart_clock_stoppedPath_eq_of_yw Y hT hξ hρ K Lb
    (fun z hz w hw hzw => hnoise z (hSub hz) w (hSub hw) hzw) (hb.mono hSub)⟩

end ScalarStartLaw

end InterlacingDiffusions.Stochastic
