module

public import InterlacingDiffusions.Stochastic.CompactScalarOneWallInterior
public import InterlacingDiffusions.Analysis.ScalarDiffusionPrefixCanonical
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSpeedPairMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling

/-! The reflected continuation and the interior-killed diffusion driven
by the same Brownian motion agree before the latter's actual lifetime.
The interior-killed transition is a submeasure of the continued row. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarOneWallFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall x : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall} {E' : ScalarInteriorExhaustion I x}
  (F : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b E (fun _ => x))
  (G : ScalarInteriorFamily P B hB ℱ hBa hind a b E')

/-- Both clocks retain their actual endpoints. Before the interior-killed
clock the original identical-coefficient paths agree and the continued
path remains live. -/
theorem agrees_before_interior_lifetime (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < G.lifetime ω →
      (t : WithTop ℝ≥0) < F.lifetime ω ∧ F.path t ω = G.path t ω := by
  have hStage (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ G.clock n ω,
      (t : WithTop ℝ≥0) < F.lifetime ω ∧ F.path t ω = G.path t ω := by
    let p := E'.lower n
    let q := E'.upper n
    let T := scalarInteriorHorizon n
    have hpx : p < x := E'.lower_initial n
    have hxq : x < q := E'.upper_initial n
    have hI : Icc p q ⊆ I := E'.inside n
    have hpI := hI (left_mem_Icc.mpr (hpx.trans hxq).le)
    have hqI := hI (right_mem_Icc.mpr (hpx.trans hxq).le)
    obtain ⟨j₀,hj₀⟩ := scalarInteriorHorizon_covers T
    obtain ⟨j₁,hj₁⟩ := E.covers p hpI
    obtain ⟨j₂,hj₂⟩ := E.covers q hqI
    let j := max j₀ (max j₁ j₂)
    have hj₁j : j₁ ≤ j := (le_max_left _ _).trans (le_max_right _ _)
    have hj₂j : j₂ ≤ j := (le_max_right _ _).trans (le_max_right _ _)
    have hTj : T < scalarInteriorHorizon j :=
      hj₀.trans_le (scalarInteriorHorizon_monotone (le_max_left _ _))
    have hBounds : E.lower j < p ∧ q < E.upper j := by
      have hO₁ := E.ordered j₁ j hj₁j
      have hO₂ := E.ordered j₂ j hj₂j
      have hGap := E.wall_gap j
      cases isLower
      · refine ⟨hO₁.trans_lt hj₁,?_⟩
        exact lt_of_not_ge (fun h => D.endpoint_outside
          (R.ordConnected.out (E.cutoff_mem j) hqI ⟨hGap.le,h⟩))
      · refine ⟨?_,hj₂.trans_le hO₂⟩
        exact lt_of_not_ge (fun h => D.endpoint_outside
          (R.ordConnected.out hpI (E.cutoff_mem j) ⟨h,hGap.le⟩))
    let V := G.prefix_data n
    let U := V.toUnreflected (G.noise_cap n) (G.noise_bound n)
    let X : ℝ≥0 → Ω → ℝ := fun t ω => (F.compact j).path ω t
    have hEq : ∀ᵐ ω ∂P, scalarInteriorExit X p q T ω = G.clock n ω ∧
        ∀ t ≤ G.clock n ω, X t ω = V.path t ω :=
      (F.compact j).agrees_with_regular_interior_prefix R hBounds.1.le hBounds.2.le
        hpx hxq hI T (scalarInteriorHorizon_pos n) U V.continuous_path (fun _ => rfl)
        (Eventually.of_forall V.initial)
    filter_upwards [hEq,F.path_push_prefix,G.path_prefix] with ω hEq hF hG t ht
    have hClock : G.clock n ω < F.clock j ω := by
      let g := halfLineSensor (!isLower) (E.cutoff j) X
      have hfc : F.clock j ω = boundedClosedExitTime g (scalarInteriorHorizon j) ω := by
        rw [ScalarOneWallFamily.clock,scalarOneWallClock_eq_closedExit]
      have hCap : G.clock n ω ≤ T := boundedClosedExitTime_le _ _ _
      by_contra! hbad
      have hTouch := boundedClosedExitTime_touch g (scalarInteriorHorizon j) ω
        (halfLineSensor_continuous (!isLower) _ X ω ((F.compact j).path ω).continuous)
        (hfc ▸ hbad.trans_lt (hCap.trans_lt hTj))
      rw [← hfc] at hTouch
      have hV := V.prefix_bounds (scalarInteriorHorizon_pos n) hpx hxq ω hbad
      dsimp only [g,halfLineSensor] at hTouch
      rw [hEq.2 (F.clock j ω) hbad] at hTouch
      cases isLower
      · exact (not_le_of_gt (sub_pos.mpr (hBounds.1.trans_le hV.1))) hTouch
      · exact (not_le_of_gt (sub_pos.mpr (hV.2.trans_lt hBounds.2))) hTouch
    have ht' : t < F.clock j ω := ht.trans_lt hClock
    refine ⟨(F.clock_lt_lifetime_coverage ω t).mpr ⟨j,ht'⟩,?_⟩
    exact (hF j t ht'.le).1.trans ((hEq.2 t ht).trans (hG n t ht).symm)
  filter_upwards [ae_all_iff.mpr hStage] with ω hStage t ht
  obtain ⟨n,hn⟩ := (G.clock_lt_lifetime_coverage ω t).mp ht
  exact hStage n t hn.le

end InterlacingDiffusions.Stochastic.ScalarOneWallFamily

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall} {E' : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a b E' hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)

include D in
theorem interior_kernel_le_law (t : ℝ≥0) (x : I) :
    G.kernel R (x,t) ≤ F.law ⟨x.val,Or.inr x.property⟩ t := by
  let X := F.actual ⟨x.val,Or.inr x.property⟩
  let Y := G.interior x
  have h := X.agrees_before_interior_lifetime Y R D
  apply Measure.le_iff.mpr
  intro A hA
  rw [G.kernel_apply R x t,F.law_apply _ _ hA]
  unfold ScalarInteriorFamily.killedLaw
  have hYm : Measurable (Y.path t) := ((Y.path_adapted t).mono (ℱ.le t)).measurable
  rw [Measure.map_apply hYm hA,Measure.restrict_apply (hYm hA)]
  apply measure_mono_ae
  filter_upwards [h] with ω hω hY
  exact ⟨(hω t hY.2).2.symm ▸ hY.1,(hω t hY.2).1⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
