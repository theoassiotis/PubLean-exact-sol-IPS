module

public import InterlacingDiffusions.Analysis.ScalarDiffusionStoppedUniqueness
public import InterlacingDiffusions.Analysis.ScalarDiffusionInteriorLifetime
public import InterlacingDiffusions.Stochastic.OneWallExistenceConsistencyClocks

/-! Agreement between an actual finite chart and the original interior
lifetime, through every prefix that stays strictly in the finite chart.
Only the interior coefficients need agree at the absorbing physical wall. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- A chart with the original coefficients in its interior agrees with the
actual lifetime before the first chart exit. The chart may retain a finite
physical endpoint outside I, and its extended endpoint drift may differ. -/
theorem matches_compact_prefix_while_in_chart
    (R : ScalarDiffusionRegularOn a b I) {a' b' : ℝ → ℝ} {l u : ℝ}
    (hl : l < x) (hu : x < u)
    (ha : EqOn a' a (Icc l u ∩ I)) (hb : EqOn b' b (Icc l u ∩ I))
    {T : ℝ≥0} (hT : 0 < T) {τ : Ω → ℝ≥0}
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a' z)) b' τ)
    (hClock : τ =ᵐ[P] scalarInteriorExit S.path l u T)
    (hStart : S.path 0 =ᵐ[P] fun _ => x) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ℝ≥0) < F.lifetime ω →
      (∀ s ≤ t, F.path s ω ∈ Ioo l u) →
      t ≤ τ ω ∧ S.path t ω = F.path t ω := by
  have hStage (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ T, t ≤ F.clock n ω →
      (∀ s ≤ t, F.path s ω ∈ Ioo l u) →
      t ≤ τ ω ∧ S.path t ω = F.path t ω := by
    let H := scalarInteriorHorizon n
    let V := (F.prefix_data n).toUnreflected (F.noise_cap n) (F.noise_bound n)
    let U := F.prefix_data n
    let s := scalarInteriorSensor S.path l u
    let q := scalarInteriorSensor S.path (E.lower n) (E.upper n)
    let r := scalarInteriorSensor V.path (E.lower n) (E.upper n)
    let z := fun t ω => min (s t ω) (min (q t ω) (r t ω))
    let η := boundedClosedExitTime z (min T H)
    have hUPath : V.path = U.path := rfl
    have hClock' : F.clock n = boundedClosedExitTime r H := rfl
    have hEq : ∀ᵐ ω ∂P, η ω = min (τ ω) (min (boundedClosedExitTime q H ω) (F.clock n ω)) := by
      filter_upwards [hClock] with ω hClock
      have h := boundedClosedExitTime_min_sensor_horizon s (fun t ω => min (q t ω) (r t ω)) T H ω
      have h' := boundedClosedExitTime_min_sensor_horizon q r H H ω
      rw [min_self] at h'
      simpa only [η,z,h',hClock',hClock,scalarInteriorExit,s] using h
    have hSle : ∀ᵐ ω ∂P, η ω ≤ τ ω := hEq.mono fun _ h => h.trans_le (min_le_left _ _)
    have hQle : ∀ᵐ ω ∂P, η ω ≤ boundedClosedExitTime q H ω :=
      hEq.mono fun _ h => h.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hVle : ∀ᵐ ω ∂P, η ω ≤ F.clock n ω :=
      hEq.mono fun _ h => h.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hVC (ω : Ω) : Continuous (V.path · ω) := U.continuous_path ω
    have hza : StronglyAdapted ℱ z := by
      have hsa : StronglyAdapted ℱ s := scalarInteriorSensor_adapted ℱ S.path l u S.adapted
      have hqa : StronglyAdapted ℱ q := scalarInteriorSensor_adapted ℱ S.path _ _ S.adapted
      have hra : StronglyAdapted ℱ r := scalarInteriorSensor_adapted ℱ V.path _ _ V.adapted
      intro t
      exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable
        ((hsa t).prodMk ((continuous_fst.min continuous_snd).comp_stronglyMeasurable
          ((hqa t).prodMk (hra t))))
    have hzC : ∀ᵐ ω ∂P, Continuous (z · ω) := S.continuous_path.mono fun ω hS =>
      (scalarInteriorSensor_continuous S.path l u ω hS).min
        ((scalarInteriorSensor_continuous S.path _ _ ω hS).min
          (scalarInteriorSensor_continuous V.path _ _ ω (hVC ω)))
    have hSD : ∀ᵐ ω ∂P, ∀ t ≤ η ω, S.path t ω ∈ Icc (E.lower n) (E.upper n) := by
      filter_upwards [hStart,S.continuous_path,hQle] with ω h0 hc hQ t ht
      apply scalarInteriorExit_bounds S.path _ _ H ω hc (scalarInteriorHorizon_pos n)
      · rw [h0]
        exact E.lower_initial n
      · rw [h0]
        exact E.upper_initial n
      · exact ht.trans hQ
    have hSC : ∀ᵐ ω ∂P, ∀ t ≤ η ω, S.path t ω ∈ Icc l u := by
      filter_upwards [hStart,S.continuous_path,hClock,hSle] with ω h0 hc hα hη t ht
      have h0' : S.path 0 ω = x := h0
      exact scalarInteriorExit_bounds S.path l u T ω hc hT (h0'.symm ▸ hl) (h0'.symm ▸ hu)
        (hα ▸ ht.trans hη)
    have hVD : ∀ᵐ ω ∂P, ∀ t ≤ η ω, V.path t ω ∈ Icc (E.lower n) (E.upper n) :=
      hVle.mono fun ω h t ht => U.prefix_bounds (scalarInteriorHorizon_pos n)
        (E.lower_initial n) (E.upper_initial n) ω (ht.trans h)
    let S' := S.scalarRestrict η hSle
    let Q : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b η := {
      S' with
      noise_prefix := by
        filter_upwards [S'.noise_prefix,hSC,hSD] with ω hN hC hD t ht
        exact (hN t ht).trans (congrArg (fun v : ℝ => Real.sqrt (2 * v))
          (ha ⟨hC t ht,E.inside n (hD t ht)⟩))
      drift_prefix := by
        filter_upwards [S'.drift_prefix,hSC,hSD] with ω hN hC hD t ht
        exact (hN t ht).trans (hb ⟨hC t ht,E.inside n (hD t ht)⟩)
    }
    let V' := V.scalarRestrict η hVle
    have h0 : Q.path 0 =ᵐ[P] V'.path 0 := hStart.mono fun ω h => h.trans (U.initial ω).symm
    have hP := scalar_unreflected_pathwise_unique_of_regular hB ℱ hBa hind R
      ((E.lower_initial n).trans (E.upper_initial n)).le (E.inside n) hza hzC Q V' hSD hVD h0
    filter_upwards [hP,hzC,hSle,F.path_prefix] with ω hP hc hS hp t htT htClock hIn
    have hSame (r : ℝ≥0) (hr : r ≤ η ω) : S.path r ω = U.path r ω := hP r hr
    have hη : t ≤ η ω := by
      by_contra! hn
      have hCap : t ≤ min T H := le_min htT (htClock.trans (boundedClosedExitTime_le r H ω))
      have hTouch := boundedClosedExitTime_touch z (min T H) ω hc (hn.trans_le hCap)
      have hBef := boundedClosedExitTime_before r H ω (η ω) (hn.trans_le htClock)
      have he := hSame (η ω) le_rfl
      have hOther := hp n (η ω) (hn.le.trans htClock)
      have hIn' := hIn (η ω) hn.le
      have hs : 0 < s (η ω) ω := by
        change 0 < min (S.path (η ω) ω - l) (u - S.path (η ω) ω)
        rw [he,← hOther]
        exact lt_min (sub_pos.mpr hIn'.1) (sub_pos.mpr hIn'.2)
      have hEq : q (η ω) ω = r (η ω) ω := by
        simp only [q,r,scalarInteriorSensor,he,hUPath]
      rw [show z (η ω) ω = min (s (η ω) ω) (min (q (η ω) ω) (r (η ω) ω)) from rfl,hEq,min_self] at hTouch
      exact not_le_of_gt (lt_min hs hBef) hTouch
    exact ⟨hη.trans hS,(hSame t hη).trans (hp n t htClock).symm⟩
  filter_upwards [ae_all_iff.mpr hStage] with ω hStage t ht hLife hInside
  obtain ⟨n,hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp hLife
  exact hStage n t ht hn.le hInside

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
