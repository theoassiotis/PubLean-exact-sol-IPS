module

public import InterlacingDiffusions.Stochastic.PositiveTimePathLaw
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltReferenceKilling
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Transfer a strict chart-survival comparison to a punctured law by
testing fixed positive-time tails and then sending the initial delay to zero. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000

open Set Filter Function MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

/-- Survival from the punctured initial time through the observation time,
on the actual continuous positive-time path. -/
def puncturedChartSurvival {E H : Type*} [TopologicalSpace E] [TopologicalSpace H]
    (read : C(H,E)) (V : Set E) (T : PositiveTime) : Set C(PositiveTime,H) :=
  {p | ∀ t : PositiveTime, t.val ≤ T.val → read (p t) ∈ V}

/-- A bounded comparison against fixed-time reference measures passes to
the punctured chart survivors. It suffices to control fixed-delay path
laws and the probability of a strict reference leaving the chart before
that delay. No convergence of paths through time zero is assumed. -/
theorem puncturedChart_terminalMeasure_le_of_strict_restarts
    {E H B : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace B]
    (P : Measure C(PositiveTime,H)) (read : C(H,E))
    (μ : ℕ → Measure C(ℝ≥0,E)) (β : ℕ → Measure B) (ρ : Measure B)
    (V : Set E) (hV : IsOpen V) (g : E → B) (hg : Measurable g)
    (T : PositiveTime) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hReference : ∀ S : Set B, MeasurableSet S → Tendsto (fun j => β j S) atTop (𝓝 (ρ S)))
    (hUpper : ∀ᶠ j in atTop,
      (((μ j).restrict (openPathSurvival V (fun t p => p t) T.val)).map
        (fun p => g (p T.val))) ≤ C • β j)
    (hEarly : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s : PositiveTime, s.val < T.val ∧
      ∀ᶠ j in atTop, μ j (openPathSurvival V (fun t p => p t) s.val)ᶜ ≤ ε)
    (hDelay : ∀ s : PositiveTime, s.val < T.val → ∀ ε : ℝ≥0∞, 0 < ε →
      ∀ᶠ j in atTop, ∀ A : Set C(ℝ≥0,E), MeasurableSet A →
        P.map (fun p => read.comp (restrict s p)) A ≤ ((μ j).map (shift s.val)) A + ε) :
    ((P.restrict (puncturedChartSurvival read V T)).map (fun p => g (read (p T)))) ≤
      C • ρ := by
  apply Measure.le_iff.mpr
  intro S hS
  have hGM (t : ℝ≥0) : Measurable (fun p : C(ℝ≥0,E) => g (p t)) :=
    hg.comp (ContinuousMap.measurable_eval t)
  have hObs : Measurable (fun p : C(PositiveTime,H) => g (read (p T))) :=
    hg.comp (read.continuous.measurable.comp (ContinuousMap.measurable_eval T))
  rw [Measure.map_apply hObs hS, Measure.smul_apply, smul_eq_mul]
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let e := (ε : ℝ≥0∞) / 2
  have he : 0 < e := ENNReal.div_pos (by exact_mod_cast hε.ne') (by norm_num)
  have heAdd : e+e = (ε : ℝ≥0∞) := by
    dsimp [e]
    rw [← two_mul, mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  obtain ⟨s,hs,hEarlyS⟩ := hEarly e he
  let J := openPathSurvival V (fun t (p : C(ℝ≥0,E)) => p t) (T.val-s.val)
  let A := J ∩ (fun p : C(ℝ≥0,E) => g (p (T.val-s.val))) ⁻¹' S
  have hAm : MeasurableSet A := (measurableSet_openPathSurvival hV _
    (T.val-s.val) (fun t _ => ContinuousMap.measurable_eval t) fun p => p.continuous).inter
      (hGM (T.val-s.val) hS)
  let G (p : C(PositiveTime,H)) := read.comp (restrict s p)
  have hG : Measurable G := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (read.continuous.measurable.comp (ContinuousMap.measurable_eval t)).comp (measurable_restrict s)
  have hObsEq (p : C(PositiveTime,H)) : G p (T.val-s.val) = read (p T) := by
    change read (p ⟨s.val+(T.val-s.val),_⟩) = read (p T)
    congr 2
    apply Subtype.ext
    exact add_tsub_cancel_of_le hs.le
  have hDef :
      ((fun p : C(PositiveTime,H) => g (read (p T))) ⁻¹' S) ∩ puncturedChartSurvival read V T ⊆
        G ⁻¹' A := by
    rintro p ⟨hpS,hpV⟩
    change G p ∈ A
    refine ⟨?_,?_⟩
    · intro t ht
      have ht' : s.val+t ≤ T.val := by
        simpa only [add_comm] using (le_tsub_iff_right hs.le).mp ht
      exact hpV ⟨s.val+t, s.property.trans_le (show s.val ≤ s.val+t from le_self_add)⟩ ht'
    · change g (G p (T.val-s.val)) ∈ S
      rw [hObsEq]
      exact hpS
  rw [Measure.restrict_apply (hObs hS)]
  have hLeft : P (((fun p : C(PositiveTime,H) => g (read (p T))) ⁻¹' S) ∩
      puncturedChartSurvival read V T) ≤ P.map G A := by
    rw [Measure.map_apply hG hAm]
    exact measure_mono hDef
  let U(t : ℝ≥0) := openPathSurvival V (fun t (p : C(ℝ≥0,E)) => p t) t
  have hIncl : shift s.val ⁻¹' A ⊆
      (((fun p : C(ℝ≥0,E) => g (p T.val)) ⁻¹' S) ∩ U T.val) ∪ (U s.val)ᶜ := by
    intro p hp
    by_cases hp₀ : p ∈ U s.val
    · left
      refine ⟨?_,?_⟩
      · have h := hp.2
        change g (p (s.val+(T.val-s.val))) ∈ S at h
        rwa [add_tsub_cancel_of_le hs.le] at h
      · intro t ht
        by_cases hq : t ≤ s.val
        · exact hp₀ t hq
        · have h := hp.1 (t-s.val) (tsub_le_tsub_right ht s.val)
          change p (s.val+(t-s.val)) ∈ V at h
          rwa [add_tsub_cancel_of_le (le_of_not_ge hq)] at h
    · exact Or.inr hp₀
  have hComparison : ∀ᶠ j in atTop,
      P.map G A ≤ C * β j S + (ε : ℝ≥0∞) := by
    filter_upwards [hUpper,hEarlyS,hDelay s hs e he] with j hU hE hD
    have hQ := hD A hAm
    change P.map G A ≤ ((μ j).map (shift s.val)) A + e at hQ
    rw [Measure.map_apply (measurable_shift _) hAm] at hQ
    have hFull := Measure.le_iff.mp hU S hS
    rw [Measure.map_apply (hGM _) hS, Measure.restrict_apply (hGM _ hS),
      Measure.smul_apply, smul_eq_mul] at hFull
    calc
      _ ≤ μ j (shift s.val ⁻¹' A) + e := hQ
      _ ≤ μ j (((fun p : C(ℝ≥0,E) => g (p T.val)) ⁻¹' S) ∩ U T.val) +
          μ j (U s.val)ᶜ + e := add_le_add ((measure_mono hIncl).trans (measure_union_le _ _)) le_rfl
      _ ≤ C * β j S + e + e := add_le_add (add_le_add hFull hE) le_rfl
      _ = _ := by rw [add_assoc, heAdd]
  refine hLeft.trans ?_
  apply ge_of_tendsto _ hComparison
  exact (ENNReal.Tendsto.const_mul (hReference S hS) (Or.inr hC)).add tendsto_const_nhds

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
