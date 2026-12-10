module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizon
public import Mathlib.Probability.Process.Stopping

/-! Measurable continuous segment records of a killed process, and their
all-time law under consistent horizon changes of measure. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [Nonempty E]

/-- On survival, a single adapted continuous-segment record stores every
evaluation literally. The representative is constant outside survival
and on a measurable null set that the original filtration sees at zero. -/
theorem exists_adapted_segments_of_survival
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (hτ : IsStoppingTime ℱ τ)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hZ : ∀ t, Measurable[ℱ t] (Z t))
    (hCont : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun u => Z u ω) t) :
    ∃ F : ∀ n : ℕ, Ω → Segment E n,
      (∀ n : ℕ, Measurable[ℱ (n : ℝ≥0)] (F n)) ∧
      ∀ᵐ ω ∂P, ∀ n : ℕ, ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω →
        ∀ t : Iic (n : ℝ≥0), F n ω t = Z t ω := by
  classical
  let bad := {ω | ¬ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → ContinuousAt (fun u => Z u ω) t}
  have hBad : P bad = 0 := ae_iff.mp hCont
  obtain ⟨N,hsub,hN,hN0⟩ := exists_measurable_superset_of_null hBad
  let good (n : ℕ) : Set Ω := {ω | ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω} \ N
  have hGood (n : ℕ) : MeasurableSet[ℱ (n : ℝ≥0)] (good n) := by
    have hSurv : {ω | ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω} =
        {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}ᶜ := by ext ω; simp [not_le]
    change MeasurableSet[ℱ (n : ℝ≥0)] ({ω | ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω} \ N)
    rw [hSurv]
    exact ((hτ (n : ℝ≥0)).compl).diff (ℱ.mono zero_le _ (hNull N hN hN0))
  have hC (n : ℕ) (ω : Ω) (hw : ω ∈ good n) :
      Continuous (fun t : Iic (n : ℝ≥0) => Z t ω) := by
    have h : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → ContinuousAt (fun u => Z u ω) t := by
      by_contra hb
      exact hw.2 (hsub hb)
    apply continuous_iff_continuousAt.2
    intro t
    have ht : ((t : ℝ≥0) : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) :=
      WithTop.coe_le_coe.mpr t.property
    exact (h t (ht.trans_lt hw.1)).comp continuous_subtype_val.continuousAt
  let e : E := Classical.choice ‹Nonempty E›
  let F (n : ℕ) (ω : Ω) : Segment E n :=
    if h : ω ∈ good n then ⟨fun t => Z t ω, hC n ω h⟩ else ContinuousMap.const _ e
  refine ⟨F,?_,?_⟩
  · intro n
    let : MeasurableSpace Ω := ℱ (n : ℝ≥0)
    letI : CompactSpace (Iic (n : ℝ≥0)) := isCompact_iff_compactSpace.mp (isCompact_horizon n)
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    have he : (fun ω => F n ω t) = fun ω => if ω ∈ good n then Z t ω else e := by
      funext ω
      by_cases hw : ω ∈ good n <;> simp [F,hw]
    rw [he]
    exact Measurable.ite (hGood n) ((hZ t).mono (ℱ.mono t.property) le_rfl) measurable_const
  · have he : ∀ᵐ ω ∂P, ω ∉ N := by
      rw [ae_iff]
      simp only [not_not]
      change P N = 0
      exact hN0
    filter_upwards [he] with ω hω n hn t
    have hw : ω ∈ good n := ⟨hn,hω⟩
    simp [F,hw]

variable [CompleteSpace E]

/-- An all-time continuous law for consistent finite-horizon measures of a
killed process. The law at each horizon is the pushforward of its actual
finite-horizon changed measure, along the adapted path record. -/
theorem exists_measure_of_consistent_surviving_horizons
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (hτ : IsStoppingTime ℱ τ)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hZ : ∀ t, Measurable[ℱ t] (Z t))
    (hCont : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun u => Z u ω) t)
    (Q : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (Q n)]
    (hAC : ∀ n, Q n ≪ P)
    (hAlive : ∀ n : ℕ, ∀ᵐ ω ∂Q n, ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω)
    (hQ : ∀ m n : ℕ, m ≤ n → ∀ A : Set Ω,
      MeasurableSet[ℱ (m : ℝ≥0)] A → Q n A = Q m A) :
    ∃ (ν : Measure C(ℝ≥0, E)) (F : ∀ n : ℕ, Ω → Segment E n),
      IsProbabilityMeasure ν ∧
      (∀ n : ℕ, Measurable[ℱ (n : ℝ≥0)] (F n)) ∧
      (∀ᵐ ω ∂P, ∀ n : ℕ, ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω →
        ∀ t : Iic (n : ℝ≥0), F n ω t = Z t ω) ∧
      ∀ n, ν.map (restrict n) = (Q n).map (F n) := by
  obtain ⟨F,hF,hFE⟩ := exists_adapted_segments_of_survival P ℱ Z τ hτ hNull hZ hCont
  have hmF (n : ℕ) : Measurable (F n) := (hF n).mono (ℱ.le _) le_rfl
  let μ (n : ℕ) := (Q n).map (F n)
  letI (n : ℕ) : IsProbabilityMeasure (μ n) :=
    (Measure.isProbabilityMeasure_map_iff (hmF n).aemeasurable).2 inferInstance
  have hμ (m n : ℕ) (h : m ≤ n) : (μ n).map (truncate h) = μ m := by
    have hmn : ((m : ℝ≥0) : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) :=
      WithTop.coe_le_coe.mpr (Nat.cast_le.mpr h)
    have hEq : (truncate h ∘ F n) =ᵐ[Q n] F m := by
      filter_upwards [(hAC n).ae_le hFE,hAlive n] with ω hw hn
      ext t
      rw [Function.comp_apply,truncate_apply,hw n hn,hw m (hmn.trans_lt hn)]
    calc
      (μ n).map (truncate h) = (Q n).map (truncate h ∘ F n) :=
        Measure.map_map (measurable_truncate h) (hmF n)
      _ = (Q n).map (F m) := Measure.map_congr hEq
      _ = μ m := by
        ext A hA
        rw [Measure.map_apply (hmF m) hA,show μ m = (Q m).map (F m) from rfl,
          Measure.map_apply (hmF m) hA]
        exact hQ m n h _ (hF m hA)
  obtain ⟨ν,hν,hνMap⟩ := exists_measure_of_consistent_segments μ hμ
  exact ⟨ν,F,hν,hF,hFE,hνMap⟩

/-- Any collection of evaluations inside a horizon has its prescribed law.
The simultaneous segment identity allows using all times of a past interval,
as well as ordinary finite-dimensional observations. -/
theorem map_evaluations_of_horizon_law {ι : Type*}
    {Z : ℝ≥0 → Ω → E} {ν : Measure C(ℝ≥0, E)} {Q : Measure Ω}
    {n : ℕ} {F : Ω → Segment E n}
    (hF : Measurable F) (hν : ν.map (restrict n) = Q.map F)
    (hEq : ∀ᵐ ω ∂Q, ∀ t : Iic (n : ℝ≥0), F ω t = Z t ω)
    (t : ι → ℝ≥0) (ht : ∀ i, t i ≤ (n : ℝ≥0)) :
    ν.map (fun f i => f (t i)) = Q.map (fun ω i => Z (t i) ω) := by
  let eval (f : Segment E n) (i : ι) := f ⟨t i,ht i⟩
  have heval : Measurable eval :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval (⟨t i,ht i⟩ : Iic (n : ℝ≥0))
  calc
    ν.map (fun f i => f (t i)) = (ν.map (restrict n)).map eval :=
      (Measure.map_map heval (measurable_restrict n)).symm
    _ = (Q.map F).map eval := congrArg _ hν
    _ = Q.map (eval ∘ F) := Measure.map_map heval hF
    _ = Q.map (fun ω i => Z (t i) ω) :=
      Measure.map_congr (hEq.mono fun _ hw => funext fun i => hw ⟨t i,ht i⟩)

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
