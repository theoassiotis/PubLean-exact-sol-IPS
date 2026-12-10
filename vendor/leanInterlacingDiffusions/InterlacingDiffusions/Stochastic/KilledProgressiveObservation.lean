module

public import InterlacingDiffusions.Stochastic.FullMeasureTrace
public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Progressively measurable versions of original killed observations
obtained by exhausting their genuine live prefixes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

/-- The graph of strict survival is measurable on each original finite
filtration horizon, including its final deterministic time. -/
theorem stoppingTime_survival_measurableSet
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0) :
    @MeasurableSet (Iic T × Ω) (MeasurableSpace.prod inferInstance (ℱ T))
      {p | (p.1.val : WithTop ℝ≥0) < τ p.2} := by
  letI : MeasurableSpace Ω := ℱ T
  have hFirst : Measurable (fun p : Iic T × Ω => (p.1.val : WithTop ℝ≥0)) :=
    WithTop.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst)
  have hCapped : Measurable (fun ω => min (τ ω) (T : WithTop ℝ≥0)) :=
    (hτ.min_const T).measurable_of_le (fun ω => min_le_right (τ ω) _)
  have hLater : MeasurableSet {ω | (T : WithTop ℝ≥0) < τ ω} := hτ.measurableSet_gt T
  have hEq : {p : Iic T × Ω | (p.1.val : WithTop ℝ≥0) < τ p.2} =
      {p | (p.1.val : WithTop ℝ≥0) < min (τ p.2) (T : WithTop ℝ≥0)} ∪
        Prod.snd ⁻¹' {ω | (T : WithTop ℝ≥0) < τ ω} := by
    ext p
    have hp : (p.1.val : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) :=
      WithTop.coe_le_coe.mpr p.1.property
    change _ ↔ _ ∨ _
    constructor
    · intro h
      rcases lt_or_eq_of_le hp with hlt | he
      · exact Or.inl (lt_min h hlt)
      · right
        exact he ▸ h
    · rintro (h | h)
      · exact (show (p.1.val : WithTop ℝ≥0) < min (τ p.2) (T : WithTop ℝ≥0) from h).trans_le
          (min_le_left _ _)
      · exact hp.trans_lt h
  rw [hEq]
  exact (measurableSet_lt hFirst (hCapped.comp measurable_snd)).union
    (measurable_snd hLater)

/-- One may repair a strongly adapted process on one initial null set
when it has continuous paths almost surely. The resulting process is
progressive in the original filtration. -/
theorem exists_progressive_continuous_version
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E] [PseudoMetrizableSpace E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (z₀ : E) (X : ℝ≥0 → Ω → E) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∃ X' : ℝ≥0 → Ω → E, IsStronglyProgressive ℱ X' ∧
      (∀ ω, Continuous (fun t => X' t ω)) ∧ ∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω := by
  classical
  obtain ⟨A,_,hA,hGood⟩ := exists_measurable_full_set hXc
  have hA₀ : MeasurableSet[ℱ 0] A :=
    (hNull Aᶜ (ae_iff.mp hA)).of_compl
  let X' (t : ℝ≥0) (ω : Ω) := if ω ∈ A then X t ω else z₀
  have hA' : StronglyAdapted ℱ X' := fun t =>
    (hXa t).ite (ℱ.mono bot_le _ hA₀) stronglyMeasurable_const
  have hC (ω : Ω) : Continuous (fun t => X' t ω) := by
    by_cases hω : ω ∈ A
    · simpa only [X',ite_eq_left hω] using hGood ω hω
    · simpa only [X',ite_eq_right hω] using (continuous_const (y := z₀))
  exact ⟨X',hA'.isStronglyProgressive_of_continuous hC,hC,
    hA.mono fun ω hω t => ite_eq_left hω⟩

/-- The killed observation has a progressively measurable version when
genuine progressively measurable chart paths eventually agree at each
live time. The version agrees simultaneously at every time, including
the chosen cemetery value once the original clock expires. -/
theorem exists_progressive_killed_observation
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E] [PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (z₀ : E) (Z : ℝ≥0 → Ω → E)
    (Zchart : ℕ → ℝ≥0 → Ω → E) (hChart : ∀ j, IsStronglyProgressive ℱ (Zchart j))
    (hEq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ∀ᶠ j in atTop, Zchart j t ω = Z t ω) :
    ∃ X : ℝ≥0 → Ω → E, IsProgressive ℱ X ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = if (t : WithTop ℝ≥0) < τ ω then Z t ω else z₀ := by
  classical
  obtain ⟨A,_,hA,hGood⟩ := exists_measurable_full_set hEq
  have hA₀ : MeasurableSet[ℱ 0] A := (hNull Aᶜ (ae_iff.mp hA)).of_compl
  let Y (j : ℕ) (t : ℝ≥0) (ω : Ω) :=
    if ω ∈ A ∧ (t : WithTop ℝ≥0) < τ ω then Zchart j t ω else z₀
  let X (t : ℝ≥0) (ω : Ω) :=
    if ω ∈ A ∧ (t : WithTop ℝ≥0) < τ ω then Z t ω else z₀
  have hY (j : ℕ) : IsProgressive ℱ (Y j) := by
    intro T
    letI : MeasurableSpace Ω := ℱ T
    have hA' : MeasurableSet (Prod.snd ⁻¹' A : Set (Iic T × Ω)) :=
      measurable_snd (ℱ.mono bot_le _ hA₀)
    have hMask := hA'.inter (stoppingTime_survival_measurableSet hτ T)
    exact Measurable.ite hMask ((hChart j).isProgressive T) measurable_const
  have hLim : Tendsto Y atTop (𝓝 X) := by
    rw [tendsto_pi_nhds]
    intro t
    rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ A ∧ (t : WithTop ℝ≥0) < τ ω
    · apply tendsto_const_nhds.congr'
      filter_upwards [hGood ω hω.1 t hω.2] with j he
      simp only [Y,X,if_pos hω,he]
    · simp only [Y,X,if_neg hω,tendsto_const_nhds]
  refine ⟨X,(isStronglyProgressive_of_tendsto (fun j => (hY j).isStronglyProgressive)
    hLim).isProgressive,?_⟩
  filter_upwards [hA] with ω hω t
  simp only [X,hω,true_and]

end InterlacingDiffusions.Stochastic
