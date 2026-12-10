module

public import InterlacingDiffusions.Stochastic.ReflectedCouplingHorizon
public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonDoob

/-! Extend the observed positions, pushes and driving Brownian vector
together, with one law on continuous paths and exact joint restrictions. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

abbrev ReflectedPathValues (ι κ : Type*) :=
  ((ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × ((ι → ℝ) × (ι → ℝ)))

/-- Use the same observed positions, pushes and drivers at every horizon. -/
def reflectedPathValues {Ω ι κ : Type*}
    (Z : ℝ≥0 → Ω → (ι → ℝ) × (κ → ℝ))
    (L U : ℝ≥0 → Ω → ι → ℝ) (B : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ReflectedPathValues ι κ :=
  (Z t ω,L t ω,U t ω,fun i => B i t ω)

theorem reflectedPathValues_adapted {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [Fintype κ] {ℱ : Filtration ℝ≥0 mΩ}
    {Z : ℝ≥0 → Ω → (ι → ℝ) × (κ → ℝ)} {L U : ℝ≥0 → Ω → ι → ℝ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hZ : StronglyAdapted ℱ Z)
    (hL : StronglyAdapted ℱ L) (hU : StronglyAdapted ℱ U)
    (hB : ∀ i, StronglyAdapted ℱ (B i)) : StronglyAdapted ℱ (reflectedPathValues Z L U B) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  have hV : Measurable (fun ω i => B i t ω) := Measurable.of_eval fun i => (hB i t).measurable
  exact (hZ t).prodMk ((hL t).prodMk ((hU t).prodMk hV.stronglyMeasurable))

private theorem exists_between_lifetime (t : ℝ≥0) {τ : WithTop ℝ≥0}
    (ht : (t : WithTop ℝ≥0) < τ) :
    ∃ u : ℝ≥0, t < u ∧ (u : WithTop ℝ≥0) < τ := by
  by_cases h : τ = ⊤
  · exact ⟨t+1,lt_add_of_pos_right _ zero_lt_one,h ▸ WithTop.coe_lt_top _⟩
  · obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp h
    have htr : t < r := WithTop.coe_lt_coe.mp (ht.trans_eq hr.symm)
    obtain ⟨u,htu,hur⟩ := exists_between htr
    exact ⟨u,htu,(WithTop.coe_lt_coe.mpr hur).trans_eq hr⟩

/-- The coherent finite Doob horizons yield one continuous path law
retaining the actual upper drivers and reflection pushes. -/
theorem exists_reflectedPathMeasure_of_coherent_horizons
    {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [Fintype κ]
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (Z : ℝ≥0 → Ω → (ι → ℝ) × (κ → ℝ))
    (L U : ℝ≥0 → Ω → ι → ℝ) (B : ι → ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hZ : StronglyAdapted ℱ Z) (hL : StronglyAdapted ℱ L) (hU : StronglyAdapted ℱ U)
    (hB : ∀ i, StronglyAdapted ℱ (B i))
    (hZc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun s => Z s ω) t)
    (hLUc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousOn (fun s => L s ω) (Iic t) ∧ ContinuousOn (fun s => U s ω) (Iic t))
    (hBc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => B i t ω))
    (Q : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (Q n)]
    (hAC : ∀ n, Q n ≪ P)
    (hAlive : ∀ n : ℕ, ∀ᵐ ω ∂Q n, ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω)
    (hQ : ∀ m n : ℕ, m ≤ n → ∀ A : Set Ω,
      MeasurableSet[ℱ (m : ℝ≥0)] A → Q n A = Q m A) :
    let W := reflectedPathValues Z L U B
    ∃ (ν : Measure C(ℝ≥0, ReflectedPathValues ι κ))
      (F : ∀ n : ℕ, Ω → ContinuousPathHorizon.Segment (ReflectedPathValues ι κ) n),
      IsProbabilityMeasure ν ∧
      (∀ n : ℕ, Measurable[ℱ (n : ℝ≥0)] (F n)) ∧
      (∀ᵐ ω ∂P, ∀ n : ℕ, ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω →
        ∀ t : Iic (n : ℝ≥0), F n ω t = W t ω) ∧
      ∀ n, ν.map (ContinuousPathHorizon.restrict n) = (Q n).map (F n) := by
  intro W
  apply ContinuousPathHorizon.exists_measure_of_consistent_surviving_horizons P ℱ W τ hτ hNull
    (fun t => (reflectedPathValues_adapted hZ hL hU hB t).measurable)
    _ Q hAC hAlive hQ
  filter_upwards [hZc,hLUc,ae_all_iff.mpr hBc] with ω hz hlu hb t ht
  obtain ⟨u,htu,hu⟩ := exists_between_lifetime t ht
  have hmem : Iic u ∈ 𝓝 t := mem_of_superset (Iio_mem_nhds htu) Iio_subset_Iic_self
  obtain ⟨hl,hu'⟩ := hlu u hu
  have hL' := (hl.continuousWithinAt (mem_Iic.mpr htu.le)).continuousAt hmem
  have hU' := (hu'.continuousWithinAt (mem_Iic.mpr htu.le)).continuousAt hmem
  have hB' := (continuous_pi fun i => hb i).continuousAt (x := t)
  exact (hz t ht).prodMk (hL'.prodMk (hU'.prodMk hB'))

end InterlacingDiffusions.Stochastic
