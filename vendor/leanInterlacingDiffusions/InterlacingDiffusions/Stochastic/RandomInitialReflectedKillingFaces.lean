module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedLifetime
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedDualTraces
public import InterlacingDiffusions.Stochastic.RandomInitialDualFeller

/-! The common stopped observations approach an interior Y collision or
the physical absorbing endpoint of an actual autonomous dual coordinate. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c₀ : ℝ} {E : ScalarInteriorExhaustion I c₀}
  {y : Ω → Fin (n+1) → ℝ}
  (G : ∀ i : Fin (n+1), RandomInitialInteriorFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    a (fun r => deriv a r-b r) E (fun ω => y ω i))
  (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → I)
  (outer inner : ScalarInteriorExhaustion I c₀)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}

set_option quotPrecheck false
local notation "F" => RandomInitialDualClock.prefixes G

variable (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX (fun r => Real.sqrt (2*a r)) b
  (outer.lower j) (outer.upper j) (scalarInteriorHorizon j)
  (lower (RandomInitialDualClock.prefixes G) w outer j)
  (upper (RandomInitialDualClock.prefixes G) w outer j) (fun i _ => (x i).val))

local notation "κ" => clock F w x outer inner S
local notation "τY" => RandomInitialDualClock.stageClock F
local notation "τ" => lifetime F w x outer inner S

private theorem clock_tendsto_of_finite_lifetime (ω : Ω)
    (hMono : Monotone fun j => κ j ω) {u : ℝ≥0} (hu : τ ω = (u : WithTop ℝ≥0)) :
    Tendsto (fun j => κ j ω) atTop (𝓝 u) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have hr' : (r : WithTop ℝ≥0) < τ ω := (WithTop.coe_lt_coe.mpr hr).trans_eq hu.symm
    obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x outer inner S ω r).mp hr'
    exact eventually_atTop.mpr ⟨j,fun m hm => hj.trans_le (hMono hm)⟩
  · intro r hr
    exact Eventually.of_forall fun j => (WithTop.coe_le_coe.mp
      ((le_iSup (fun m => ((κ m ω : ℝ≥0) : WithTop ℝ≥0)) j).trans_eq hu)).trans_lt hr

/-- The actual capped cutoffs detect the three possible death faces. For a
physical death the matching primal infinite Σ ensures vanishing of the
appropriate dual entry in the determinant. -/
theorem capped_cutoff_death_faces
    (R : ScalarDiffusionRegularOn a b I)
    {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hl : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤ ∨ scalarFellerUpperN a b I c k v = ⊤)
    (hy : ∀ ω, StrictMono (y ω))
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hLife : τ =ᵐ[P] RandomInitialDualClock.lifetime G) (T : ℝ≥0) :
    let Y (j : ℕ) (ω : Ω) := RandomInitialDualClock.raw F j (min T (κ j ω)) ω
    ∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
      (∃ J : Set ℝ, IsCompact J ∧ J ⊆ I ∧ (∀ᶠ j in atTop, ∀ i, Y j ω i ∈ J) ∧
        ∃ i l : Fin (n+1), i ≠ l ∧
          Tendsto (fun j => dist (Y j ω i) (Y j ω l)) atTop (𝓝 0)) ∨
      (∃ i : Fin (n+1),
        (scalarFellerLowerSigma a b I c k v = ⊤ ∧
          Tendsto (fun j => (Y j ω i : EReal)) atTop (𝓝 (scalarAbsorbingLower I))) ∨
        (scalarFellerUpperSigma a b I c k v = ⊤ ∧
          Tendsto (fun j => (Y j ω i : EReal)) atTop (𝓝 (scalarAbsorbingUpper I)))) := by
  intro Y
  have hp := ae_all_iff.mpr fun i =>
    (G i).dual_finite_lifetime_endpoint_of_nonregular R hc hk hv hl hu
  filter_upwards [hMono,hLife,RandomInitialDualClock.finite_death_cases G hy,
    RandomInitialDualClock.tendsto_gap_zero_at_interior_death_of_subcutoff G hy,
    RandomInitialDualClock.eventually_compact_range_of_live_coordinate_subcutoff G,
    RandomInitialDualClock.tendsto_coordinate_endpoint_at_physical_death_of_subcutoff G R.dual,hp]
    with ω hm hLifeω hCases hColl hCompact hExit hSide hT
  obtain ⟨u,huT,huEq,hCase⟩ := hCases T (fun ht => hT (ht.trans_eq hLifeω.symm))
  let r (j : ℕ) := min T (κ j ω)
  have hR (j : ℕ) : r j ≤ τY j ω :=
    (min_le_right _ _).trans (clock_le_wall F w x outer inner S j ω)
  have hTr : Tendsto r atTop (𝓝 u) := by
    have ht := clock_tendsto_of_finite_lifetime G w x outer inner S ω hm (hLifeω.trans huEq)
    simpa only [r,min_eq_right huT] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T)).min ht
  rcases hCase with ⟨hPhysical,_⟩ | ⟨i,hAt⟩
  · obtain ⟨J,hJ,hJI,hY⟩ := hCompact u hPhysical r hR hTr
    exact Or.inl ⟨J,hJ,hJI,hY,hColl u huEq hPhysical r hR hTr⟩
  · have hL := hExit u i hAt r hR hTr
    refine Or.inr ⟨i,?_⟩
    rcases hSide i u hAt with ⟨he,hSigma⟩ | ⟨he,hSigma⟩
    · exact Or.inl ⟨hSigma,he ▸ hL⟩
    · exact Or.inr ⟨hSigma,he ▸ hL⟩

end InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage
