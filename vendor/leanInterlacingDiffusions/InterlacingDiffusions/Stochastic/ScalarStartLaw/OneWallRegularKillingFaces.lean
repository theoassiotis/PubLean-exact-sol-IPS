module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNonarrival
public import InterlacingDiffusions.Stochastic.DualInterlacingSubcutoffTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerPhysicalDeathSide

/-! The terminal lower traces of the actual one-wall reflecting system.
The selected finite regular primal wall is a genuine absorbing dual
endpoint, while the other physical endpoint retains its original value. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

variable {Ω ι : Type*} {n : ℕ} {I : Set ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion I (y j)} {x : ι → ℝ} {isLower : Bool} {wall : ℝ}
  (C : Charts isLower wall E x)

include C in
/-- The regular reflecting chart endpoint is literally the corresponding
extended-real physical endpoint of the original open interval. -/
theorem Charts.physical_endpoint_eq :
    (if isLower then scalarAbsorbingLower I else scalarAbsorbingUpper I) = (wall : EReal) := by
  have he : (wall : EReal) ∈ closure (Real.toEReal '' I) :=
    mem_closure_image continuous_coe_real_ereal.continuousAt C.wall_mem
  have hI : closure (Real.toEReal '' I) ⊆ Icc (scalarAbsorbingLower I) (scalarAbsorbingUpper I) :=
    closure_minimal (by rintro _ ⟨z,hz,rfl⟩; exact coe_mem_scalarAbsorbingBounds hz) isClosed_Icc
  obtain ⟨hl,hu⟩ := hI he
  by_cases hs : isLower = true
  · rw [ite_eq_left hs]
    refine le_antisymm hl (le_sInf ?_)
    rintro _ ⟨z,hz,rfl⟩
    exact EReal.coe_le_coe (show wall ≤ z from (show wall < z by
      simpa only [ite_eq_left hs] using C.wall_side z hz).le)
  · rw [ite_eq_right hs]
    refine le_antisymm (sSup_le ?_) hu
    rintro _ ⟨z,hz,rfl⟩
    exact EReal.coe_le_coe (show z ≤ wall from (show z < wall by
      simpa only [ite_eq_right hs] using C.wall_side z hz).le)

variable [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (δ : ℕ → ℝ)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX (fun z => Real.sqrt (2*a z)) b
    (C.outer.lower j) (C.outer.upper j) (scalarInteriorHorizon j)
    (lower F w δ C j) (upper F w δ C j) (fun i _ => x i))

set_option quotPrecheck false
local notation "κ" => clock F w δ C S
local notation "τ" => lifetime F w δ C S
local notation "τY" => fun j => DualInterlacingClock.stageClock F (δ j) j

/-- The increasing actual joint compact clocks converge at every finite
value of their supremum. -/
theorem clock_tendsto_of_finite_lifetime (ω : Ω)
    (hMono : Monotone fun j => κ j ω) {u : ℝ≥0} (hu : τ ω = (u : WithTop ℝ≥0)) :
    Tendsto (fun j => κ j ω) atTop (𝓝 u) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have hr' : (r : WithTop ℝ≥0) < τ ω := (WithTop.coe_lt_coe.mpr hr).trans_eq hu.symm
    obtain ⟨j,hj⟩ := (lt_lifetime_iff F w δ C S ω r).mp hr'
    exact eventually_atTop.mpr ⟨j,fun m hm => hj.trans_le (hMono hm)⟩
  · intro r hr
    exact Eventually.of_forall fun j => (WithTop.coe_le_coe.mp
      ((le_iSup (fun m => ((κ m ω : ℝ≥0) : WithTop ℝ≥0)) j).trans_eq hu)).trans_lt hr

/-- At a non-surviving deterministic observation the actual capped lower
rows converge to an interior collision, the finite regular absorbing
wall of the dual, or the opposite physical endpoint of the dual. -/
theorem capped_cutoff_death_faces
    (R : ScalarDiffusionRegularOn a b I)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hδ : ∀ j, 0 < δ j) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hLife : τ =ᵐ[P] DualInterlacingClock.lifetime F δ) (T : ℝ≥0) :
    let Y (j : ℕ) (ω : Ω) := DualInterlacingClock.raw F j (min T (κ j ω)) ω
    ∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
      (∃ J : Set ℝ, IsCompact J ∧ J ⊆ I ∧ (∀ᶠ j in atTop, ∀ i, Y j ω i ∈ J) ∧
        ∃ i k : Fin (n+1), i ≠ k ∧ Tendsto (fun j => dist (Y j ω i) (Y j ω k)) atTop (𝓝 0)) ∨
      (∃ i : Fin (n+1), Tendsto (fun j => (Y j ω i : EReal)) atTop (𝓝 (wall : EReal))) ∨
      (∃ i : Fin (n+1), Tendsto (fun j => (Y j ω i : EReal)) atTop
        (𝓝 (if isLower then scalarAbsorbingUpper I else scalarAbsorbingLower I))) := by
  intro Y
  have hEnds := ae_all_iff.mpr fun i => (F i).finite_lifetime_endpoint_boundary hNull R.dual
  filter_upwards [hMono,hLife,DualInterlacingClock.finite_death_cases F δ hδ hδ0 hGap,
    DualInterlacingClock.tendsto_gap_zero_at_interior_death_of_subcutoff F δ hδ hδ0 hGap,
    DualInterlacingClock.eventually_compact_range_of_live_coordinate_subcutoff F δ,
    DualInterlacingClock.tendsto_coordinate_endpoint_at_physical_death_of_subcutoff
      F δ hδ hδ0 hGap hNull R.dual,hEnds]
    with ω hm hl hCases hColl hCompact hTrace hBoundary hDead
  obtain ⟨u,huT,huEq,hCase⟩ := hCases T (fun h => hDead (h.trans_eq hl.symm))
  let r (j : ℕ) := min T (κ j ω)
  have hR (j : ℕ) : r j ≤ τY j ω :=
    (min_le_right _ _).trans (clock_le_lower F w δ C S j ω)
  have hTr : Tendsto r atTop (𝓝 u) := by
    have ht := clock_tendsto_of_finite_lifetime C F w δ S ω hm (hl.trans huEq)
    simpa only [r,min_eq_right huT] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T)).min ht
  rcases hCase with ⟨hPhysical,_⟩ | ⟨i,hAt⟩
  · obtain ⟨J,hJ,hJI,hJY⟩ := hCompact u hPhysical r hR hTr
    exact Or.inl ⟨J,hJ,hJI,hJY,hColl u huEq hPhysical r hR hTr⟩
  · have hCon := hTrace u huEq i hAt r hR hTr
    obtain ⟨hIn,hOut⟩ := hBoundary i u hAt
    rcases eq_endpoint_of_mem_interior_closure R.ordConnected hIn hOut with h | h
    · by_cases hs : isLower = true
      · have hw : scalarAbsorbingLower I = (wall : EReal) := by simpa only [ite_eq_left hs] using C.physical_endpoint_eq
        exact Or.inr (Or.inl ⟨i,h.trans hw ▸ hCon⟩)
      · exact Or.inr (Or.inr ⟨i,by simpa only [ite_eq_right hs] using h ▸ hCon⟩)
    · by_cases hs : isLower = true
      · exact Or.inr (Or.inr ⟨i,by simpa only [ite_eq_left hs] using h ▸ hCon⟩)
      · have hw : scalarAbsorbingUpper I = (wall : EReal) := by simpa only [ite_eq_right hs] using C.physical_endpoint_eq
        exact Or.inr (Or.inl ⟨i,h.trans hw ▸ hCon⟩)

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
