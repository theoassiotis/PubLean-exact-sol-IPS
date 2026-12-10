module

public import InterlacingDiffusions.Stochastic.DualInterlacingSubcutoffTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerPhysicalDeathSide

/-! At a finite non-surviving observation, the actual lower cutoff row
approaches a collision or one of the two physical absorbing walls. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

variable {Ω : Type*}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion (Ioo l u) (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (δ : ℕ → ℝ)

private theorem absorbingEndpoints_eq (hlu : l < u) :
    scalarAbsorbingLower (Ioo l u) = (l : EReal) ∧
      scalarAbsorbingUpper (Ioo l u) = (u : EReal) := by
  have hCl (e : ℝ) (he : e ∈ Icc l u) :
      (e : EReal) ∈ closure (Real.toEReal '' Ioo l u) :=
    mem_closure_image continuous_coe_real_ereal.continuousAt (by rwa [closure_Ioo hlu.ne])
  have hBnd : closure (Real.toEReal '' Ioo l u) ⊆
      Icc (scalarAbsorbingLower (Ioo l u)) (scalarAbsorbingUpper (Ioo l u)) :=
    closure_minimal (by rintro _ ⟨z,hz,rfl⟩; exact coe_mem_scalarAbsorbingBounds hz) isClosed_Icc
  refine ⟨le_antisymm (hBnd (hCl l ⟨le_rfl,hlu.le⟩)).1 (le_sInf ?_),
    le_antisymm (sSup_le ?_) (hBnd (hCl u ⟨hlu.le,le_rfl⟩)).2⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact EReal.coe_le_coe_iff.mpr hz.1.le
  · rintro _ ⟨z,hz,rfl⟩
    exact EReal.coe_le_coe_iff.mpr hz.2.le

/-- The literal capped sequence approaches an interior lower collision
with a compact interior row, or one of the physical absorbing endpoints
in real coordinates. The clock equals the actual finite death at the limit. -/
theorem capped_cutoff_death_faces
    (hlu : l < u) (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hδ : ∀ j, 0 < δ j) (hδm : Antitone δ) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
    (T : ℝ≥0) :
    let r (j : ℕ) (ω : Ω) := min T (DualInterlacingClock.stageClock F (δ j) j ω)
    let Y (j : ℕ) (ω : Ω) := DualInterlacingClock.raw F j (r j ω) ω
    ∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < DualInterlacingClock.lifetime F δ ω →
    ∃ d ≤ T, DualInterlacingClock.lifetime F δ ω = (d : WithTop ℝ≥0) ∧
      Tendsto (fun j => r j ω) atTop (𝓝 d) ∧
      ((∃ g : Fin (n+1) → ℝ, ¬ Function.Injective g ∧ (∀ k, g k ∈ Ioo l u) ∧
        Tendsto (fun j => Y j ω) atTop (𝓝 g)) ∨
       (∃ k, Tendsto (fun j => Y j ω k) atTop (𝓝 l)) ∨
       (∃ k, Tendsto (fun j => Y j ω k) atTop (𝓝 u))) := by
  intro r Y
  have hEnds := ae_all_iff.mpr fun i => (F i).finite_lifetime_endpoint_boundary hNull R.dual
  have hClocks := DualInterlacingClock.stageClock_tendsto_finite_lifetime F δ hδ hδm hδ0 hGap
  have hInt := ae_all_iff.mpr fun i => (F i).path_mem_before_lifetime
  filter_upwards [hClocks, DualInterlacingClock.finite_death_cases F δ hδ hδ0 hGap,
    DualInterlacingClock.tendsto_raw_of_live_coordinate_subcutoff F δ,
    DualInterlacingClock.tendsto_coordinate_endpoint_at_physical_death_of_subcutoff
      F δ hδ hδ0 hGap hNull R.dual, hEnds, hInt] with ω hK hCases hRaw hTrace hBoundary hIn hDead
  obtain ⟨d,hdT,hd,hCase⟩ := hCases T hDead
  have hR (j : ℕ) : r j ω ≤ DualInterlacingClock.stageClock F (δ j) j ω := min_le_right _ _
  have hTr : Tendsto (fun j => r j ω) atTop (𝓝 d) := by
    have ht := (hK d hd).mono_right nhdsWithin_le_nhds
    simpa only [r,min_eq_right hdT] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T)).min ht
  refine ⟨d,hdT,hd,hTr,?_⟩
  rcases hCase with ⟨hPhysical,hCollision⟩ | ⟨i,hAt⟩
  · exact Or.inl ⟨_,hCollision,fun k => hIn k d (hPhysical k),hRaw d hPhysical (fun j => r j ω) hR hTr⟩
  · have hCon := hTrace d hd i hAt (fun j => r j ω) hR hTr
    obtain ⟨hCl,hOut⟩ := hBoundary i d hAt
    obtain ⟨hL,hU⟩ := absorbingEndpoints_eq hlu
    rcases eq_endpoint_of_mem_interior_closure R.ordConnected hCl hOut with he | he
    · have hConₗ : Tendsto (fun j => (Y j ω i : EReal)) atTop (𝓝 (l : EReal)) := he.trans hL ▸ hCon
      exact Or.inr (Or.inl ⟨i,by simpa only [Function.comp_def,EReal.toReal_coe]
        using (EReal.tendsto_toReal (EReal.coe_ne_top l) (EReal.coe_ne_bot l)).comp hConₗ⟩)
    · have hConᵤ : Tendsto (fun j => (Y j ω i : EReal)) atTop (𝓝 (u : EReal)) := he.trans hU ▸ hCon
      exact Or.inr (Or.inr ⟨i,by simpa only [Function.comp_def,EReal.toReal_coe]
        using (EReal.tendsto_toReal (EReal.coe_ne_top u) (EReal.coe_ne_bot u)).comp hConᵤ⟩)

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
