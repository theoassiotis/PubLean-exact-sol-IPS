module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowCompact

/-! On a positive original compact prefix, initial projection is
inactive and the only regulator contacts are the specified moving
ranks and genuine regular endpoints. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowCompact

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {I D : Set ℝ} {c : ℝ}
  {eL eU : Option ℝ}
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {G : MultilevelBuildRowGeometry I D c n eL eU}
  {w : InterlacingWallIndices ι (Fin (n+1))} {ξ : Ω → ι → ℝ}
  {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ}
  (F : MultilevelBuildRowCompact P B hB ℱ hBa hind σ b G w ξ Y)

theorem path_bounds (j : ℕ) (i : ι) (ω : Ω) (t : ℝ≥0) (ht : t ≤ F.clock j ω) :
    F.lower j i ω t ≤ F.path j t ω i ∧ F.path j t ω i ≤ F.upper j i ω t := by
  have h : F.lower j i ω (min t (scalarInteriorHorizon j)) ≤ F.path j t ω i ∧
      F.path j t ω i ≤ F.upper j i ω (min t (scalarInteriorHorizon j)) :=
    (F.family j).bounds i ω t
  simpa only [min_eq_left (ht.trans (F.clock_le_cap j ω))] using h

/-- Restrict the actual compact equation to the joint clock. Neither
the paths nor either regulator is replaced in this restriction. -/
def stagePrefix (j : ℕ) (i : ι) : ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    σ b (F.lower j i) (F.upper j i) (F.clock j) :=
  ((F.family j).equation i).restrictPrefix (F.clock j)
    (.of_forall (F.clock_le_cap j)) (F.lower j i) (F.upper j i)
    (.of_forall fun _ _ _ => rfl) (.of_forall fun _ _ _ => rfl)

theorem prefix_regulators_adapted (j : ℕ) (i : ι) :
    StronglyAdapted ℱ (fun t ω => (F.stagePrefix j i).lowerPush ω t) ∧
    StronglyAdapted ℱ (fun t ω => (F.stagePrefix j i).upperPush ω t) :=
  (F.family j).individual_regulators_adapted (F.lower_adapted j) (F.upper_adapted j) i

theorem ae_initial_eq (j : ℕ) : ∀ᵐ ω ∂P, 0 < F.clock j ω → ∀ i, F.path j 0 ω i = ξ ω i := by
  filter_upwards [F.initial_valid,F.Z_eq] with ω hξ hz h i
  have hLow := h.trans_le (F.clock_le_lower j ω)
  have hr := regularWallCompactClock_strict_before h i
  have hl (k) (hk : w.lower i = some k) : F.Z 0 ω k ≤ ξ ω i := hz 0 ▸ hξ.2.1 i k hk
  have hu (k) (hk : w.upper i = some k) : ξ ω i ≤ F.Z 0 ω k := hz 0 ▸ hξ.2.2 i k hk
  have hLb : F.lower j i ω 0 ≤ ξ ω i := by
    cases hk : w.lower i with
    | some k => simpa only [F.lowerWall_eq j i ω 0 hLow bot_le,hk,Option.elim_some] using hl k hk
    | none =>
      have he := F.lowerWall_eq j i ω 0 hLow bot_le
      rw [hk,Option.elim_none] at he
      rw [he]
      rcases eL.eq_none_or_eq_some with hE | ⟨e,hE⟩
      swap
      ·
        simpa only [MultilevelBuildRowGeometry.outerLower,hE,Option.getD_some] using G.domain_lower e hE _ (hξ.1 i)
      ·
        by_contra! hb
        have hPath : F.path j 0 ω i = G.outerLower j := by
          rw [F.path_initial j i ω]
          change multilevelClipStart ξ (F.lower j) (F.upper j) i ω = _
          rw [multilevelClipStart_apply,he,max_eq_left ((min_le_right _ _).trans hb.le)]
        exact (not_lt_of_ge (hPath.le.trans (G.outerLower_lt_innerLower j hE).le))
          (hr.1 (by simp only [hE,Option.isSome_none]))
  have hUb : ξ ω i ≤ F.upper j i ω 0 := by
    cases hk : w.upper i with
    | some k => simpa only [F.upperWall_eq j i ω 0 hLow bot_le,hk,Option.elim_some] using hu k hk
    | none =>
      have he := F.upperWall_eq j i ω 0 hLow bot_le
      rw [hk,Option.elim_none] at he
      rw [he]
      rcases eU.eq_none_or_eq_some with hE | ⟨e,hE⟩
      swap
      ·
        simpa only [MultilevelBuildRowGeometry.outerUpper,hE,Option.getD_some] using G.domain_upper e hE _ (hξ.1 i)
      ·
        by_contra! hb
        have hPath : F.path j 0 ω i = G.outerUpper j := by
          rw [F.path_initial j i ω]
          change multilevelClipStart ξ (F.lower j) (F.upper j) i ω = _
          rw [multilevelClipStart_apply,min_eq_left (he.trans_le hb.le),
            max_eq_right (F.lower_lt_upper j i ω 0).le,he]
        exact (not_lt_of_ge ((G.innerUpper_lt_outerUpper j hE).le.trans_eq hPath.symm))
          (hr.2 (by simp only [hE,Option.isSome_none]))
  rw [F.path_initial j i ω]
  exact multilevelClipStart_eq ξ _ _ hLb hUb

theorem ae_clock_pos_of_initial (j : ℕ) : ∀ᵐ ω ∂P,
    0 < F.lowerClock j ω →
    (∀ i, (eL = none → G.innerLower j < ξ ω i) ∧ (eU = none → ξ ω i < G.innerUpper j)) →
    0 < F.clock j ω := by
  filter_upwards [F.initial_valid,F.Z_eq] with ω hξ hz hq hArt
  have hStart (i : ι) : F.path j 0 ω i = ξ ω i := by
    apply F.initial_eq_of_mem_outer j i ω hq _ (fun k hk => hz 0 ▸ hξ.2.1 i k hk)
      (fun k hk => hz 0 ▸ hξ.2.2 i k hk)
    apply G.inner_mem_outer j
    constructor
    · rcases eL.eq_none_or_eq_some with hE | ⟨e,hE⟩
      · exact ((hArt i).1 hE).le
      ·
        simpa only [MultilevelBuildRowGeometry.innerLower,hE,Option.getD_some] using G.domain_lower e hE _ (hξ.1 i)
    · rcases eU.eq_none_or_eq_some with hE | ⟨e,hE⟩
      · exact ((hArt i).2 hE).le
      ·
        simpa only [MultilevelBuildRowGeometry.innerUpper,hE,Option.getD_some] using G.domain_upper e hE _ (hξ.1 i)
  have hq₀ := boundedClosedExitTime_before (F.q j) _ ω 0 hq
  have hSpace : 0 < regularWallVectorSensor (fun _ : ι => eL.isSome) (fun _ => eU.isSome)
      (G.innerLower j) (G.innerUpper j) (F.path j 0 ω) := by
    refine regularWallVectorSensor_pos_iff.mpr fun i => ?_
    rw [hStart i]
    exact ⟨fun hi => (hArt i).1 (by cases eL <;> simp_all),
      fun hi => (hArt i).2 (by cases eU <;> simp_all)⟩
  exact boundedClosedExitTime_pos_of_positive_initial (F.jointSensor j) _ ω (F.jointSensor_continuous j ω)
    (lt_min hq₀ hSpace) (scalarInteriorHorizon_pos j)

theorem ae_exists_positive_clock : ∀ᵐ ω ∂P, ∃ j, 0 < F.clock j ω := by
  filter_upwards [F.initial_valid,ae_all_iff.mpr F.ae_clock_pos_of_initial] with ω hξ hp
  have h := Filter.eventually_all.mpr (fun i => G.eventually_strict_artificial (ξ ω i) (hξ.1 i))
  exact ((F.lowerClock_cofinal ω 0).and h).exists.imp fun j hj => hp j hj.1 hj.2

theorem ae_incidence (j : ℕ) : ∀ᵐ ω ∂P, 0 < F.clock j ω → ∀ t ≤ F.clock j ω,
    (∀ i k, w.lower i = some k → Y t ω k ≤ F.path j t ω i) ∧
    (∀ i k, w.upper i = some k → F.path j t ω i ≤ Y t ω k) := by
  filter_upwards [F.Z_eq] with ω hz h t ht
  have hPos := h.trans_le (F.clock_le_lower j ω)
  have hTime := ht.trans (F.clock_le_lower j ω)
  constructor
  · intro i k hk
    simpa only [F.lowerWall_eq j i ω t hPos hTime,hk,Option.elim_some,hz t]
      using (F.path_bounds j i ω t ht).1
  · intro i k hk
    simpa only [F.upperWall_eq j i ω t hPos hTime,hk,Option.elim_some,hz t]
      using (F.path_bounds j i ω t ht).2

/-- A contact of the compact equation on a live prefix is at a moving
rank or the indicated genuine regular physical wall. -/
theorem lower_contact_of_eq (j : ℕ) (i : ι) (ω : Ω) (h : 0 < F.clock j ω) (t : ℝ≥0)
    (hTime : t ≤ F.clock j ω) (ht : F.path j t ω i = F.lower j i ω t) :
    MultilevelRowContact (w.lower i) eL (F.Z t ω) (F.path j t ω i) := by
  have hτ := F.clock_le_lower j ω
  rw [F.lowerWall_eq j i ω t (h.trans_le hτ) (hTime.trans hτ)] at ht
  cases hk : w.lower i with
  | some k => exact Or.inl ⟨k,rfl,by simpa only [hk,Option.elim_some] using ht⟩
  | none =>
    rcases eL.eq_none_or_eq_some with hE | ⟨e,hE⟩
    swap
    · exact Or.inr ⟨e,rfl,hE,by simpa only [hk,Option.elim_none,
        MultilevelBuildRowGeometry.outerLower,hE,Option.getD_some] using ht⟩
    ·
      have hPad := G.outerLower_lt_innerLower j hE
      have hInner := (F.path_mem_inner j ω h t hTime i).1
      simp only [hk,Option.elim_none] at ht
      linarith only [hPad,hInner,ht]

theorem ae_lower_contact (j : ℕ) (i : ι) : ∀ᵐ ω ∂P, 0 < F.clock j ω →
    ∀ᵐ t ∂((F.stagePrefix j i).lowerPush ω).measure.restrict (Iic (F.clock j ω)),
      MultilevelRowContact (w.lower i) eL (Y t ω) (F.path j t ω i) := by
  filter_upwards [(F.stagePrefix j i).lower_contact,F.Z_eq] with ω hc hz h
  filter_upwards [hc,ae_restrict_mem measurableSet_Iic] with t ht hTime
  rw [← hz t]
  exact F.lower_contact_of_eq j i ω h t hTime ht

/-- A contact of the compact equation on a live prefix is at a moving
rank or the indicated genuine regular physical wall. -/
theorem upper_contact_of_eq (j : ℕ) (i : ι) (ω : Ω) (h : 0 < F.clock j ω) (t : ℝ≥0)
    (hTime : t ≤ F.clock j ω) (ht : F.path j t ω i = F.upper j i ω t) :
    MultilevelRowContact (w.upper i) eU (F.Z t ω) (F.path j t ω i) := by
  have hτ := F.clock_le_lower j ω
  rw [F.upperWall_eq j i ω t (h.trans_le hτ) (hTime.trans hτ)] at ht
  cases hk : w.upper i with
  | some k => exact Or.inl ⟨k,rfl,by simpa only [hk,Option.elim_some] using ht⟩
  | none =>
    rcases eU.eq_none_or_eq_some with hE | ⟨e,hE⟩
    swap
    · exact Or.inr ⟨e,rfl,hE,by simpa only [hk,Option.elim_none,
        MultilevelBuildRowGeometry.outerUpper,hE,Option.getD_some] using ht⟩
    ·
      have hPad := G.innerUpper_lt_outerUpper j hE
      have hInner := (F.path_mem_inner j ω h t hTime i).2
      simp only [hk,Option.elim_none] at ht
      linarith only [hPad,hInner,ht]

theorem ae_upper_contact (j : ℕ) (i : ι) : ∀ᵐ ω ∂P, 0 < F.clock j ω →
    ∀ᵐ t ∂((F.stagePrefix j i).upperPush ω).measure.restrict (Iic (F.clock j ω)),
      MultilevelRowContact (w.upper i) eU (Y t ω) (F.path j t ω i) := by
  filter_upwards [(F.stagePrefix j i).upper_contact,F.Z_eq] with ω hc hz h
  filter_upwards [hc,ae_restrict_mem measurableSet_Iic] with t ht hTime
  rw [← hz t]
  exact F.upper_contact_of_eq j i ω h t hTime ht

end InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowCompact
