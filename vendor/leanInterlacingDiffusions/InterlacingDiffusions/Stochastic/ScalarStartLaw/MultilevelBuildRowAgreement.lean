module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowContacts
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRowInitialEvent

/-! Path and push compatibility across actual nested compact
constructions on the original Brownian basis. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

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

theorem walls_nested (j m : ℕ) (hjm : j ≤ m) (i : ι) (ω : Ω)
    (hj : 0 < F.clock j ω) (hm : 0 < F.clock m ω)
    (t : ℝ≥0) (ht : t ≤ min (F.clock j ω) (F.clock m ω)) :
    (F.lower m i ω t ≤ F.lower j i ω t ∧ F.upper j i ω t ≤ F.upper m i ω t) ∧
    (F.lower j i ω t = F.lower m i ω t ∨ F.lower j i ω t < F.path j t ω i) ∧
    (F.upper j i ω t = F.upper m i ω t ∨ F.path j t ω i < F.upper j i ω t) := by
  have hCutJ := F.clock_le_lower j ω
  have hCutM := F.clock_le_lower m ω
  have htJ := (le_min_iff.mp ht).1
  have htM := (le_min_iff.mp ht).2
  rw [F.lowerWall_eq j i ω t (hj.trans_le hCutJ) (htJ.trans hCutJ),
    F.lowerWall_eq m i ω t (hm.trans_le hCutM) (htM.trans hCutM),
    F.upperWall_eq j i ω t (hj.trans_le hCutJ) (htJ.trans hCutJ),
    F.upperWall_eq m i ω t (hm.trans_le hCutM) (htM.trans hCutM)]
  have hInner := F.path_mem_inner j ω hj t htJ i
  have hL :
      (w.lower i).elim (G.outerLower m) (F.Z t ω) ≤ (w.lower i).elim (G.outerLower j) (F.Z t ω) ∧
      ((w.lower i).elim (G.outerLower j) (F.Z t ω) = (w.lower i).elim (G.outerLower m) (F.Z t ω) ∨
        (w.lower i).elim (G.outerLower j) (F.Z t ω) < F.path j t ω i) := by
    rcases (w.lower i).eq_none_or_eq_some with h | ⟨k,h⟩
    · simp only [h,Option.elim_none]
      refine ⟨G.outerLower_antitone hjm,?_⟩
      rcases eL.eq_none_or_eq_some with hl | ⟨e,hl⟩
      · exact Or.inr ((G.outerLower_lt_innerLower j hl).trans_le hInner.1)
      · exact Or.inl (by simp only [MultilevelBuildRowGeometry.outerLower,hl,Option.getD_some])
    · simp only [h,Option.elim_some,le_refl,true_or,true_and]
  have hU :
      (w.upper i).elim (G.outerUpper j) (F.Z t ω) ≤ (w.upper i).elim (G.outerUpper m) (F.Z t ω) ∧
      ((w.upper i).elim (G.outerUpper j) (F.Z t ω) = (w.upper i).elim (G.outerUpper m) (F.Z t ω) ∨
        F.path j t ω i < (w.upper i).elim (G.outerUpper j) (F.Z t ω)) := by
    rcases (w.upper i).eq_none_or_eq_some with h | ⟨k,h⟩
    · simp only [h,Option.elim_none]
      refine ⟨G.outerUpper_monotone hjm,?_⟩
      rcases eU.eq_none_or_eq_some with hu | ⟨e,hu⟩
      · exact Or.inr (hInner.2.trans_lt (G.innerUpper_lt_outerUpper j hu))
      · exact Or.inl (by simp only [MultilevelBuildRowGeometry.outerUpper,hu,Option.getD_some])
    · simp only [h,Option.elim_some,le_refl,true_or,true_and]
  exact ⟨⟨hL.1,hU.1⟩,hL.2,hU.2⟩

/-- The original equations and both actual regulators agree through
the smaller cutoff on the joint initial event. Off that event we can
compare the larger prefix with itself. -/
theorem ae_agree_ordered (j m : ℕ) (hjm : j ≤ m)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ) (L K : ℝ≥0)
    (hb : LipschitzOnWith L b (Icc (G.outerLower m) (G.outerUpper m)))
    (hN : ∀ x ∈ Icc (G.outerLower m) (G.outerUpper m),
      ∀ y ∈ Icc (G.outerLower m) (G.outerUpper m), x ≠ y → (σ x-σ y)^2 ≤ (K : ℝ)*ρ |x-y|) :
    ∀ᵐ ω ∂P, 0 < F.clock j ω → 0 < F.clock m ω → ∀ t ≤ min (F.clock j ω) (F.clock m ω), ∀ i,
      F.path j t ω i = F.path m t ω i ∧
      (F.stagePrefix j i).lowerPush ω t = (F.stagePrefix m i).lowerPush ω t ∧
      (F.stagePrefix j i).upperPush ω t = (F.stagePrefix m i).upperPush ω t := by
  let q t ω := min (F.jointSensor j t ω) (F.jointSensor m t ω)
  let T := min (scalarInteriorHorizon j) (scalarInteriorHorizon m)
  let τ := boundedClosedExitTime q T
  have hτ (ω : Ω) : τ ω = min (F.clock j ω) (F.clock m ω) :=
    boundedClosedExitTime_min_sensor_horizon _ _ _ _ ω
  have hτj (ω : Ω) : τ ω ≤ F.clock j ω := (hτ ω).trans_le (min_le_left _ _)
  have hτm (ω : Ω) : τ ω ≤ F.clock m ω := (hτ ω).trans_le (min_le_right _ _)
  let A := {ω | 0 < F.clock j ω} ∩ {ω | 0 < F.clock m ω}
  have hA : MeasurableSet[ℱ 0] A := (F.clock_pos_event j).inter (F.clock_pos_event m)
  have hqA : StronglyAdapted ℱ q := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((F.jointSensor_adapted j t).prodMk (F.jointSensor_adapted m t))
  have hqC : ∀ᵐ ω ∂P, Continuous (fun t => q t ω) :=
    Eventually.of_forall fun ω => (F.jointSensor_continuous j ω).min (F.jointSensor_continuous m ω)
  have hCarrier : Icc (G.outerLower j) (G.outerUpper j) ⊆ Icc (G.outerLower m) (G.outerUpper m) :=
    Icc_subset_Icc (G.outerLower_antitone hjm) (G.outerUpper_monotone hjm)
  have hEach (i : ι) : ∀ᵐ ω ∂P, 0 < F.clock j ω → 0 < F.clock m ω → ∀ t ≤ τ ω,
      F.path j t ω i = F.path m t ω i ∧
      (F.stagePrefix j i).lowerPush ω t = (F.stagePrefix m i).lowerPush ω t ∧
      (F.stagePrefix j i).upperPush ω t = (F.stagePrefix m i).upperPush ω t := by
    let U := F.stagePrefix j i
    let R := (F.stagePrefix m i).restrictPrefix τ (.of_forall hτm) (F.lower m i) (F.upper m i)
      (.of_forall fun _ _ _ => rfl) (.of_forall fun _ _ _ => rfl)
    have hWall (ω : Ω) (h : ω ∈ A) (t : ℝ≥0) (ht : t ≤ τ ω) :=
      F.walls_nested j m hjm i ω h.1 h.2 t ((hτ ω) ▸ ht)
    have hLower : ∀ᵐ ω ∂P, ω ∈ A → ∀ t ≤ τ ω, F.lower m i ω t ≤ U.path t ω := by
      exact Eventually.of_forall fun ω h t ht => (hWall ω h t ht).1.1.trans
        (F.path_bounds j i ω t (ht.trans (hτj ω))).1
    have hUpper : ∀ᵐ ω ∂P, ω ∈ A → ∀ t ≤ τ ω, U.path t ω ≤ F.upper m i ω t := by
      exact Eventually.of_forall fun ω h t ht => (F.path_bounds j i ω t (ht.trans (hτj ω))).2.trans
        (hWall ω h t ht).1.2
    have hLC : ∀ᵐ ω ∂P, ω ∈ A → ∀ᵐ t ∂(U.lowerPush ω).measure.restrict (Iic (τ ω)),
        U.path t ω = F.lower m i ω t := by
      filter_upwards [U.lower_contact] with ω hU h
      have hR := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hτj ω)) hU
      filter_upwards [hR,ae_restrict_mem measurableSet_Iic] with t he ht
      rcases (hWall ω h t ht).2.1 with hEq | hLt
      · exact he.trans hEq
      · exact (hLt.ne he.symm).elim
    have hUC : ∀ᵐ ω ∂P, ω ∈ A → ∀ᵐ t ∂(U.upperPush ω).measure.restrict (Iic (τ ω)),
        U.path t ω = F.upper m i ω t := by
      filter_upwards [U.upper_contact] with ω hU h
      have hR := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hτj ω)) hU
      filter_upwards [hR,ae_restrict_mem measurableSet_Iic] with t he ht
      rcases (hWall ω h t ht).2.2 with hEq | hLt
      · exact he.trans hEq
      · exact (hLt.ne he).elim
    classical
    let V := initialEventReflectedPrefix U R A hA (.of_forall fun ω _ => hτj ω)
      hLower hUpper hLC hUC
    have hVPath (t : ℝ≥0) (ω : Ω) (h : ω ∈ A) : V.path t ω = U.path t ω := by
      simp [V,initialEventReflectedPrefix,Set.piecewise,h]
    have hVPath' (t : ℝ≥0) (ω : Ω) (h : ω ∉ A) : V.path t ω = R.path t ω := by
      simp [V,initialEventReflectedPrefix,Set.piecewise,h]
    have hVLower (t : ℝ≥0) (ω : Ω) (h : ω ∈ A) : V.lowerPush ω t = U.lowerPush ω t := by
      simp [V,initialEventReflectedPrefix,Set.piecewise,h]
    have hVUpper (t : ℝ≥0) (ω : Ω) (h : ω ∈ A) : V.upperPush ω t = U.upperPush ω t := by
      simp [V,initialEventReflectedPrefix,Set.piecewise,h]
    have hV : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, V.path t ω ∈ Icc (G.outerLower m) (G.outerUpper m) := by
      exact Eventually.of_forall fun ω t _ => by
        by_cases h : ω ∈ A
        · rw [hVPath t ω h]
          exact hCarrier ((F.family j).domain i ω t)
        · rw [hVPath' t ω h]
          exact (F.family m).domain i ω t
    have hR : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, R.path t ω ∈ Icc (G.outerLower m) (G.outerUpper m) :=
      .of_forall fun ω t _ => (F.family m).domain i ω t
    have hStart : V.path 0 =ᵐ[P] R.path 0 := by
      filter_upwards [F.ae_initial_eq j,F.ae_initial_eq m] with ω hj hm
      by_cases h : ω ∈ A
      · rw [hVPath 0 ω h]
        exact (hj h.1 i).trans (hm h.2 i).symm
      · exact hVPath' 0 ω h
    have huv := V.path_push_unique_of_contact R (q := q) (T := T) hqA hqC hρ K hN hV hR L hb hStart
      (.of_forall fun ω t _ => F.lower_lt_upper m i ω t)
    filter_upwards [huv] with ω h hj hm t ht
    have hmem : ω ∈ A := ⟨hj,hm⟩
    obtain ⟨hp,hl,hu⟩ := h t ht
    rw [hVPath t ω hmem] at hp
    rw [hVLower t ω hmem] at hl
    rw [hVUpper t ω hmem] at hu
    exact ⟨hp,hl,hu⟩
  filter_upwards [ae_all_iff.mpr hEach] with ω h hj hm t ht i
  exact h i hj hm t ((hτ ω).symm ▸ ht)

variable {ρ : ℝ → ℝ} (hρ : YWModulusData ρ) (L : ℝ≥0) (K : ℕ → ℝ≥0)
    (hb : ∀ j, LipschitzOnWith L b (Icc (G.outerLower j) (G.outerUpper j)))
    (hN : ∀ j, ∀ x ∈ Icc (G.outerLower j) (G.outerUpper j),
      ∀ y ∈ Icc (G.outerLower j) (G.outerUpper j), x ≠ y → (σ x-σ y)^2 ≤ (K j : ℝ)*ρ |x-y|)

include hρ hb hN in
theorem ae_agree (j m : ℕ) :
    ∀ᵐ ω ∂P, 0 < F.clock j ω → 0 < F.clock m ω → ∀ t ≤ min (F.clock j ω) (F.clock m ω), ∀ i,
      F.path j t ω i = F.path m t ω i ∧
      (F.stagePrefix j i).lowerPush ω t = (F.stagePrefix m i).lowerPush ω t ∧
      (F.stagePrefix j i).upperPush ω t = (F.stagePrefix m i).upperPush ω t := by
  rcases le_total j m with hjm | hmj
  · exact F.ae_agree_ordered j m hjm hρ L (K m) (hb m) (hN m)
  · filter_upwards [F.ae_agree_ordered m j hmj hρ L (K j) (hb j) (hN j)]
      with ω h hj hm t ht i
    obtain ⟨hp,hl,hu⟩ := h hm hj t (le_min (le_min_iff.mp ht).2 (le_min_iff.mp ht).1) i
    exact ⟨hp.symm,hl.symm,hu.symm⟩

include hρ hb hN in
theorem ae_clock_monotone : ∀ᵐ ω ∂P, Monotone (fun j => F.clock j ω) := by
  filter_upwards [ae_all_iff.mpr F.ae_initial_eq,ae_all_iff.mpr F.ae_clock_pos_of_initial,
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (F.ae_agree hρ L K hb hN j))] with ω hInit hPos hAgree j m hjm
  by_cases hj : 0 < F.clock j ω
  · have hLow := F.lowerClock_monotone ω hjm
    have hStart := regularWallCompactClock_strict_before hj
    have hArt (i : ι) : (eL = none → G.innerLower m < ξ ω i) ∧ (eU = none → ξ ω i < G.innerUpper m) := by
      rw [← hInit j hj i]
      exact ⟨fun hl => (G.innerLower_antitone hjm).trans_lt ((hStart i).1 (by simp only [hl,Option.isSome_none])),
        fun hu => ((hStart i).2 (by simp only [hu,Option.isSome_none])).trans_le (G.innerUpper_monotone hjm)⟩
    have hm := hPos m ((hj.trans_le (F.clock_le_lower j ω)).trans_le hLow) hArt
    have hStartM := regularWallCompactClock_strict_before hm
    exact regularWallCompactClock_mono_of_prefix_agreement (F.q_continuous m ω) (F.path_continuous m ω)
      (fun i => ⟨fun h => ((hStartM i).1 h).le,fun h => ((hStartM i).2 h).le⟩)
      (G.innerLower_antitone hjm) (G.innerUpper_monotone hjm) hLow
      (fun t ht => funext fun i => (hAgree j m hj hm t ht i).1)
  · exact (not_lt.mp hj).trans bot_le

/-- The compatible compact equations, suitable for gluing their actual
paths and regulators. The lifetime is the supremum of their common cutoffs. -/
def toStages : MultilevelBuildRowStages P B hB ℱ hBa hind σ b D w ξ Y eL eU where
  clock := F.clock
  clock_stop := F.clock_stopping
  clock_mono := F.ae_clock_monotone hρ L K hb hN
  lower := F.lower
  upper := F.upper
  equation := F.stagePrefix
  initial := F.ae_initial_eq
  lower_adapted := fun j i => (F.prefix_regulators_adapted j i).1
  upper_adapted := fun j i => (F.prefix_regulators_adapted j i).2
  overlap := F.ae_agree hρ L K hb hN
  domain := fun j => .of_forall fun ω _ t _ i => G.outer_mem j ((F.family j).domain i ω t)
  incidence := F.ae_incidence
  lower_contact := F.ae_lower_contact
  upper_contact := F.ae_upper_contact

end InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowCompact
