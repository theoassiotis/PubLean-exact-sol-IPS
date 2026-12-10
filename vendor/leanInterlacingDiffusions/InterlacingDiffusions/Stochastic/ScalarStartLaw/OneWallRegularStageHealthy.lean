module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCutoffLimit
public import InterlacingDiffusions.Stochastic.InterlacingContactAtomlessness
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity

/-! Fixed positive-time interior and rank strictness of the actual regular two-level state. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

variable {Ω ι : Type*} {n : ℕ} {I : Set ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion I (y j)} {x : ι → ℝ} {isLower : Bool} {wall : ℝ}
  (C : Charts isLower wall E x)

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
set_option maxHeartbeats 125000
set_option Elab.async false
local notation "κ" => clock F w δ C S
local notation "τ" => lifetime F w δ C S

local notation "raw" => rawState C F w δ S
local notation "Z" => state C F w δ S

variable (hδ : ∀ j, 0 < δ j) (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)

set_option maxHeartbeats 950000 in
include hδ hGap in
/-- The actual regular upper coordinate and a specified independently
driven interior dual wall are strictly separated at any positive fixed
time through the closed joint chart cutoff. -/
theorem fixedTime_raw_strict_movingWalls_of_bcPlus
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    (j : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ κ j ω →
      (∀ i k, w.lower i = some k → raw j t ω (.inr k) < raw j t ω (.inl i)) ∧
      (∀ i k, w.upper i = some k → raw j t ω (.inl i) < raw j t ω (.inr k)) := by
  let lo := lower F w δ C j
  let hi := upper F w δ C j
  let X i := prefixEquation F w δ C S j i
  let κY := DualInterlacingClock.stageClock F (δ j) j
  let rawY := DualInterlacingClock.raw F j
  let Y k := DualInterlacingClock.equations F (δ j) j k
  let l := C.inner.lower j
  let u := C.inner.upper j
  have hlu : l < u := C.inner.lower_lt_upper j
  have hDom : Icc l u \ {if isLower then l else u} ⊆ I := by
    rw [show (if isLower then l else u) = wall from C.inner.physical_wall j]
    exact C.inner.chart_subset j
  have D' : ScalarRegularEndpointLimits a b I (if isLower then l else u) :=
    (C.inner.physical_wall j).symm ▸ D
  have hX (i : ι) : ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, (X i).path s ω ∈ Icc l u :=
    Eventually.of_forall fun ω s hs => rawX_mem_inner F w δ C S hδ hGap j ω s hs i
  have hY (k : Fin (n+1)) (ω : Ω) (s : ℝ≥0) (hs : s ≤ κY ω) :
      (Y k).path s ω ∈ Icc ((E k).lower j) ((E k).upper j) := by
    have h := DualInterlacingClock.walls_bounds F (δ j) j ω s k
    rw [DualInterlacingClock.walls_eq_raw F (δ j) j ω hs] at h
    exact h
  let Ly (k : Fin (n+1)) := compactScalarOneWall (Ω := Ω) true ((E k).lower j) ((E k).upper j)
  let Uy (k : Fin (n+1)) := compactScalarOneWall (Ω := Ω) false ((E k).lower j) ((E k).upper j)
  let Y' k := (Y k).toTwoWall (Ly k) (Uy k)
    (Eventually.of_forall fun ω s hs => (hY k ω s hs).1)
    (Eventually.of_forall fun ω s hs => (hY k ω s hs).2)
  have hY' (k : Fin (n+1)) (s : ℝ≥0) (ω : Ω) : (Y' k).path s ω = rawY s ω k := rfl
  have hSep (ω : Ω) (i : ι) : lo i ω t < hi i ω t :=
    lower_lt_upper F w δ C hδ hGap j ω t i
  have hL (i : ι) (k : Fin (n+1)) (hik : w.lower i = some k) :
      ∀ᵐ ω ∂P, ∀ s, s ≤ κ j ω → s ≤ κY ω → lo i ω s = (Y' k).path s ω := by
    apply Eventually.of_forall
    intro ω s _ hs
    simp only [lo,lower,InterlacingWallIndices.wall,hik,DualInterlacingClock.wallPath_apply,hY']
    exact congrFun (DualInterlacingClock.walls_eq_raw F (δ j) j ω hs) k
  have hU (i : ι) (k : Fin (n+1)) (hik : w.upper i = some k) :
      ∀ᵐ ω ∂P, ∀ s, s ≤ κ j ω → s ≤ κY ω → hi i ω s = (Y' k).path s ω := by
    apply Eventually.of_forall
    intro ω s _ hs
    simp only [hi,upper,InterlacingWallIndices.wall,hik,DualInterlacingClock.wallPath_apply,hY']
    exact congrFun (DualInterlacingClock.walls_eq_raw F (δ j) j ω hs) k
  have hAtom (i : ι) (k : Fin (n+1)) :=
    (X i).fixedTime_reflectedWallContact_null_of_bcPlus (Y' k) (hInd i k) R isLower hlu D' hDom
      (((E k).lower_initial j).trans ((E k).upper_initial j))
      (fun _ h => Ioo_subset_Icc_self (C.y_mem_inner j k h)) (R.dual.drift.mono ((E k).inside j)) (hX i) ht
  have hLo (i : ι) (k : Fin (n+1)) : ∀ᵐ ω ∂P, t ≤ κ j ω →
      w.lower i = some k → raw j t ω (.inr k) < raw j t ω (.inl i) := by
    by_cases hik : w.lower i = some k
    · have hWall := hL i k hik
      have hNull := (hAtom i k).1 hWall
      have hAE : ∀ᵐ ω ∂P, ¬(t ≤ κ j ω ∧ t ≤ κY ω ∧ lo i ω t < hi i ω t ∧
          (X i).path t ω = (Y' k).path t ω) := ae_iff.mpr (by simpa only [not_not] using hNull)
      filter_upwards [hAE,hWall,(X i).lower_bound] with ω hω hW hB hτ _
      have hτY := hτ.trans (clock_le_lower F w δ C S j ω)
      have hEq := hW t hτ hτY
      have ht' : (Y' k).path t ω < (X i).path t ω :=
        lt_of_le_of_ne (hEq ▸ hB t hτ) (fun he => hω ⟨hτ,hτY,hSep ω i,he.symm⟩)
      exact ht'
    · exact Eventually.of_forall fun _ _ h => (hik h).elim
  have hHi (i : ι) (k : Fin (n+1)) : ∀ᵐ ω ∂P, t ≤ κ j ω →
      w.upper i = some k → raw j t ω (.inl i) < raw j t ω (.inr k) := by
    by_cases hik : w.upper i = some k
    · have hWall := hU i k hik
      have hNull := (hAtom i k).2 hWall
      have hAE : ∀ᵐ ω ∂P, ¬(t ≤ κ j ω ∧ t ≤ κY ω ∧ lo i ω t < hi i ω t ∧
          (X i).path t ω = (Y' k).path t ω) := ae_iff.mpr (by simpa only [not_not] using hNull)
      filter_upwards [hAE,hWall,(X i).upper_bound] with ω hω hW hB hτ _
      have hτY := hτ.trans (clock_le_lower F w δ C S j ω)
      have hEq := hW t hτ hτY
      have ht' : (X i).path t ω < (Y' k).path t ω :=
        lt_of_le_of_ne (hEq ▸ hB t hτ) (fun he => hω ⟨hτ,hτY,hSep ω i,he⟩)
      exact ht'
    · exact Eventually.of_forall fun _ _ h => (hik h).elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hLo i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hHi i)] with ω hl hu hτ
  exact ⟨fun i k => hl i k hτ,fun i k => hu i k hτ⟩

variable (hPatch : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock F w δ C S j ω → ∀ i,
    rawX F w δ C S j t ω i = path F w δ C S t ω i ∧
      ((S j).equation i).lowerPush ω t = lowerPush F w δ C S t ω i ∧
      ((S j).equation i).upperPush ω t = upperPush F w δ C S t ω i)

include hPatch in
/-- The actual row-ordered state is continuous before the strict lower
killing time. Both rows agree with one continuous compact stage locally. -/
theorem state_continuousAt_before_lifetime :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun s => Z s ω) t := by
  filter_upwards [rawState_eq_state C F w δ S hPatch] with ω hEq t ht
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w δ C S ω t).mp ht
  have hC : Continuous (fun s => raw j s ω) := by
    apply continuous_pi
    intro l
    cases l with
    | inl i => exact (continuous_apply i).comp ((S j).continuous ω)
    | inr k => exact (continuous_apply k).comp (DualInterlacingClock.raw_continuous F j ω)
  apply hC.continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hj] with s hs
  exact (hEq j s hs.le).symm

include hPatch hδ hGap in
set_option maxHeartbeats 900000 in
/-- At every positive deterministic observation, strict survivors have
all coordinates in the physical interior, strictly ordered lower ranks,
and strictly separated prescribed moving-wall incidences. -/
theorem fixedTime_live_state_healthy_of_bcPlus
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω →
      (∀ l, Z t ω l ∈ I) ∧ StrictMono (fun k => Z t ω (.inr k)) ∧
      (∀ i k, w.lower i = some k → Z t ω (.inr k) < Z t ω (.inl i)) ∧
      (∀ i k, w.upper i = some k → Z t ω (.inl i) < Z t ω (.inr k)) := by
  filter_upwards [rawState_eq_state C F w δ S hPatch,
    ae_all_iff.mpr fun j => fixedTime_rawX_interior_of_bcPlus F w δ C S hδ hGap R D j ht,
    ae_all_iff.mpr fun j => fixedTime_raw_strict_movingWalls_of_bcPlus C F w δ S hδ hGap R D hInd j ht]
    with ω hPatchω hInterior hInc hLive
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w δ C S ω t).mp hLive
  rw [← hPatchω j t hj.le]
  have hY := (rawState_mem C F w δ S hδ hGap j ω t hj.le).2
  have hOrd := DualInterlacingClock.walls_strictMono F (hδ j) (hGap j) j ω t
  rw [DualInterlacingClock.walls_eq_raw F (δ j) j ω
    (hj.le.trans (clock_le_lower F w δ C S j ω))] at hOrd
  refine ⟨?_,hOrd,hInc j hj.le⟩
  intro l
  cases l with
  | inl i => exact hInterior j hj i
  | inr k => exact hY k


include hPatch hδ hGap in
/-- Specialize the strict incidences to the merged rank used by either
source block convention. -/
theorem fixedTime_live_rank_interior_of_bcPlus
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {m : ℕ} (rnk : Fin m ≃ ι ⊕ Fin (n+1))
    (hRank : ∀ (u : ι → ℝ) (v : Fin (n+1) → ℝ),
      StrictMono v → (∀ i k, w.lower i = some k → v k < u i) →
      (∀ i k, w.upper i = some k → u i < v k) → StrictMono (Sum.elim u v ∘ rnk))
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → Z t ω ∘ rnk ∈ interiorStrictChamber I m := by
  filter_upwards [fixedTime_live_state_healthy_of_bcPlus C F w δ S hδ hGap hPatch R D hInd ht]
    with ω hω hLive
  obtain ⟨hI,hOrd,hL,hU⟩ := hω hLive
  exact ⟨hRank _ _ hOrd hL hU,fun i => hI (rnk i)⟩


include hPatch hδ hGap in
/-- At a fixed positive live observation there is a neighborhood on
which the original merged state stays live and strictly interior. -/
theorem fixedTime_live_rank_eventually_interior_of_bcPlus
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {m : ℕ} (rnk : Fin m ≃ ι ⊕ Fin (n+1))
    (hRank : ∀ (u : ι → ℝ) (v : Fin (n+1) → ℝ),
      StrictMono v → (∀ i k, w.lower i = some k → v k < u i) →
      (∀ i k, w.upper i = some k → u i < v k) → StrictMono (Sum.elim u v ∘ rnk))
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω →
      ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : WithTop ℝ≥0) < τ ω ∧ Z s ω ∘ rnk ∈ interiorStrictChamber I m := by
  filter_upwards [fixedTime_live_rank_interior_of_bcPlus C F w δ S hδ hGap hPatch R D hInd rnk hRank ht,
    state_continuousAt_before_lifetime C F w δ S hPatch] with ω hGood hC hLive
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w δ C S ω t).mp hLive
  have hObs : ContinuousAt (fun s => Z s ω ∘ rnk) t :=
    continuousAt_pi.mpr fun i => (continuous_apply (rnk i)).continuousAt.comp (hC t hLive)
  have hIn := hObs.preimage_mem_nhds ((isOpen_interiorStrictChamber R.isOpen m).mem_nhds (hGood hLive))
  filter_upwards [Iio_mem_nhds hj,hIn] with s hs hInner
  exact ⟨(lt_lifetime_iff F w δ C S ω s).mpr ⟨j,hs⟩,hInner⟩

include hPatch hδ hGap in
/-- The positive-time killed ranked measure charges only the strict
interior chamber. This is the physical terminal support used by the
ranked kernel test. -/
theorem killed_rankObservation_apply_strictInterior_compl
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {m : ℕ} (rnk : Fin m ≃ ι ⊕ Fin (n+1))
    (hRank : ∀ (u : ι → ℝ) (v : Fin (n+1) → ℝ),
      StrictMono v → (∀ i k, w.lower i = some k → v k < u i) →
      (∀ i k, w.upper i = some k → u i < v k) → StrictMono (Sum.elim u v ∘ rnk))
    {t : ℝ≥0} (ht : 0 < t) :
    (Measure.map (fun ω => Z t ω ∘ rnk)
      (P.restrict {ω | (t : WithTop ℝ≥0) < τ ω})) ((interiorStrictChamber I m)ᶜ) = 0 := by
  let obs (ω : Ω) := Z t ω ∘ rnk
  have hObs : Measurable obs :=
    Measurable.of_eval fun i => (measurable_pi_apply (rnk i)).comp
      (((state_adapted C F w δ S t).mono (ℱ.le t)).measurable)
  have hBad := (isOpen_interiorStrictChamber R.isOpen m).measurableSet.compl
  have hGood := fixedTime_live_rank_interior_of_bcPlus C F w δ S hδ hGap hPatch R D hInd rnk hRank ht
  change (Measure.map obs (P.restrict _)) _ = 0
  rw [Measure.map_apply hObs hBad,Measure.restrict_apply (hObs hBad)]
  apply measure_mono_null_ae (t := (∅ : Set Ω)) _ (measure_empty)
  filter_upwards [hGood] with ω hω hOut
  exact (hOut.1 (hω hOut.2)).elim

/-- Genuine stages have strictly positive lifetime, including when the
upper start is on the finite reflecting wall. -/
theorem lifetime_pos_of_dual
    (hδ : 0 < δ 0) (hGap : ∀ i : Fin n, 2*δ 0 ≤ y i.succ-y i.castSucc)
    (hLife : τ =ᵐ[P] DualInterlacingClock.lifetime F δ) :
    ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < τ ω :=
  hLife.mono fun ω h => h ▸ DualInterlacingClock.lifetime_pos F δ hδ hGap ω

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
