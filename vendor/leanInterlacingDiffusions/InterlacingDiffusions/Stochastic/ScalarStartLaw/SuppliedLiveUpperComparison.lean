module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedPredeathPairAgreement
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedLiveLowerCharts

/-! Compare a supplied upper SDER with the compact reference on eligible
initial fibres. The comparison uses the literal joint clocks of the two
upper paths and retains both genuine regulators. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

private theorem stieltjes_restrict_Iic_zero
    (k : StieltjesFunction ℝ≥0) (hk : Continuous k) :
    k.measure.restrict (Iic 0) = 0 := by
  have hset : Iic (0 : ℝ≥0) = {0} := by
    ext t
    exact ⟨fun h => le_antisymm h bot_le, fun h => h.le⟩
  rw [hset, Measure.restrict_eq_zero, k.measure_singleton,
    hk.continuousAt.continuousWithinAt.leftLim_eq, sub_self, ENNReal.ofReal_zero]

variable {Ω ι κ : Type*} [Fintype ι] [Nonempty ι] [LT κ]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {w : InterlacingWallIndices ι κ}
  {X : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → κ → ℝ} {r : Ω → ℝ≥0}
  {outerL outerU l u : ℝ} {T : ℝ≥0} {lo hi : ι → Ω → C(ℝ≥0,ℝ)} {x : ι → ℝ}
  {q : ℝ≥0 → Ω → ℝ} {E : Set Ω}

set_option maxHeartbeats 1700000 in
/-- The literal compact clock and original upper path agree on the eligible
initial fibres. The supplied prefix need only cover the lower clock on
those fibres. Its regulators retain their original identities on the
whole common closed prefix. -/
theorem SuppliedRankedReflectedPrefix.compact_live_upper_agreement
    (S : CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b outerL outerU T lo hi (fun i _ => x i))
    (U : SuppliedRankedReflectedPrefix P B hB ℱ hBa hind σ b w X Y r)
    (hE : MeasurableSet[ℱ 0] E) (hqA : StronglyAdapted ℱ q)
    (hqC : ∀ᵐ ω ∂P, Continuous (fun t => q t ω)) (hq0 : ∀ᵐ ω ∂P, ω ∈ E → 0 ≤ q 0 ω)
    (hXA : StronglyAdapted ℱ X) (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hx : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i) (hxI : ∀ i, x i ∈ Icc l u)
    (hpadL : outerL < l) (hpadU : u < outerU)
    (hsep : ∀ i ω t, t ≤ T → lo i ω t < hi i ω t)
    (hCover : ∀ᵐ ω ∂P, ω ∈ E → boundedClosedExitTime q T ω ≤ r ω)
    (hInc : ∀ᵐ ω ∂P, ω ∈ E → ∀ t ≤ boundedClosedExitTime q T ω,
      (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
      (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))
    (hWalls : ∀ᵐ ω ∂P, ω ∈ E → ∀ t ≤ boundedClosedExitTime q T ω, ∀ i,
      lo i ω t = (w.lower i).elim outerL (fun k => Y t ω k) ∧
        hi i ω t = (w.upper i).elim outerU (fun k => Y t ω k))
    (L K : ℝ≥0) (hb : LipschitzOnWith L b (Icc outerL outerU))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ v ∈ Icc outerL outerU, ∀ s ∈ Icc outerL outerU, v ≠ s →
      (σ v - σ s)^2 ≤ (K : ℝ) * ρ |v-s|) :
    ∀ᵐ ω ∂P, ω ∈ E →
      compactReflectedClock q T l u (fun t v i => (S.equation i).path t v) ω =
        compactReflectedClock q T l u X ω ∧
      ∀ t ≤ compactReflectedClock q T l u X ω, ∀ i,
        (S.equation i).path t ω = X t ω i ∧
        (S.equation i).lowerPush ω t = (U.equation i).lowerPush ω t ∧
        (S.equation i).upperPush ω t = (U.equation i).upperPush ω t := by
  classical
  let Xref (t : ℝ≥0) (ω : Ω) (i : ι) := (S.equation i).path t ω
  let s := fun t ω => min (q t ω) (compactVectorSensor l u (Xref t ω))
  let v := fun t ω => min (q t ω) (compactVectorSensor l u (X t ω))
  let m := fun t ω => E.piecewise (fun ω => min (s t ω) (v t ω)) (fun _ => 0) ω
  let η := boundedClosedExitTime m T
  let τS := compactReflectedClock q T l u Xref
  let τU := compactReflectedClock q T l u X
  let τY := boundedClosedExitTime q T
  have hη (ω : Ω) (h : ω ∈ E) : η ω = min (τS ω) (τU ω) := by
    change boundedClosedExitTime m T ω = _
    have he : boundedClosedExitTime m T ω =
        boundedClosedExitTime (fun t z => min (s t z) (v t z)) T ω := by
      simp only [boundedClosedExitTime,m,piecewise_eq_of_mem _ _ _ h]
    rw [he]
    change _ = min (boundedClosedExitTime s T ω) (boundedClosedExitTime v T ω)
    simpa only [min_self] using boundedClosedExitTime_min_sensor_horizon s v T T ω
  have hη0 (ω : Ω) (h : ω ∉ E) : η ω = 0 := by
    apply le_antisymm _ bot_le
    exact csInf_le ⟨0, fun _ _ => bot_le⟩ (Or.inl ⟨bot_le, by simp [m, h]⟩)
  have hηU (ω : Ω) (h : ω ∈ E) : η ω ≤ τU ω := (hη ω h).le.trans (min_le_right _ _)
  have hηY (ω : Ω) (h : ω ∈ E) : η ω ≤ τY ω :=
    (hηU ω h).trans (compactReflectedClock_le_wall q T l u X ω)
  have hηT (ω : Ω) : η ω ≤ T := boundedClosedExitTime_le m T ω
  have hηr : ∀ᵐ ω ∂P, η ω ≤ r ω := by
    filter_upwards [hCover] with ω hC
    by_cases h : ω ∈ E
    · exact (hηY ω h).trans (hC h)
    · rw [hη0 ω h]
      exact bot_le
  have hsA : StronglyAdapted ℱ s := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((hqA t).prodMk ((compactVectorSensor_continuous l u).comp_stronglyMeasurable (S.adapted t)))
  have hvA : StronglyAdapted ℱ v := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((hqA t).prodMk ((compactVectorSensor_continuous l u).comp_stronglyMeasurable (hXA t)))
  have hmA : StronglyAdapted ℱ m := by
    intro t
    exact ((continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((hsA t).prodMk (hvA t))).piecewise (ℱ.mono bot_le _ hE) stronglyMeasurable_const
  have hmC : ∀ᵐ ω ∂P, Continuous (fun t => m t ω) := by
    filter_upwards [hqC,hXC] with ω hq hX
    by_cases h : ω ∈ E
    · simpa only [m,s,v,piecewise_eq_of_mem _ _ _ h,Function.comp_apply] using
        (hq.min ((compactVectorSensor_continuous l u).comp (S.continuous ω))).min
          (hq.min ((compactVectorSensor_continuous l u).comp hX))
    · simpa only [m,piecewise_eq_of_notMem _ _ _ h] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  have hStartS (ω : Ω) (i : ι) : Xref 0 ω i ∈ Icc l u := by
    simpa only [Xref,S.initial] using hxI i
  have hStartU : ∀ᵐ ω ∂P, ∀ i, X 0 ω i ∈ Icc l u := by
    filter_upwards [hx] with ω h i
    simpa only [h i] using hxI i
  have hWithin : ∀ᵐ ω ∂P, ω ∈ E → ∀ t ≤ τU ω, ∀ i, X t ω i ∈ Icc l u := by
    filter_upwards [hqC,hq0,hXC,hStartU] with ω hq h0 hX hstart h
    exact compactReflectedClock_within hq hX (h0 h) hstart
  have hActual : ∀ᵐ ω ∂P, ∀ t ≤ η ω, ∀ i, (U.equation i).path t ω = X t ω i := by
    filter_upwards [U.path_eq,hηr] with ω hp hr t ht
    exact hp t (ht.trans hr)
  have hInitial : ∀ᵐ ω ∂P, ∀ i, (U.equation i).path 0 ω = Xref 0 ω i := by
    filter_upwards [hx,hActual] with ω hxω ha i
    exact (ha 0 bot_le i).trans ((hxω i).trans (S.initial i ω).symm)
  have hBounds (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ η ω,
      lo i ω t ≤ (U.equation i).path t ω ∧ (U.equation i).path t ω ≤ hi i ω t := by
    filter_upwards [hActual,hInitial,hInc,hWalls,hWithin] with ω ha hinit hIncω hWallsω hWithinω t ht
    by_cases h : ω ∈ E
    · have htY := ht.trans (hηY ω h)
      have hI := hWithinω h t (ht.trans (hηU ω h)) i
      have hl := (hWallsω h t htY i).1
      have hu := (hWallsω h t htY i).2
      rw [ha t ht i,hl,hu]
      constructor
      · cases hk : w.lower i with
        | none => exact hpadL.le.trans hI.1
        | some k => exact (hIncω h t htY).1 i k hk
      · cases hk : w.upper i with
        | none => exact hI.2.trans hpadU.le
        | some k => exact (hIncω h t htY).2 i k hk
    · have ht0 : t = 0 := le_antisymm (ht.trans_eq (hη0 ω h)) bot_le
      simpa only [ht0,hinit i,Xref,min_eq_left (by exact bot_le : (0 : ℝ≥0) ≤ T)] using S.bounds i ω 0
  have hDomain (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ η ω, (U.equation i).path t ω ∈ Icc outerL outerU := by
    filter_upwards [hActual,hInitial,hWithin] with ω ha hinit hw t ht
    by_cases h : ω ∈ E
    · rw [ha t ht i]
      have hI := hw h t (ht.trans (hηU ω h)) i
      exact ⟨hpadL.le.trans hI.1,hI.2.trans hpadU.le⟩
    · have ht0 : t = 0 := le_antisymm (ht.trans_eq (hη0 ω h)) bot_le
      simpa only [ht0,hinit i,Xref] using S.domain i ω 0
  have hContact (i : ι) (push : Ω → StieltjesFunction ℝ≥0) (wall : Ω → C(ℝ≥0,ℝ))
      (rank : Option κ) (outer : ℝ)
      (hc : ∀ᵐ ω ∂P, Continuous (push ω))
      (hw : ∀ᵐ ω ∂P, ω ∈ E → ∀ t ≤ τY ω, wall ω t = rank.elim outer (fun k => Y t ω k))
      (hr : ∀ᵐ ω ∂P, ∀ᵐ t ∂(push ω).measure.restrict (Iic (r ω)),
        ∃ k, rank = some k ∧ X t ω i = Y t ω k) :
      ∀ᵐ ω ∂P, ∀ᵐ t ∂(push ω).measure.restrict (Iic (η ω)), (U.equation i).path t ω = wall ω t := by
    filter_upwards [hc,hw,hr,hηr,hActual] with ω hcω hwω hrω hηrω ha
    by_cases h : ω ∈ E
    · have he := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr hηrω) hrω
      filter_upwards [he,ae_restrict_mem measurableSet_Iic] with t ht htη
      obtain ⟨k,hk,hX⟩ := ht
      simpa only [ha t htη i,hwω h t (htη.trans (hηY ω h)),hk,Option.elim_some] using hX
    · rw [hη0 ω h,stieltjes_restrict_Iic_zero _ hcω]
      simp only [ae_zero,eventually_bot]
  have hEq (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ η ω,
      Xref t ω i = (U.equation i).path t ω ∧
        (S.equation i).lowerPush ω t = (U.equation i).lowerPush ω t ∧
        (S.equation i).upperPush ω t = (U.equation i).upperPush ω t := by
    let CS := (S.equation i).restrictPrefix η (Eventually.of_forall hηT) (lo i) (hi i)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    let CU := (U.equation i).restrictPrefixWithSupport η hηr (lo i) (hi i)
      ((hBounds i).mono fun _ h t ht => (h t ht).1)
      ((hBounds i).mono fun _ h t ht => (h t ht).2)
      (hContact i (U.equation i).lowerPush (lo i) (w.lower i) outerL (U.equation i).continuous_lower
        (hWalls.mono fun _ h hEω t ht => (h hEω t ht i).1) (U.lower_rank i))
      (hContact i (U.equation i).upperPush (hi i) (w.upper i) outerU (U.equation i).continuous_upper
        (hWalls.mono fun _ h hEω t ht => (h hEω t ht i).2) (U.upper_rank i))
    exact CS.path_push_unique_of_contact CU hmA hmC hρ K hnoise
      (Eventually.of_forall fun ω t _ => S.domain i ω t) (hDomain i) L hb
      (hInitial.mono fun _ h => (h i).symm)
      (Eventually.of_forall fun ω t ht => hsep i ω t (ht.trans (hηT ω)))
  filter_upwards [ae_all_iff.mpr hEq,hActual,hqC,hXC,hStartU] with ω hEqω ha hq hX hStart h
  have he : ∀ t ≤ min (τS ω) (τU ω), Xref t ω = X t ω := fun t ht => by
    have htη := ht.trans_eq (hη ω h).symm
    exact funext fun i => (hEqω i t htη).1.trans (ha t htη i)
  have hClock : τS ω = τU ω := le_antisymm
    (compactReflectedClock_mono_of_prefix_agreement hq hX hStart le_rfl le_rfl le_rfl he)
    (compactReflectedClock_mono_of_prefix_agreement hq (S.continuous ω) (hStartS ω)
      le_rfl le_rfl le_rfl (fun t ht => (he t (ht.trans_eq (min_comm _ _))).symm))
  refine ⟨hClock,fun t ht i => ?_⟩
  have htη : t ≤ η ω := by simpa only [hη ω h,hClock,min_self] using ht
  have hAll := hEqω i t htη
  exact ⟨hAll.1.trans (ha t htη i),hAll.2⟩

namespace SuppliedLiveLowerCharts.Charts

/-- Compare the upper chart built from a live lower row with the supplied
upper SDER on every initial fibre where the chart uses that lower row. -/
theorem supplied_live_upper_agreement {n : ℕ} {I : Set ℝ} {c : ℝ}
    {w : InterlacingWallIndices ι (Fin (n+1))}
    (D : Charts (I := I) (c := c) w x)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (hYA : StronglyAdapted ℱ Y)
    (hYC : ∀ ω, Continuous (fun t => Y t ω)) (j : ℕ)
    (S : CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b
      (D.outer.lower j) (D.outer.upper j) (scalarInteriorHorizon j)
      (D.lower Y j hYC) (D.upper Y j hYC) (fun i _ => x i))
    (U : SuppliedRankedReflectedPrefix P B hB ℱ hBa hind σ b w X Y r)
    (hXA : StronglyAdapted ℱ X) (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hx : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i)
    (hCover : ∀ᵐ ω ∂P, Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω) → D.clock Y j ω ≤ r ω)
    (hInc : ∀ᵐ ω ∂P, Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω) →
      ∀ t ≤ D.clock Y j ω,
        (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
        (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ v ∈ I, ∀ s ∈ I, v ≠ s → (σ v - σ s)^2 ≤ (K : ℝ) * ρ |v-s|) :
    ∀ᵐ ω ∂P, Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω) →
      D.jointClock Y (fun t v i => (S.equation i).path t v) j ω = D.jointClock Y X j ω ∧
      ∀ t ≤ D.jointClock Y X j ω, ∀ i,
        (S.equation i).path t ω = X t ω i ∧
        (S.equation i).lowerPush ω t = (U.equation i).lowerPush ω t ∧
        (S.equation i).upperPush ω t = (U.equation i).upperPush ω t := by
  let E : Set Ω := {ω | Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω)}
  have hE : MeasurableSet[ℱ 0] E :=
    (measurableSet_fits w x _ _).preimage (hYA 0).measurable
  refine SuppliedRankedReflectedPrefix.compact_live_upper_agreement (q := D.sensor Y j) S U
    hE (D.sensor_adapted Y ℱ hYA j) (Eventually.of_forall fun ω => D.sensor_continuous Y j ω (hYC ω))
    (Eventually.of_forall fun ω _ => (D.sensor_initial_pos Y j ω).le) hXA hXC hx
    (fun i => Ioo_subset_Icc_self (D.x_inside j i)) (D.outer_padding j).1 (D.outer_padding j).2
    (fun i ω t _ => D.lower_lt_upper Y j hYC i ω t) hCover hInc ?_
    L K (hb.mono (D.outer.inside j)) hρ
    (fun v hv s hs => hnoise v (D.outer.inside j hv) s (D.outer.inside j hs))
  refine Eventually.of_forall fun ω h t ht i => ⟨?_,?_⟩
  · cases hk : w.lower i with
    | none => simp only [lower,InterlacingWallIndices.wall,hk,ContinuousMap.const_apply,Option.elim_none]
    | some k => simpa only [hk,Option.elim_some] using D.lower_eq_actual Y j hYC ω ht h hk
  · cases hk : w.upper i with
    | none => simp only [upper,InterlacingWallIndices.wall,hk,ContinuousMap.const_apply,Option.elim_none]
    | some k => simpa only [hk,Option.elim_some] using D.upper_eq_actual Y j hYC ω ht h hk

end SuppliedLiveLowerCharts.Charts

end InterlacingDiffusions.Stochastic
