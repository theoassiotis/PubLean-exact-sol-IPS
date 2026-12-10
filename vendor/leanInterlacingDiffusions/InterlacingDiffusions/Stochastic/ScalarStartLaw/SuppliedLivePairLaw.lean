module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedLiveUpperComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedKilledLawExhaustion

/-! The fully live pair is determined in law by the lower path and upper
Brownian histories. Compact windows use the actual lower row as ranked
walls, with a measurable default on ineligible initial fibres. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

open ScalarStartLaw

universe uA uE

/-- Include an unchanged retained history in a coordinatewise eventual
law transfer. -/
private theorem identDistrib_prod_pi_of_eventually_coordinate_eq
    {Ω Ω' J : Type*} {A : Type uA} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A]
    {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [P.IsComplete] [Q.IsComplete]
    {E : J → Type uE} [∀ i, MeasurableSpace (E i)]
    (W : Ω → A) (W' : Ω' → A)
    {X : ℕ → Ω → ∀ i, E i} {Y : ℕ → Ω' → ∀ i, E i}
    {F : Ω → ∀ i, E i} {G : Ω' → ∀ i, E i}
    (hW : AEMeasurable W P) (hW' : AEMeasurable W' Q)
    (hF : AEMeasurable F P) (hG : AEMeasurable G Q)
    (hL : ∀ j, IdentDistrib (fun ω => (W ω,X j ω)) (fun ω => (W' ω,Y j ω)) P Q)
    (hXF : ∀ i, ∀ᵐ ω ∂P, ∀ᶠ j in atTop, X j ω i = F ω i)
    (hYG : ∀ i, ∀ᵐ ω ∂Q, ∀ᶠ j in atTop, Y j ω i = G ω i) :
    IdentDistrib (fun ω => (W ω,F ω)) (fun ω => (W' ω,G ω)) P Q := by
  let T : Unit ⊕ J → Type (max uA uE) := fun i => match i with
    | .inl _ => ULift.{uE} A
    | .inr i => ULift.{uA} (E i)
  let : ∀ i, MeasurableSpace (T i) := fun i => match i with
    | .inl _ => inferInstanceAs (MeasurableSpace (ULift.{uE} A))
    | .inr i => inferInstanceAs (MeasurableSpace (ULift.{uA} (E i)))
  let encode (p : A × (∀ i, E i)) (i : Unit ⊕ J) : T i := match i with
    | .inl _ => ⟨p.1⟩
    | .inr i => ⟨p.2 i⟩
  have he : Measurable encode := Measurable.of_eval fun i => by
    cases i with
    | inl _ => exact measurable_up.comp measurable_fst
    | inr i => exact measurable_up.comp ((measurable_pi_apply i).comp measurable_snd)
  let decode (p : ∀ i, T i) : A × (∀ i, E i) := ((p (.inl ())).down,fun i => (p (.inr i)).down)
  have hd : Measurable decode := (measurable_down.comp (measurable_pi_apply (Sum.inl ()))).prodMk
    (Measurable.of_eval fun i => measurable_down.comp (measurable_pi_apply (Sum.inr i)))
  have h := identDistrib_pi_of_eventually_coordinate_eq
    (he.comp_aemeasurable (hW.prodMk hF)) (he.comp_aemeasurable (hW'.prodMk hG))
    (fun j => (hL j).comp he)
    (fun i => by
      cases i with
      | inl _ => exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl
      | inr i => exact (hXF i).mono fun _ h => h.mono fun _ e => congrArg ULift.up e)
    (fun i => by
      cases i with
      | inl _ => exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl
      | inr i => exact (hYG i).mono fun _ h => h.mono fun _ e => congrArg ULift.up e)
  exact h.comp hd

private def suppliedPrefix_congr_lower
    {Ω ι κ : Type*} [LT κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {σ b : ℝ → ℝ} {w : InterlacingWallIndices ι κ}
    {X : ℝ≥0 → Ω → ι → ℝ} {Y Z : ℝ≥0 → Ω → κ → ℝ} {r : Ω → ℝ≥0}
    (U : SuppliedRankedReflectedPrefix P B hB ℱ hBa hind σ b w X Y r)
    (he : ∀ᵐ ω ∂P, ∀ t, Z t ω = Y t ω) :
    SuppliedRankedReflectedPrefix P B hB ℱ hBa hind σ b w X Z r where
  lower := U.lower
  upper := U.upper
  equation := U.equation
  path_eq := U.path_eq
  lower_rank i := by
    filter_upwards [U.lower_rank i,he] with ω hω heω
    exact hω.mono fun t ht => by simpa only [heω t] using ht
  upper_rank i := by
    filter_upwards [U.upper_rank i,he] with ω hω heω
    exact hω.mono fun t ht => by simpa only [heω t] using ht

namespace SuppliedLiveLowerCharts.Charts

private abbrev PairState (ι : Type*) (n : ℕ) := (ι → ℝ) × (Fin (n+1) → ℝ)

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} {I : Set ℝ} {c : ℝ}
  {w : InterlacingWallIndices ι (Fin (n+1))} {x : ι → ℝ}
  (D : Charts (I := I) (c := c) w x)

/-- The physical pair read on a single eligible chart and sent to the
cemetery at the literal cutoff. -/
private def actualStage (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (j : ℕ) (ω : Ω) (t : ℝ≥0) : Unit ⊕ PairState ι n := by
  classical
  exact if Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω) then
    if t < D.jointClock Y X j ω then Sum.inr (X t ω,Y t ω) else Sum.inl ()
    else Sum.inl ()

private def maskStage {A : Type*} (j : ℕ)
    (p : (A × (Fin (n+1) → ℝ)) × (ℝ≥0 → Unit ⊕ PairState ι n)) :
    A × (ℝ≥0 → Unit ⊕ PairState ι n) := by
  classical
  exact (p.1.1, fun t => if Fits w x (D.dual.lower j) (D.dual.upper j) p.1.2
    then p.2 t else Sum.inl ())

omit [Nonempty ι] in
private theorem maskStage_measurable {A : Type*} [MeasurableSpace A] (j : ℕ) :
    Measurable (D.maskStage (A := A) j) := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun t => ?_)
  exact Measurable.ite ((measurableSet_fits w x _ _).preimage
    (measurable_snd.comp measurable_fst))
    ((measurable_pi_apply t).comp measurable_snd) measurable_const

private theorem maskStage_eq_of_jointClock_agreement {A : Type*}
    (W : Ω → A) (X Xref : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (j : ℕ) (ω : Ω)
    (hEq : Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω) →
      D.jointClock Y Xref j ω = D.jointClock Y X j ω ∧
      ∀ t ≤ D.jointClock Y X j ω, Xref t ω = X t ω) :
    D.maskStage j ((W ω,Y 0 ω),fun t => if t < D.jointClock Y Xref j ω then
      Sum.inr (Xref t ω,Y t ω) else Sum.inl ()) = (W ω,D.actualStage X Y j ω) := by
  classical
  refine Prod.ext rfl (funext fun t => ?_)
  by_cases h : Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω)
  · have he := hEq h
    by_cases ht : t < D.jointClock Y X j ω
    · simp only [maskStage,actualStage,ite_eq_left h,he.1,ite_eq_left ht,he.2 t ht.le]
    · simp only [maskStage,actualStage,ite_eq_left h,he.1,ite_eq_right ht]
  · simp only [maskStage,actualStage,ite_eq_right h]

private theorem eventually_actualStage_eq {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (hYC : ∀ ω, Continuous (fun t => Y t ω))
    (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hx : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i)
    (hGeom : ∀ᵐ ω ∂P, ∀ t,
      StrictMono (Y t ω) ∧ (∀ k, Y t ω k ∈ I) ∧ (∀ i, X t ω i ∈ I) ∧
        (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
        (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))
    (t : ℝ≥0) : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, D.actualStage X Y j ω t = Sum.inr (X t ω,Y t ω) := by
  filter_upwards [hXC,hx,hGeom] with ω hX hInit hg
  have he := D.eventually_lt_jointClock Y X ω t (hYC ω) hX
    (fun s _ => (hg s).1) (fun s _ => (hg s).2.1) (fun s _ => (hg s).2.2.1)
    (fun i k hk => by simpa only [hInit i] using (hg 0).2.2.2.1 i k hk)
    (fun i k hk => by simpa only [hInit i] using (hg 0).2.2.2.2 i k hk)
  filter_upwards [he] with j hj
  simp only [actualStage,ite_eq_left hj.1,ite_eq_left hj.2]

/-- Reference-stage coverage forces an eligible chart to be live on the
supplied basis at each integer horizon. A live chart keeps every supplied
upper coordinate in the physical interior on the whole closed horizon. -/
private theorem ae_upper_mem_interior_of_stageLaw
    {Ω' A : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure Q] [Q.IsComplete]
    (W : Ω → A) (W' : Ω' → A)
    (X : ℝ≥0 → Ω → ι → ℝ) (X' : ℝ≥0 → Ω' → ι → ℝ)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (Y' : ℝ≥0 → Ω' → Fin (n+1) → ℝ)
    (hYC : ∀ ω, Continuous (fun t => Y t ω))
    (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hx : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i)
    (hStage : ∀ j, IdentDistrib (fun ω => (W ω,D.actualStage X Y j ω))
      (fun ω => (W' ω,D.actualStage X' Y' j ω)) P Q)
    (hRef : ∀ t, ∀ᵐ ω ∂Q, ∀ᶠ j in atTop,
      D.actualStage X' Y' j ω t = Sum.inr (X' t ω,Y' t ω)) :
    ∀ᵐ ω ∂P, ∀ t i, X t ω i ∈ I := by
  classical
  have hHorizon (T : ℕ) : ∀ᵐ ω ∂P, ∃ j, D.actualStage X Y j ω T ≠ Sum.inl () := by
    let C : Set (Unit ⊕ PairState ι n) := {Sum.inl ()}
    let bad (j : ℕ) : Set Ω := (fun ω => D.actualStage X Y j ω T) ⁻¹' C
    let bad' (j : ℕ) : Set Ω' := (fun ω => D.actualStage X' Y' j ω T) ⁻¹' C
    have hC : MeasurableSet C := by
      simpa only [C,image_singleton] using
        (measurableSet_singleton ()).inl_image (β := PairState ι n)
    have hEval (j : ℕ) : IdentDistrib (fun ω => D.actualStage X Y j ω T)
        (fun ω => D.actualStage X' Y' j ω T) P Q :=
      (hStage j).comp ((measurable_pi_apply (T : ℝ≥0)).comp measurable_snd)
    have hm (j : ℕ) : MeasurableSet (bad' j) :=
      (hEval j).aemeasurable_snd.nullMeasurable.measurable_of_complete hC
    have he (j : ℕ) : P (bad j) = Q (bad' j) := (hEval j).measure_preimage_eq hC
    have hLim : Tendsto (fun j => Q (bad' j)) atTop (𝓝 0) := by
      simpa only [measure_empty] using
        tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
          (MeasurableSet.empty : MeasurableSet (∅ : Set Ω')) hm
          ((hRef T).mono fun ω hω => hω.mono fun j hj => by simp [bad',C,hj])
    have hZero : P (⋂ j, bad j) = 0 := by
      have hle (j : ℕ) : P (⋂ k, bad k) ≤ Q (bad' j) :=
        (measure_mono (iInter_subset bad j)).trans_eq (he j)
      exact le_antisymm
        (le_of_tendsto_of_tendsto tendsto_const_nhds hLim (Eventually.of_forall hle)) bot_le
    rw [ae_iff]
    have hBad : {ω | ¬ ∃ j, D.actualStage X Y j ω T ≠ Sum.inl ()} = ⋂ j, bad j := by
      ext ω
      simp [bad,C]
    rw [hBad]
    exact hZero
  filter_upwards [hXC,hx,ae_all_iff.mpr hHorizon] with ω hc hInit hω t i
  obtain ⟨T,hT⟩ := exists_nat_ge t
  obtain ⟨j,hj⟩ := hω T
  have hLive : (T : ℝ≥0) < D.jointClock Y X j ω := by
    by_contra! h
    by_cases hFit : Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω)
    · exact hj (by simp [actualStage,hFit,not_lt.mpr h])
    · exact hj (by simp [actualStage,hFit])
  have hStart (k : ι) : X 0 ω k ∈ Icc (D.inner.lower j) (D.inner.upper j) := by
    rw [hInit k]
    exact Ioo_subset_Icc_self (D.x_inside j k)
  exact D.inner.inside j (compactReflectedClock_within
    (D.sensor_continuous Y j ω (hYC ω)) hc (D.sensor_initial_pos Y j ω).le hStart
    t (hT.trans hLive.le) i)

include D in
set_option maxHeartbeats 2200000 in
/-- A reference pair living in the interior at all times determines the
supplied pair's law through the common lower and upper-driver histories.
Reference chart coverage also puts the supplied upper row in the interior.
The lower row enters through its path and strictness, and the original
upper equations are used on deterministic bounded prefixes. -/
theorem supplied_live_pair_joint_identDistrib_continuousNoise
    {Ω' δ : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [P.IsComplete] [Q.IsComplete]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒢 : Filtration ℝ≥0 mΩ'}
    {σ b : ℝ → ℝ} (hσ : ContinuousOn σ I)
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (σ s-σ r)^2 ≤ (K : ℝ)*ρ |s-r|)
    {B : ι → ℝ≥0 → Ω → ℝ} {B' : ι → ℝ≥0 → Ω' → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hB' : ∀ i, IsBrownianReal (B' i) Q) (hB'a : ∀ i, StronglyAdapted 𝒢 (B' i))
    (hind' : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B' i t ω-B' i s ω) inferInstance) (𝒢 s) Q)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hNull' : ∀ N : Set Ω', MeasurableSet N → Q N = 0 → MeasurableSet[𝒢 0] N)
    (driver : ι → ℝ≥0 → δ) (W : Ω → δ → ℝ) (W' : Ω' → δ → ℝ)
    (hW : ∀ i ω t, W ω (driver i t) = B i t ω)
    (hW' : ∀ i ω t, W' ω (driver i t) = B' i t ω)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (Y' : ℝ≥0 → Ω' → Fin (n+1) → ℝ)
    (hYA : StronglyAdapted ℱ Y) (hYA' : StronglyAdapted 𝒢 Y')
    (hYC : ∀ ω, Continuous (fun t => Y t ω)) (hYC' : ∀ ω, Continuous (fun t => Y' t ω))
    (hLaw : IdentDistrib (fun ω => (W ω,fun t => Y t ω)) (fun ω => (W' ω,fun t => Y' t ω)) P Q)
    (X : ℝ≥0 → Ω → ι → ℝ) (X' : ℝ≥0 → Ω' → ι → ℝ)
    (hXA : StronglyAdapted ℱ X) (hXA' : StronglyAdapted 𝒢 X')
    (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hXC' : ∀ᵐ ω ∂Q, Continuous (fun t => X' t ω))
    (hx : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i) (hx' : ∀ᵐ ω ∂Q, ∀ i, X' 0 ω i = x i)
    (hGeom : ∀ᵐ ω ∂P, ∀ t,
      StrictMono (Y t ω) ∧ (∀ k, Y t ω k ∈ I) ∧
        (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
        (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))
    (hGeom' : ∀ᵐ ω ∂Q, ∀ t,
      StrictMono (Y' t ω) ∧ (∀ k, Y' t ω k ∈ I) ∧ (∀ i, X' t ω i ∈ I) ∧
        (∀ i k, w.lower i = some k → Y' t ω k ≤ X' t ω i) ∧
        (∀ i k, w.upper i = some k → X' t ω i ≤ Y' t ω k))
    (hUpper : ∀ T : ℝ≥0, Nonempty (SuppliedRankedReflectedPrefix P B hB ℱ hBa hind
      σ b w X Y (fun _ => T)))
    (hUpper' : ∀ T : ℝ≥0, Nonempty (SuppliedRankedReflectedPrefix Q B' hB' 𝒢 hB'a hind'
      σ b w X' Y' (fun _ => T))) :
    IdentDistrib (fun ω => (W ω,fun t => (X t ω,Y t ω)))
      (fun ω => (W' ω,fun t => (X' t ω,Y' t ω))) P Q := by
  classical
  obtain ⟨S⟩ := D.exists_prefixes_of_continuousNoise Y ℱ hYA hYC hσ L K hb hρ hnoise B hB hBa hind hNull
  obtain ⟨S'⟩ := D.exists_prefixes_of_continuousNoise Y' 𝒢 hYA' hYC' hσ L K hb hρ hnoise B' hB' hB'a hind' hNull'
  have hStage (j : ℕ) : IdentDistrib (fun ω => (W ω,D.actualStage X Y j ω))
      (fun ω => (W' ω,D.actualStage X' Y' j ω)) P Q := by
    let T := scalarInteriorHorizon j
    let U := Classical.choice (hUpper T)
    let U' := Classical.choice (hUpper' T)
    let Xref : ℝ≥0 → Ω → ι → ℝ := fun t ω i => ((S j).equation i).path t ω
    let Xref' : ℝ≥0 → Ω' → ι → ℝ := fun t ω i => ((S' j).equation i).path t ω
    have hEq := D.supplied_live_upper_agreement Y hYA hYC j (S j) U hXA hXC hx
      (Eventually.of_forall fun ω _ => D.clock_le_horizon Y j ω)
      (hGeom.mono fun _ h _ t _ => (h t).2.2) L K hb hρ hnoise
    have hEq' := D.supplied_live_upper_agreement Y' hYA' hYC' j (S' j) U' hXA' hXC' hx'
      (Eventually.of_forall fun ω _ => D.clock_le_horizon Y' j ω)
      (hGeom'.mono fun _ h _ t _ => (h t).2.2.2) L K hb hρ hnoise
    have hCap := D.cappedUpper_joint_identDistrib_of_history Y hB hBa hind hB' hB'a hind'
      driver W W' hW hW' Y' hYA hYA' hYC hYC' hNull hNull' j L (hb.mono (D.outer.inside j))
      (hσ.mono (D.outer.inside j)) hρ K
      (fun v hv s hs => hnoise v (D.outer.inside j hv) s (D.outer.inside j hs)) (S j) (S' j) hLaw
    let attach (p : (δ → ℝ) × ℝ≥0 × (ℝ≥0 → Fin (n+1) → ℝ) × (ℝ≥0 → ι → ℝ)) :=
      ((p.1,p.2.2.1 0),p.2)
    have ha : Measurable attach :=
      (measurable_fst.prodMk ((measurable_pi_apply 0).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk measurable_snd
    have hKilled := compactKilledPair_joint_identDistrib_of_cappedLaw
      (fun ω => (W ω,Y 0 ω)) (fun ω => (W' ω,Y' 0 ω))
      (D.sensor Y j) (D.sensor Y' j) T (D.inner.lower j) (D.inner.upper j) Xref Xref' Y Y'
      (Eventually.of_forall (S j).continuous) (Eventually.of_forall (S' j).continuous) (hCap.comp ha)
    have hm := hKilled.comp (D.maskStage_measurable (A := δ → ℝ) j)
    have hp : (D.maskStage j ∘ fun ω => ((W ω,Y 0 ω),fun t =>
        if t < D.jointClock Y Xref j ω then Sum.inr (Xref t ω,Y t ω) else Sum.inl ())) =ᵐ[P]
        fun ω => (W ω,D.actualStage X Y j ω) := by
      filter_upwards [hEq] with ω hω
      exact D.maskStage_eq_of_jointClock_agreement W X Xref Y j ω fun h =>
        ⟨(hω h).1,fun t ht => funext fun i => ((hω h).2 t ht i).1⟩
    have hq : (D.maskStage j ∘ fun ω => ((W' ω,Y' 0 ω),fun t =>
        if t < D.jointClock Y' Xref' j ω then Sum.inr (Xref' t ω,Y' t ω) else Sum.inl ())) =ᵐ[Q]
        fun ω => (W' ω,D.actualStage X' Y' j ω) := by
      filter_upwards [hEq'] with ω hω
      exact D.maskStage_eq_of_jointClock_agreement W' X' Xref' Y' j ω fun h =>
        ⟨(hω h).1,fun t ht => funext fun i => ((hω h).2 t ht i).1⟩
    exact (IdentDistrib.of_ae_eq hm.aemeasurable_fst hp).symm.trans
      (hm.trans (IdentDistrib.of_ae_eq hm.aemeasurable_snd hq))
  have hRef := D.eventually_actualStage_eq X' Y' hYC' hXC' hx' hGeom'
  have hXI := D.ae_upper_mem_interior_of_stageLaw W W' X X' Y Y' hYC hXC hx hStage hRef
  have hFull : ∀ᵐ ω ∂P, ∀ t,
      StrictMono (Y t ω) ∧ (∀ k, Y t ω k ∈ I) ∧ (∀ i, X t ω i ∈ I) ∧
        (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
        (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k) := by
    filter_upwards [hGeom,hXI] with ω hg hi t
    exact ⟨(hg t).1,(hg t).2.1,hi t,(hg t).2.2⟩
  have hWlaw := hLaw.comp (measurable_fst : Measurable (fun p : (δ → ℝ) × _ => p.1))
  have hPhys : Measurable (fun ω t => Sum.inr (X t ω,Y t ω) : Ω → ℝ≥0 → Unit ⊕ PairState ι n) :=
    Measurable.of_eval fun t => measurable_inr.comp
      (((hXA t).measurable.mono (ℱ.le t) le_rfl).prodMk ((hYA t).measurable.mono (ℱ.le t) le_rfl))
  have hPhys' : Measurable (fun ω t => Sum.inr (X' t ω,Y' t ω) : Ω' → ℝ≥0 → Unit ⊕ PairState ι n) :=
    Measurable.of_eval fun t => measurable_inr.comp
      (((hXA' t).measurable.mono (𝒢.le t) le_rfl).prodMk ((hYA' t).measurable.mono (𝒢.le t) le_rfl))
  have hLive := identDistrib_prod_pi_of_eventually_coordinate_eq W W'
    hWlaw.aemeasurable_fst hWlaw.aemeasurable_snd hPhys.aemeasurable hPhys'.aemeasurable hStage
    (D.eventually_actualStage_eq X Y hYC hXC hx hFull) hRef
  let unmask (p : (δ → ℝ) × (ℝ≥0 → Unit ⊕ PairState ι n)) :=
    (p.1,fun t => Sum.elim (fun _ => (fun _ : ι => (0 : ℝ),fun _ : Fin (n+1) => (0 : ℝ))) id (p.2 t))
  have hu : Measurable unmask := measurable_fst.prodMk (Measurable.of_eval fun t =>
    (Measurable.sumElim measurable_const measurable_id).comp ((measurable_pi_apply t).comp measurable_snd))
  exact hLive.comp hu

include D in
/-- A simultaneous continuous modification of the lower processes gives the
same joint law conclusion when the supplied lower paths are only almost
surely continuous. The original upper equations and regulators are kept. -/
theorem supplied_live_pair_joint_identDistrib_of_ae_continuousNoise
    {Ω' δ : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [P.IsComplete] [Q.IsComplete]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒢 : Filtration ℝ≥0 mΩ'}
    {σ b : ℝ → ℝ} (hσ : ContinuousOn σ I)
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (σ s-σ r)^2 ≤ (K : ℝ)*ρ |s-r|)
    {B : ι → ℝ≥0 → Ω → ℝ} {B' : ι → ℝ≥0 → Ω' → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hB' : ∀ i, IsBrownianReal (B' i) Q) (hB'a : ∀ i, StronglyAdapted 𝒢 (B' i))
    (hind' : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B' i t ω-B' i s ω) inferInstance) (𝒢 s) Q)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hNull' : ∀ N : Set Ω', MeasurableSet N → Q N = 0 → MeasurableSet[𝒢 0] N)
    (driver : ι → ℝ≥0 → δ) (W : Ω → δ → ℝ) (W' : Ω' → δ → ℝ)
    (hW : ∀ i ω t, W ω (driver i t) = B i t ω)
    (hW' : ∀ i ω t, W' ω (driver i t) = B' i t ω)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (Y' : ℝ≥0 → Ω' → Fin (n+1) → ℝ)
    (hYA : StronglyAdapted ℱ Y) (hYA' : StronglyAdapted 𝒢 Y')
    (hYC : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hYC' : ∀ᵐ ω ∂Q, Continuous (fun t => Y' t ω))
    (hLaw : IdentDistrib (fun ω => (W ω,fun t => Y t ω)) (fun ω => (W' ω,fun t => Y' t ω)) P Q)
    (X : ℝ≥0 → Ω → ι → ℝ) (X' : ℝ≥0 → Ω' → ι → ℝ)
    (hXA : StronglyAdapted ℱ X) (hXA' : StronglyAdapted 𝒢 X')
    (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hXC' : ∀ᵐ ω ∂Q, Continuous (fun t => X' t ω))
    (hx : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i) (hx' : ∀ᵐ ω ∂Q, ∀ i, X' 0 ω i = x i)
    (hGeom : ∀ᵐ ω ∂P, ∀ t,
      StrictMono (Y t ω) ∧ (∀ k, Y t ω k ∈ I) ∧
        (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
        (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))
    (hGeom' : ∀ᵐ ω ∂Q, ∀ t,
      StrictMono (Y' t ω) ∧ (∀ k, Y' t ω k ∈ I) ∧ (∀ i, X' t ω i ∈ I) ∧
        (∀ i k, w.lower i = some k → Y' t ω k ≤ X' t ω i) ∧
        (∀ i k, w.upper i = some k → X' t ω i ≤ Y' t ω k))
    (hUpper : ∀ T : ℝ≥0, Nonempty (SuppliedRankedReflectedPrefix P B hB ℱ hBa hind
      σ b w X Y (fun _ => T)))
    (hUpper' : ∀ T : ℝ≥0, Nonempty (SuppliedRankedReflectedPrefix Q B' hB' 𝒢 hB'a hind'
      σ b w X' Y' (fun _ => T))) :
    IdentDistrib (fun ω => (W ω,fun t => (X t ω,Y t ω)))
      (fun ω => (W' ω,fun t => (X' t ω,Y' t ω))) P Q := by
  obtain ⟨Z,hZA,hZC,hZY⟩ := exists_continuous_adapted_version P ℱ Y hYA hYC hNull D.fallback
  obtain ⟨Z',hZA',hZC',hZY'⟩ := exists_continuous_adapted_version Q 𝒢 Y' hYA' hYC' hNull' D.fallback
  have hLawZ : IdentDistrib (fun ω => (W ω,fun t => Z t ω))
      (fun ω => (W' ω,fun t => Z' t ω)) P Q := by
    have hp := IdentDistrib.of_ae_eq hLaw.aemeasurable_fst
      (hZY.mono fun ω h => show (W ω,fun t => Y t ω) = (W ω,fun t => Z t ω) from
        Prod.ext rfl (funext h).symm)
    have hq := IdentDistrib.of_ae_eq hLaw.aemeasurable_snd
      (hZY'.mono fun ω h => show (W' ω,fun t => Y' t ω) = (W' ω,fun t => Z' t ω) from
        Prod.ext rfl (funext h).symm)
    exact hp.symm.trans (hLaw.trans hq)
  have hLive := D.supplied_live_pair_joint_identDistrib_continuousNoise hσ L K hb hρ hnoise
    hB hBa hind hB' hB'a hind' hNull hNull' driver W W' hW hW' Z Z' hZA hZA' hZC hZC'
    hLawZ X X' hXA hXA' hXC hXC' hx hx'
    (by
      filter_upwards [hGeom,hZY] with ω hg he t
      simpa only [he t] using hg t)
    (by
      filter_upwards [hGeom',hZY'] with ω hg he t
      simpa only [he t] using hg t)
    (fun T => (hUpper T).map fun U => suppliedPrefix_congr_lower U hZY)
    (fun T => (hUpper' T).map fun U => suppliedPrefix_congr_lower U hZY')
  have hp := IdentDistrib.of_ae_eq hLive.aemeasurable_fst
    (hZY.mono fun ω h => show (W ω,fun t => (X t ω,Z t ω)) = (W ω,fun t => (X t ω,Y t ω)) from
      Prod.ext rfl (funext fun t => Prod.ext rfl (h t)))
  have hq := IdentDistrib.of_ae_eq hLive.aemeasurable_snd
    (hZY'.mono fun ω h => show (W' ω,fun t => (X' t ω,Z' t ω)) = (W' ω,fun t => (X' t ω,Y' t ω)) from
      Prod.ext rfl (funext fun t => Prod.ext rfl (h t)))
  exact hp.symm.trans (hLive.trans hq)

include D in
set_option maxHeartbeats 2200000 in
/-- A reference pair living in the interior at all times determines the
supplied pair's law through the common lower and upper-driver histories.
Reference chart coverage also puts the supplied upper row in the interior.
The lower row enters through its path and strictness, and the original
upper equations are used on deterministic bounded prefixes. -/
theorem supplied_live_pair_joint_identDistrib
    {Ω' δ : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [P.IsComplete] [Q.IsComplete]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒢 : Filtration ℝ≥0 mΩ'}
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b I)
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    {B : ι → ℝ≥0 → Ω → ℝ} {B' : ι → ℝ≥0 → Ω' → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hB' : ∀ i, IsBrownianReal (B' i) Q) (hB'a : ∀ i, StronglyAdapted 𝒢 (B' i))
    (hind' : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B' i t ω-B' i s ω) inferInstance) (𝒢 s) Q)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hNull' : ∀ N : Set Ω', MeasurableSet N → Q N = 0 → MeasurableSet[𝒢 0] N)
    (driver : ι → ℝ≥0 → δ) (W : Ω → δ → ℝ) (W' : Ω' → δ → ℝ)
    (hW : ∀ i ω t, W ω (driver i t) = B i t ω)
    (hW' : ∀ i ω t, W' ω (driver i t) = B' i t ω)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (Y' : ℝ≥0 → Ω' → Fin (n+1) → ℝ)
    (hYA : StronglyAdapted ℱ Y) (hYA' : StronglyAdapted 𝒢 Y')
    (hYC : ∀ ω, Continuous (fun t => Y t ω)) (hYC' : ∀ ω, Continuous (fun t => Y' t ω))
    (hLaw : IdentDistrib (fun ω => (W ω,fun t => Y t ω)) (fun ω => (W' ω,fun t => Y' t ω)) P Q)
    (X : ℝ≥0 → Ω → ι → ℝ) (X' : ℝ≥0 → Ω' → ι → ℝ)
    (hXA : StronglyAdapted ℱ X) (hXA' : StronglyAdapted 𝒢 X')
    (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hXC' : ∀ᵐ ω ∂Q, Continuous (fun t => X' t ω))
    (hx : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i) (hx' : ∀ᵐ ω ∂Q, ∀ i, X' 0 ω i = x i)
    (hGeom : ∀ᵐ ω ∂P, ∀ t,
      StrictMono (Y t ω) ∧ (∀ k, Y t ω k ∈ I) ∧
        (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
        (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))
    (hGeom' : ∀ᵐ ω ∂Q, ∀ t,
      StrictMono (Y' t ω) ∧ (∀ k, Y' t ω k ∈ I) ∧ (∀ i, X' t ω i ∈ I) ∧
        (∀ i k, w.lower i = some k → Y' t ω k ≤ X' t ω i) ∧
        (∀ i k, w.upper i = some k → X' t ω i ≤ Y' t ω k))
    (hUpper : ∀ T : ℝ≥0, Nonempty (SuppliedRankedReflectedPrefix P B hB ℱ hBa hind
      (fun v => Real.sqrt (2*a v)) b w X Y (fun _ => T)))
    (hUpper' : ∀ T : ℝ≥0, Nonempty (SuppliedRankedReflectedPrefix Q B' hB' 𝒢 hB'a hind'
      (fun v => Real.sqrt (2*a v)) b w X' Y' (fun _ => T))) :
    IdentDistrib (fun ω => (W ω,fun t => (X t ω,Y t ω)))
      (fun ω => (W' ω,fun t => (X' t ω,Y' t ω))) P Q :=
  D.supplied_live_pair_joint_identDistrib_continuousNoise
    (continuousOn_const.mul R.diffusion.continuousOn).sqrt L K hb hρ hnoise
    hB hBa hind hB' hB'a hind' hNull hNull' driver W W' hW hW' Y Y'
    hYA hYA' hYC hYC' hLaw X X' hXA hXA' hXC hXC' hx hx' hGeom hGeom' hUpper hUpper'

include D in
/-- A simultaneous continuous modification of the lower processes gives the
same joint law conclusion when the supplied lower paths are only almost
surely continuous. The original upper equations and regulators are kept. -/
theorem supplied_live_pair_joint_identDistrib_of_ae_continuous
    {Ω' δ : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [P.IsComplete] [Q.IsComplete]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒢 : Filtration ℝ≥0 mΩ'}
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b I)
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    {B : ι → ℝ≥0 → Ω → ℝ} {B' : ι → ℝ≥0 → Ω' → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hB' : ∀ i, IsBrownianReal (B' i) Q) (hB'a : ∀ i, StronglyAdapted 𝒢 (B' i))
    (hind' : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B' i t ω-B' i s ω) inferInstance) (𝒢 s) Q)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hNull' : ∀ N : Set Ω', MeasurableSet N → Q N = 0 → MeasurableSet[𝒢 0] N)
    (driver : ι → ℝ≥0 → δ) (W : Ω → δ → ℝ) (W' : Ω' → δ → ℝ)
    (hW : ∀ i ω t, W ω (driver i t) = B i t ω)
    (hW' : ∀ i ω t, W' ω (driver i t) = B' i t ω)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (Y' : ℝ≥0 → Ω' → Fin (n+1) → ℝ)
    (hYA : StronglyAdapted ℱ Y) (hYA' : StronglyAdapted 𝒢 Y')
    (hYC : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hYC' : ∀ᵐ ω ∂Q, Continuous (fun t => Y' t ω))
    (hLaw : IdentDistrib (fun ω => (W ω,fun t => Y t ω)) (fun ω => (W' ω,fun t => Y' t ω)) P Q)
    (X : ℝ≥0 → Ω → ι → ℝ) (X' : ℝ≥0 → Ω' → ι → ℝ)
    (hXA : StronglyAdapted ℱ X) (hXA' : StronglyAdapted 𝒢 X')
    (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hXC' : ∀ᵐ ω ∂Q, Continuous (fun t => X' t ω))
    (hx : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i) (hx' : ∀ᵐ ω ∂Q, ∀ i, X' 0 ω i = x i)
    (hGeom : ∀ᵐ ω ∂P, ∀ t,
      StrictMono (Y t ω) ∧ (∀ k, Y t ω k ∈ I) ∧
        (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
        (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))
    (hGeom' : ∀ᵐ ω ∂Q, ∀ t,
      StrictMono (Y' t ω) ∧ (∀ k, Y' t ω k ∈ I) ∧ (∀ i, X' t ω i ∈ I) ∧
        (∀ i k, w.lower i = some k → Y' t ω k ≤ X' t ω i) ∧
        (∀ i k, w.upper i = some k → X' t ω i ≤ Y' t ω k))
    (hUpper : ∀ T : ℝ≥0, Nonempty (SuppliedRankedReflectedPrefix P B hB ℱ hBa hind
      (fun v => Real.sqrt (2*a v)) b w X Y (fun _ => T)))
    (hUpper' : ∀ T : ℝ≥0, Nonempty (SuppliedRankedReflectedPrefix Q B' hB' 𝒢 hB'a hind'
      (fun v => Real.sqrt (2*a v)) b w X' Y' (fun _ => T))) :
    IdentDistrib (fun ω => (W ω,fun t => (X t ω,Y t ω)))
      (fun ω => (W' ω,fun t => (X' t ω,Y' t ω))) P Q :=
  D.supplied_live_pair_joint_identDistrib_of_ae_continuousNoise
    (continuousOn_const.mul R.diffusion.continuousOn).sqrt L K hb hρ hnoise
    hB hBa hind hB' hB'a hind' hNull hNull' driver W W' hW hW' Y Y'
    hYA hYA' hYC hYC' hLaw X X' hXA hXA' hXC hXC' hx hx' hGeom hGeom' hUpper hUpper'

end SuppliedLiveLowerCharts.Charts

end InterlacingDiffusions.Stochastic
