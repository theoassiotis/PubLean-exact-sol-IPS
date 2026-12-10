module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedLowerChartLaw

/-! Transport the actual upper and lower compact-stage observations
together. The lower wall clock and upper spatial exit are read separately;
their minimum is the literal joint compact exit. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem cappedVectorSpatialExit_readout {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ℝ≥0 → Ω → ι → ℝ) (a c : ℝ) (T : ℝ≥0) (ω : Ω)
    (hX : Continuous (fun t => X t ω)) :
    closedExitFromSensorHistory T (fun t => compactVectorSensor a c (X (min t T) ω)) =
      boundedClosedExitTime (fun t v => compactVectorSensor a c (X t v)) T ω := by
  let sensor : ℝ≥0 → Ω → ℝ := fun t v => compactVectorSensor a c (X t v)
  have hq : Continuous (fun t => sensor t ω) := (compactVectorSensor_continuous a c).comp hX
  have hc : Continuous (fun t => sensor (min t T) ω) :=
    hq.comp (continuous_id.min continuous_const)
  change closedExitFromSensorHistory T (fun t => sensor (min t T) ω) =
    boundedClosedExitTime sensor T ω
  rw [closedExitFromSensorHistory_eq T _ hc]
  unfold boundedClosedExitTime
  congr 1
  ext t
  constructor <;> rintro (ht | ht)
  · exact Or.inl ⟨ht.1,by simpa only [min_eq_left ht.1] using ht.2⟩
  · exact Or.inr ht
  · exact Or.inl ⟨ht.1,by simpa only [min_eq_left ht.1] using ht.2⟩
  · exact Or.inr ht

private def compactKilledPairReadout {H ι κ : Type*} [Fintype ι] [Nonempty ι]
    (T : ℝ≥0) (a c : ℝ) (z : H × ℝ≥0 × (ℝ≥0 → κ → ℝ) × (ℝ≥0 → ι → ℝ)) :
    H × (ℝ≥0 → Unit ⊕ ((ι → ℝ) × (κ → ℝ))) :=
  let e := closedExitFromSensorHistory T (fun t => compactVectorSensor a c (z.2.2.2 t))
  (z.1,fun t => if t < min z.2.1 e then Sum.inr (z.2.2.2 t,z.2.2.1 t) else Sum.inl ())

private theorem compactKilledPairReadout_eq
    {U H ι κ : Type*} [Fintype ι] [Nonempty ι]
    (T : ℝ≥0) (a c : ℝ)
    (W : U → H) (q : ℝ≥0 → U → ℝ)
    (X : ℝ≥0 → U → ι → ℝ) (Y : ℝ≥0 → U → κ → ℝ) (ω : U)
    (hX : Continuous (fun t => X t ω)) :
    compactKilledPairReadout T a c
      (W ω,boundedClosedExitTime q T ω,(fun t => Y t ω),fun t => X (min t T) ω) =
      (W ω,fun t => if t < compactReflectedClock q T a c X ω
        then Sum.inr (X t ω,Y t ω) else Sum.inl ()) := by
  have he : min (boundedClosedExitTime q T ω)
      (closedExitFromSensorHistory T (fun t => compactVectorSensor a c (X (min t T) ω))) =
      compactReflectedClock q T a c X ω := by
    rw [cappedVectorSpatialExit_readout X a c T ω hX]
    symm
    change boundedClosedExitTime (fun t v => min (q t v) (compactVectorSensor a c (X t v)))
      T ω = _
    simpa only [min_self] using boundedClosedExitTime_min_sensor_horizon q
      (fun t v => compactVectorSensor a c (X t v)) T T ω
  refine Prod.ext rfl (funext fun t => ?_)
  change (if t < min (boundedClosedExitTime q T ω)
      (closedExitFromSensorHistory T (fun t => compactVectorSensor a c (X (min t T) ω)))
      then Sum.inr (X (min t T) ω,Y t ω) else Sum.inl ()) =
    if t < compactReflectedClock q T a c X ω then Sum.inr (X t ω,Y t ω) else Sum.inl ()
  rw [he]
  by_cases ht : t < compactReflectedClock q T a c X ω
  · have htT : t ≤ T := ht.le.trans ((compactReflectedClock_le_wall q T a c X ω).trans
      (boundedClosedExitTime_le q T ω))
    simp only [ite_eq_left ht,min_eq_left htT]
  · simp only [ite_eq_right ht]

/-- A common joint law of the lower wall history, its clock, and the
capped upper row determines the law killed at the actual joint compact
clock. Any extra input history is kept. -/
theorem compactKilledPair_joint_identDistrib_of_cappedLaw
    {Ω Ω' H ι κ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace H]
    {P : Measure Ω} {Q : Measure Ω'}
    (W : Ω → H) (W' : Ω' → H)
    (q : ℝ≥0 → Ω → ℝ) (q' : ℝ≥0 → Ω' → ℝ) (T : ℝ≥0) (a c : ℝ)
    (X : ℝ≥0 → Ω → ι → ℝ) (X' : ℝ≥0 → Ω' → ι → ℝ)
    (Y : ℝ≥0 → Ω → κ → ℝ) (Y' : ℝ≥0 → Ω' → κ → ℝ)
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX' : ∀ᵐ ω ∂Q, Continuous (fun t => X' t ω))
    (h : IdentDistrib
      (fun ω => (W ω,boundedClosedExitTime q T ω,(fun t => Y t ω),fun t => X (min t T) ω))
      (fun ω => (W' ω,boundedClosedExitTime q' T ω,(fun t => Y' t ω),fun t => X' (min t T) ω)) P Q) :
    IdentDistrib
      (fun ω => (W ω,fun t => if t < compactReflectedClock q T a c X ω
        then Sum.inr (X t ω,Y t ω) else (Sum.inl () : Unit ⊕ ((ι → ℝ) × (κ → ℝ)))))
      (fun ω => (W' ω,fun t => if t < compactReflectedClock q' T a c X' ω
        then Sum.inr (X' t ω,Y' t ω) else Sum.inl ())) P Q := by
  let S := H × ℝ≥0 × (ℝ≥0 → κ → ℝ) × (ℝ≥0 → ι → ℝ)
  let sensor := fun z : S => fun t => compactVectorSensor a c (z.2.2.2 t)
  have hs : Measurable sensor := Measurable.of_eval fun t =>
    (compactVectorSensor_continuous a c).measurable.comp
      ((measurable_pi_apply t).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  let clock := fun z : S => min z.2.1 (closedExitFromSensorHistory T (sensor z))
  have hc : Measurable clock :=
    (measurable_fst.comp measurable_snd).min ((closedExitFromSensorHistory_measurable T).comp hs)
  let read : S → H × (ℝ≥0 → Unit ⊕ ((ι → ℝ) × (κ → ℝ))) :=
    compactKilledPairReadout T a c
  have hm : Measurable read := measurable_fst.prodMk (Measurable.of_eval fun t =>
    Measurable.ite (measurableSet_lt measurable_const hc)
      (measurable_inr.comp
        (((measurable_pi_apply t).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
          ((measurable_pi_apply t).comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd))))) measurable_const)
  have hp : (read ∘ fun ω => (W ω,boundedClosedExitTime q T ω,(fun t => Y t ω),
      fun t => X (min t T) ω)) =ᵐ[P] (fun ω => (W ω,fun t =>
        if t < compactReflectedClock q T a c X ω then Sum.inr (X t ω,Y t ω) else Sum.inl ())) :=
    hX.mono fun ω hc => compactKilledPairReadout_eq T a c W q X Y ω hc
  have hq : (read ∘ fun ω => (W' ω,boundedClosedExitTime q' T ω,(fun t => Y' t ω),
      fun t => X' (min t T) ω)) =ᵐ[Q] (fun ω => (W' ω,fun t =>
        if t < compactReflectedClock q' T a c X' ω then Sum.inr (X' t ω,Y' t ω) else Sum.inl ())) :=
    hX'.mono fun ω hc => compactKilledPairReadout_eq T a c W' q' X' Y' ω hc
  have hr := h.comp hm
  exact (IdentDistrib.of_ae_eq hr.aemeasurable_fst hp).symm.trans
    (hr.trans (IdentDistrib.of_ae_eq hr.aemeasurable_snd hq))


private abbrev LowerChartHistory (δ : Type*) (n : ℕ) :=
  (δ → ℝ) × ℝ≥0 × (ℝ≥0 → Fin (n+1) → ℝ)

private abbrev LowerChartCoordinate (δ : Type*) (n : ℕ) :=
  δ ⊕ (Unit ⊕ (ℝ≥0 × Fin (n+1)))

private def encodeLowerChart {δ : Type*} {n : ℕ} (p : LowerChartHistory δ n) :
    LowerChartCoordinate δ n → ℝ :=
  Sum.elim p.1 (Sum.elim (fun _ => p.2.1) (fun v => p.2.2 v.1 v.2))

private theorem encodeLowerChart_measurable {δ : Type*} {n : ℕ} :
    Measurable (encodeLowerChart (δ := δ) (n := n)) := by
  apply Measurable.of_eval
  rintro (k | e | ⟨t,i⟩)
  · exact (measurable_pi_apply k).comp measurable_fst
  · exact continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_snd)
  · exact (measurable_pi_apply i).comp ((measurable_pi_apply t).comp
      (measurable_snd.comp measurable_snd))

private def decodedLowerRows {δ : Type*} {n : ℕ} (f : LowerChartCoordinate δ n → ℝ) :
    ℝ≥0 → Fin (n+1) → ℝ := fun t k => f (.inr (.inr (t,k)))

private theorem decodedLowerRows_measurable {δ : Type*} {n : ℕ} :
    Measurable (decodedLowerRows (δ := δ) (n := n)) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

/-- Transport the upper deterministic cap across two bases once the
actual lower chart clock, frozen row and remaining drivers have a common
joint law. The common rank map selects precisely the physical and padded
walls used by the two equations. -/
theorem rankedCappedUpper_joint_identDistrib_on_Icc
    {Ω Ω' ι δ : Type*} {n : ℕ} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [P.IsComplete] [Q.IsComplete]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒢 : Filtration ℝ≥0 mΩ'}
    {B : ι → ℝ≥0 → Ω → ℝ} {B' : ι → ℝ≥0 → Ω' → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hB' : ∀ i, IsBrownianReal (B' i) Q) (hB'a : ∀ i, StronglyAdapted 𝒢 (B' i))
    (hind' : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B' i t ω-B' i s ω) inferInstance) (𝒢 s) Q)
    (driver : ι → ℝ≥0 → δ)
    (W : Ω → δ → ℝ) (W' : Ω' → δ → ℝ)
    (hW : ∀ i ω t, W ω (driver i t) = B i t ω)
    (hW' : ∀ i ω t, W' ω (driver i t) = B' i t ω)
    (τ : Ω → ℝ≥0) (τ' : Ω' → ℝ≥0)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (Y' : ℝ≥0 → Ω' → Fin (n+1) → ℝ)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hnull' : ∀ N : Set Ω', MeasurableSet N → Q N = 0 → MeasurableSet[𝒢 0] N)
    {σ b : ℝ → ℝ} {T : ℝ≥0} {a c : ℝ} {x : ι → ℝ}
    (hac : a ≤ c) (L : ℝ≥0) (hb : LipschitzOnWith L b (Icc a c))
    (hσ : ContinuousOn σ (Icc a c))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ z ∈ Icc a c, ∀ z' ∈ Icc a c, z ≠ z' →
      (σ z - σ z')^2 ≤ (K : ℝ) * ρ |z-z'|)
    (rank : InterlacingWallIndices ι (Fin (n+1)))
    {lo hi : ι → Ω → C(ℝ≥0,ℝ)} {lo' hi' : ι → Ω' → C(ℝ≥0,ℝ)}
    (S : CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b a c T lo hi (fun i _ => x i))
    (S' : CompactCoordinatePrefixFamily Q B' hB' 𝒢 hB'a hind' σ b a c T lo' hi' (fun i _ => x i))
    (hl : ∀ i, Adapted ℱ (fun t ω => lo i ω t)) (hu : ∀ i, Adapted ℱ (fun t ω => hi i ω t))
    (hl' : ∀ i, Adapted 𝒢 (fun t ω => lo' i ω t)) (hu' : ∀ i, Adapted 𝒢 (fun t ω => hi' i ω t))
    (hsep : ∀ i ω t, t ≤ T → lo i ω t < hi i ω t)
    (hsep' : ∀ i ω t, t ≤ T → lo' i ω t < hi' i ω t)
    (hwall : ∀ i ω t, t ≤ T → a ≤ lo i ω t ∧ hi i ω t ≤ c)
    (hwall' : ∀ i ω t, t ≤ T → a ≤ lo' i ω t ∧ hi' i ω t ≤ c)
    (hRead : ∀ i, ∀ᵐ ω ∂P, rankedStageInputFromLower rank a c (x i) T i (fun t => Y t ω) =
      ((fun t => lo i ω (min t T)),(fun t => hi i ω (min t T)),x i))
    (hRead' : ∀ i, ∀ᵐ ω ∂Q, rankedStageInputFromLower rank a c (x i) T i (fun t => Y' t ω) =
      ((fun t => lo' i ω (min t T)),(fun t => hi' i ω (min t T)),x i))
    (hLaw : IdentDistrib (fun ω => (W ω,τ ω,fun t => Y t ω))
       (fun ω => (W' ω,τ' ω,fun t => Y' t ω)) P Q) :
    IdentDistrib
      (fun ω => (W ω,τ ω,(fun t => Y t ω),fun t i => (S.equation i).path (min t T) ω))
      (fun ω => (W' ω,τ' ω,(fun t => Y' t ω),fun t i => (S'.equation i).path (min t T) ω)) P Q := by
  let J := LowerChartCoordinate δ n
  let A (ω : Ω) : J → ℝ := encodeLowerChart (W ω,τ ω,fun t => Y t ω)
  let A' (ω : Ω') : J → ℝ := encodeLowerChart (W' ω,τ' ω,fun t => Y' t ω)
  have hA : IdentDistrib A A' P Q := hLaw.comp encodeLowerChart_measurable
  let input (i : ι) (f : J → ℝ) := rankedStageInputFromLower rank a c (x i) T i (decodedLowerRows f)
  have hin (i : ι) : Measurable (input i) :=
    (rankedStageInputFromLower_measurable rank a c (x i) T i).comp decodedLowerRows_measurable
  have hL (i : ι) (ω : Ω) : lo i ω 0 ≤ x i := by
    have h := (S.bounds i ω 0).1
    rwa [S.initial, min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le)] at h
  have hU (i : ι) (ω : Ω) : x i ≤ hi i ω 0 := by
    have h := (S.bounds i ω 0).2
    rwa [S.initial, min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le)] at h
  have hL' (i : ι) (ω : Ω') : lo' i ω 0 ≤ x i := by
    have h := (S'.bounds i ω 0).1
    rwa [S'.initial, min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le)] at h
  have hU' (i : ι) (ω : Ω') : x i ≤ hi' i ω 0 := by
    have h := (S'.bounds i ω 0).2
    rwa [S'.initial, min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le)] at h
  have hh := movingWallCappedVector_joint_identDistrib_on_Icc hB hBa hind hB' hB'a hind'
    (fun i t => (Sum.inl (driver i t) : J)) A A' hW hW' hnull hnull'
    a c hac L hb hσ hρ K hnoise lo hi lo' hi' (fun i _ => x i) (fun i _ => x i)
    hl hu hl' hu' hsep hsep' hwall hwall' (fun _ => stronglyMeasurable_const)
    (fun _ => stronglyMeasurable_const) hL hU hL' hU' S.equation S'.equation
    (fun i => Eventually.of_forall (S.initial i)) (fun i => Eventually.of_forall (S'.initial i))
    input hin hRead hRead' hA
  let decode := fun z : (J → ℝ) × (ι → ℝ≥0 → ℝ) =>
    ((fun k => z.1 (.inl k)),(z.1 (.inr (.inl ()))).toNNReal,
      decodedLowerRows z.1,fun t i => z.2 i t)
  have hm : Measurable decode := (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
    ((measurable_real_toNNReal.comp ((measurable_pi_apply _).comp measurable_fst)).prodMk
      ((decodedLowerRows_measurable.comp measurable_fst).prodMk
        (Measurable.of_eval fun t => Measurable.of_eval fun i =>
          (measurable_pi_apply t).comp ((measurable_pi_apply i).comp measurable_snd))))
  have hDecodeP : (decode ∘ fun ω => (A ω,fun i t => (S.equation i).path (min t T) ω)) =
      fun ω => (W ω,τ ω,(fun t => Y t ω),fun t i => (S.equation i).path (min t T) ω) := by
    funext ω
    change (W ω,(τ ω : ℝ).toNNReal,(fun t => Y t ω),_) = _
    rw [Real.toNNReal_coe]
  have hDecodeQ : (decode ∘ fun ω => (A' ω,fun i t => (S'.equation i).path (min t T) ω)) =
      fun ω => (W' ω,τ' ω,(fun t => Y' t ω),fun t i => (S'.equation i).path (min t T) ω) := by
    funext ω
    change (W' ω,(τ' ω : ℝ).toNNReal,(fun t => Y' t ω),_) = _
    rw [Real.toNNReal_coe]
  have h := hh.comp hm
  rwa [hDecodeP,hDecodeQ] at h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
