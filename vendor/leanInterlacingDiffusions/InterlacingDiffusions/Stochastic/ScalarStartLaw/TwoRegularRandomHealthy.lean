module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointRandomReadout
public import InterlacingDiffusions.Stochastic.MovingWallContactAtomlessness
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity

/-! Healthy positive-time observations of the genuine random-start
two-wall SDER on its original Brownian basis. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option quotPrecheck false
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u c : ℝ} {y : Ω → Fin (n+1) → ℝ}
  {E : ScalarInteriorExhaustion (Ioo l u) c}
  (G : ∀ i : Fin (n+1), RandomInitialInteriorFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    a (fun r => deriv a r-b r) E (fun ω => y ω i))
  (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → ℝ)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (A : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G w x)
  (Ec : ScalarTwoRegularExtension a b l u) (hlu : l < u)
  (hy : ∀ ω, StrictMono (y ω))

local notation "F" => RandomInitialDualClock.prefixes G
local notation "κ" => RandomInitialDualClock.stageClock F
local notation "τ" => RandomInitialDualClock.lifetime G
local notation "Xraw" => rawX G w x A.prefixes
local notation "Yraw" => RandomInitialDualClock.raw F
local notation "lo" => lower G w
local notation "hi" => upper G w
local notation "Z" => StageConstruction.observation G w x A

include Ec hlu hy in
/-- Neither regular wall carries a positive-time atom on a surviving
random-start upper prefix. -/
theorem StageConstruction.fixedTime_rawX_interior
    (j : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ κ j ω → ∀ i, Xraw j t ω i ∈ Ioo l u := by
  obtain ⟨hb,hσ,hσpos,f,hf,hNorm⟩ := scalarTwoRegularUnitNoise_data Ec
  have hEach (i : ι) : ∀ᵐ ω ∂P, t ≤ κ j ω → Xraw j t ω i ∈ Ioo l u := by
    let X := A.prefixEquation G w x j i
    have hR : ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, X.path s ω ∈ Icc l u :=
      Eventually.of_forall fun ω s _ => (A.prefixes j).domain i ω s
    obtain ⟨hNullL,hNullU⟩ := X.fixedTime_compactEndpoint_null_of_C2 f hf hb hσ hσpos hNorm hR ht
    have hNoL : ∀ᵐ ω ∂P, ¬ (t ≤ κ j ω ∧ lo j i ω t = l ∧ lo j i ω t < hi j i ω t ∧
        X.path t ω = l) := ae_iff.mpr (by simpa only [not_not] using hNullL)
    have hNoU : ∀ᵐ ω ∂P, ¬ (t ≤ κ j ω ∧ hi j i ω t = u ∧ lo j i ω t < hi j i ω t ∧
        X.path t ω = u) := ae_iff.mpr (by simpa only [not_not] using hNullU)
    filter_upwards [hNoL,hNoU,X.lower_bound,X.upper_bound,hR]
      with ω hL hU hLower hUpper hRω hT
    have hSep := lower_lt_upper G w hlu hy j ω t i
    change X.path t ω ∈ Ioo l u
    refine ⟨lt_of_le_of_ne (hRω t hT).1 ?_,lt_of_le_of_ne (hRω t hT).2 ?_⟩
    · intro he
      have hLo : lo j i ω t = l := by
        cases hw : w.lower i with
        | none => simp only [lower,InterlacingWallIndices.wall,hw,ContinuousMap.const_apply]
        | some k =>
            have hLo : l < lo j i ω t := by
              simpa only [lower,InterlacingWallIndices.wall,hw,RandomInitialDualClock.wallPath_apply]
                using (wall_mem_open G hy j ω t k).1
            exact ((hLo.trans_le (hLower t hT)).ne he).elim
      exact hL ⟨hT,hLo,hSep,he.symm⟩
    · intro he
      have hHi : hi j i ω t = u := by
        cases hw : w.upper i with
        | none => simp only [upper,InterlacingWallIndices.wall,hw,ContinuousMap.const_apply]
        | some k =>
            have hHi : hi j i ω t < u := by
              simpa only [upper,InterlacingWallIndices.wall,hw,RandomInitialDualClock.wallPath_apply]
                using (wall_mem_open G hy j ω t k).2
            exact (((hUpper t hT).trans_lt hHi).ne he).elim
      exact hU ⟨hT,hHi,hSep,he⟩
  filter_upwards [ae_all_iff.mpr hEach] with ω h hT i
  exact h i hT

include Ec hlu hy in
/-- An independently driven moving wall is strictly separated from its
adjacent upper coordinate at every positive deterministic surviving time. -/
theorem StageConstruction.fixedTime_raw_strict_movingWalls
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    (j : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ κ j ω →
      (∀ i k, w.lower i = some k → Yraw j t ω k < Xraw j t ω i) ∧
      (∀ i k, w.upper i = some k → Xraw j t ω i < Yraw j t ω k) := by
  let X (i : ι) := A.prefixEquation G w x j i
  let Y₀ := RandomInitialDualClock.equations F j
  have hY₀ (k : Fin (n+1)) (ω : Ω) (s : ℝ≥0) (hs : s ≤ κ j ω) :
      (Y₀ k).path s ω ∈ Ioo l u := by
    have h := wall_mem_open G hy j ω s k
    rw [RandomInitialDualClock.walls_eq_raw F j ω hs] at h
    simpa only [Y₀,RandomInitialDualClock.equations_path] using h
  let Y (k : Fin (n+1)) : UnreflectedPrefixEquation P (YB k) (hYB k) ℱ (hYBa k) (hindY k)
      (fun z => Real.sqrt (2*a z)) Ec.dualDrift (κ j) :=
    { Y₀ k with
      drift_prefix := ((Y₀ k).drift_prefix).mono fun ω h s hs =>
        (h s hs).trans (Ec.dual_drift_eq (hY₀ k ω s hs)).symm }
  have hY (k : Fin (n+1)) (s : ℝ≥0) (ω : Ω) :
      (Y k).path s ω = Yraw j s ω k :=
    congrFun (congrFun (RandomInitialDualClock.equations_path F j k) s) ω
  have hRange (i : ι) : ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, (X i).path s ω ∈ Icc l u :=
    Eventually.of_forall fun ω s _ => (A.prefixes j).domain i ω s
  have hYR (k : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, (Y k).path s ω ∈ Icc l u :=
    Eventually.of_forall fun ω s hs => Ioo_subset_Icc_self (hY₀ k ω s hs)
  obtain ⟨hb,hσ,hσpos,f,hf,hNorm⟩ := scalarTwoRegularUnitNoise_data Ec
  have hAtom (i : ι) (k : Fin (n+1)) :=
    (X i).fixedTime_unreflectedWallContact_null_of_C2 (Y k) (hInd i k) hlu f hf hb
      (Ec.regular.dual.drift.mono (subset_univ _)) hσ hσpos hNorm (hRange i) (hYR k) ht
  have hSep (ω : Ω) (i : ι) : lo j i ω t < hi j i ω t :=
    lower_lt_upper G w hlu hy j ω t i
  have hLeft (i : ι) (k : Fin (n+1)) : ∀ᵐ ω ∂P, t ≤ κ j ω →
      w.lower i = some k → Yraw j t ω k < Xraw j t ω i := by
    by_cases hiₗ : w.lower i = some k
    · have hWall : ∀ᵐ ω ∂P, ∀ s, s ≤ κ j ω → s ≤ κ j ω → lo j i ω s = (Y k).path s ω := by
        apply Eventually.of_forall
        intro ω s hs _
        simp only [lower,InterlacingWallIndices.wall,hiₗ,RandomInitialDualClock.wallPath_apply,hY]
        exact congrFun (RandomInitialDualClock.walls_eq_raw F j ω hs) k
      have hNo : ∀ᵐ ω ∂P, ¬ (t ≤ κ j ω ∧ t ≤ κ j ω ∧ lo j i ω t < hi j i ω t ∧
          (X i).path t ω = (Y k).path t ω) :=
        ae_iff.mpr (by simpa only [not_not] using (hAtom i k).1 hWall)
      filter_upwards [hNo,hWall,(X i).lower_bound] with ω hN hW hB hT _
      have hle := hB t hT
      rw [hW t hT hT,hY] at hle
      change Yraw j t ω k < (X i).path t ω
      exact lt_of_le_of_ne hle (fun h => hN ⟨hT,hT,hSep ω i,((hY k t ω).trans h).symm⟩)
    · exact Eventually.of_forall fun _ _ h => (hiₗ h).elim
  have hRight (i : ι) (k : Fin (n+1)) : ∀ᵐ ω ∂P, t ≤ κ j ω →
      w.upper i = some k → Xraw j t ω i < Yraw j t ω k := by
    by_cases hiᵤ : w.upper i = some k
    · have hWall : ∀ᵐ ω ∂P, ∀ s, s ≤ κ j ω → s ≤ κ j ω → hi j i ω s = (Y k).path s ω := by
        apply Eventually.of_forall
        intro ω s hs _
        simp only [upper,InterlacingWallIndices.wall,hiᵤ,RandomInitialDualClock.wallPath_apply,hY]
        exact congrFun (RandomInitialDualClock.walls_eq_raw F j ω hs) k
      have hNo : ∀ᵐ ω ∂P, ¬ (t ≤ κ j ω ∧ t ≤ κ j ω ∧ lo j i ω t < hi j i ω t ∧
          (X i).path t ω = (Y k).path t ω) :=
        ae_iff.mpr (by simpa only [not_not] using (hAtom i k).2 hWall)
      filter_upwards [hNo,hWall,(X i).upper_bound] with ω hN hW hB hT _
      have hle := hB t hT
      rw [hW t hT hT,hY] at hle
      change (X i).path t ω < Yraw j t ω k
      exact lt_of_le_of_ne hle (fun h => hN ⟨hT,hT,hSep ω i,h.trans (hY k t ω).symm⟩)
    · exact Eventually.of_forall fun _ _ h => (hiᵤ h).elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hLeft i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hRight i)] with ω hL hU hT
  exact ⟨fun i k => hL i k hT,fun i k => hU i k hT⟩

include Ec hlu hy in
/-- At any positive fixed surviving time, the actual random-start pair
is interior and every moving rank has a strictly positive gap. -/
theorem StageConstruction.fixedTime_live_state_healthy
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω →
      (∀ i, (Z t ω).1 i ∈ Ioo l u) ∧ (∀ k, (Z t ω).2 k ∈ Ioo l u) ∧ StrictMono (Z t ω).2 ∧
      (∀ i k, w.lower i = some k → (Z t ω).2 k < (Z t ω).1 i) ∧
      (∀ i k, w.upper i = some k → (Z t ω).1 i < (Z t ω).2 k) := by
  filter_upwards [A.patch,RandomInitialDualClock.path_eq_raw_on_common_prefix G,
    RandomInitialDualClock.path_live_properties G hy,
    ae_all_iff.mpr (fun j => A.fixedTime_rawX_interior G w x Ec hlu hy j ht),
    ae_all_iff.mpr (fun j => A.fixedTime_raw_strict_movingWalls G w x Ec hlu hy hInd j ht)]
    with ω hX hY hLive hInterior hInc hT
  obtain ⟨j,hj⟩ := (RandomInitialDualClock.lt_lifetime_iff G ω t).mp hT
  have hEqY : (Z t ω).2 = Yraw j t ω :=
    hY j t (hj.le.trans (RandomInitialDualClock.stageClock_le_physical F j ω))
  have hEqX (i : ι) : Xraw j t ω i = (Z t ω).1 i := (hX j t hj.le i).1
  refine ⟨fun i => hEqX i ▸ hInterior j hj.le i,(hLive t hT).2.1,(hLive t hT).1,?_,?_⟩
  · intro i k hIndex
    rw [hEqY,← hEqX i]
    exact (hInc j hj.le).1 i k hIndex
  · intro i k hIndex
    rw [hEqY,← hEqX i]
    exact (hInc j hj.le).2 i k hIndex

include Ec hlu hy in
/-- The fixed-time rank is in the strict interior on the actual
surviving event, for any rank ordering compatible with the moving walls. -/
theorem StageConstruction.fixedTime_live_rank_interior
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {m : ℕ} (rnk : Fin m ≃ ι ⊕ Fin (n+1))
    (hRank : ∀ (z : ι → ℝ) (v : Fin (n+1) → ℝ),
      StrictMono v → (∀ i k, w.lower i = some k → v k < z i) →
      (∀ i k, w.upper i = some k → z i < v k) → StrictMono (Sum.elim z v ∘ rnk))
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω →
      (Sum.elim (Z t ω).1 (Z t ω).2 ∘ rnk) ∈ interiorStrictChamber (Ioo l u) m := by
  filter_upwards [A.fixedTime_live_state_healthy G w x Ec hlu hy hInd ht] with ω hGood hT
  obtain ⟨hX,hY,hOrd,hL,hU⟩ := hGood hT
  refine ⟨hRank _ _ hOrd hL hU,?_⟩
  intro i
  cases h : rnk i with
  | inl k => simpa only [Function.comp_apply,h,Sum.elim_inl] using hX k
  | inr k => simpa only [Function.comp_apply,h,Sum.elim_inr] using hY k

include Ec hlu hy in
/-- At a positive deterministic live time, a neighborhood of the
observation follows the same original path inside the strict ranks. -/
theorem StageConstruction.fixedTime_live_rank_eventually_interior
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {m : ℕ} (rnk : Fin m ≃ ι ⊕ Fin (n+1))
    (hRank : ∀ (z : ι → ℝ) (v : Fin (n+1) → ℝ),
      StrictMono v → (∀ i k, w.lower i = some k → v k < z i) →
      (∀ i k, w.upper i = some k → z i < v k) → StrictMono (Sum.elim z v ∘ rnk))
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω →
      ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : WithTop ℝ≥0) < τ ω ∧
        (Sum.elim (Z s ω).1 (Z s ω).2 ∘ rnk) ∈ interiorStrictChamber (Ioo l u) m := by
  filter_upwards [A.fixedTime_live_rank_interior G w x Ec hlu hy hInd rnk hRank ht,
    A.continuous_live G w x hy] with ω hGood hCont hT
  obtain ⟨j,hj⟩ := (RandomInitialDualClock.lt_lifetime_iff G ω t).mp hT
  have hMem := hGood hT
  have hObs : ContinuousAt (fun s => Sum.elim (Z s ω).1 (Z s ω).2 ∘ rnk) t := by
    apply continuousAt_pi.mpr
    intro i
    cases h : rnk i with
    | inl k =>
        simpa only [Function.comp_def,h,Sum.elim_inl] using
          (continuous_apply k).continuousAt.comp (hCont t hT).1.fst
    | inr k =>
        simpa only [Function.comp_def,h,Sum.elim_inr] using
          (continuous_apply k).continuousAt.comp (hCont t hT).1.snd
  have hIn := hObs.preimage_mem_nhds
    ((isOpen_interiorStrictChamber isOpen_Ioo m).mem_nhds hMem)
  filter_upwards [Iio_mem_nhds hj,hIn] with s hs hInner
  exact ⟨(RandomInitialDualClock.lt_lifetime_iff G ω s).mpr ⟨j,hs⟩,hInner⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
