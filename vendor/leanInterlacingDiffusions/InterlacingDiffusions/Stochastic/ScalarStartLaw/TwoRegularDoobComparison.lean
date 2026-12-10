module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedLivePairLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobComparisonRank
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointSupplied
public import InterlacingDiffusions.Analysis.DiffusionDriftExtensionYW

/-! The two physical endpoints are retained as constant comparison walls.
Identical lower paths and upper drivers determine the same physical pair law. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1700000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

open OneWallRegularTwoLevelStage ScalarStartLaw

variable {n : ℕ} {ι : Type*}

local notation "lo" => oneWallComparisonRank (n := n) true
local notation "hi" => oneWallComparisonRank (n := n+1) false
local notation "low" => (Fin.succAbove hi lo)

/-- Rank of an original lower coordinate after inserting both endpoints. -/
def twoRegularComparisonMiddleRank (j : Fin (n+1)) : Fin (n+3) :=
  Fin.succAbove hi (Fin.succAbove lo j)

local notation "jmid" => twoRegularComparisonMiddleRank

/-- Insert the left and right comparison walls around the strict lower row. -/
def twoRegularComparisonRow (l u : ℝ) (y : Fin (n+1) → ℝ) : Fin (n+3) → ℝ :=
  oneWallComparisonRow false u (oneWallComparisonRow true l y)

@[simp] theorem twoRegularComparisonRow_lower (l u : ℝ) (y : Fin (n+1) → ℝ) :
    twoRegularComparisonRow l u y low = l := by simp [twoRegularComparisonRow]

@[simp] theorem twoRegularComparisonRow_upper (l u : ℝ) (y : Fin (n+1) → ℝ) :
    twoRegularComparisonRow l u y hi = u := by simp [twoRegularComparisonRow]

@[simp] theorem twoRegularComparisonRow_original (l u : ℝ) (y : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    twoRegularComparisonRow l u y (jmid i) = y i := by
  simp [twoRegularComparisonRow,twoRegularComparisonMiddleRank]

private theorem jmid_lower (j : Fin (n+1)) : low < jmid j :=
  Fin.strictMono_succAbove _ (by simp [oneWallComparisonRank])

private theorem jmid_upper (j : Fin (n+1)) : jmid j < hi := by
  simpa [twoRegularComparisonMiddleRank,oneWallComparisonRank] using Fin.castSucc_lt_last (Fin.succAbove lo j)

private theorem low_upper : (low : Fin (n+3)) < hi := by
  simpa [oneWallComparisonRank] using Fin.castSucc_lt_last (0 : Fin (n+2))

@[no_expose] def twoRegularComparisonIndices (w : InterlacingWallIndices ι (Fin (n+1))) :
    InterlacingWallIndices ι (Fin (n+3)) where
  lower i := some (((w.lower i).map jmid).getD low)
  upper i := some (((w.upper i).map jmid).getD hi)
  ordered i j k hj hk := by
    have hj' := Option.some.inj hj
    have hk' := Option.some.inj hk
    rw [← hj',← hk']
    cases hl : w.lower i <;> cases hu : w.upper i
    · exact low_upper
    · simpa only [hl,hu,Option.map_none,Option.map_some,
        Option.getD_none,Option.getD_some] using (jmid_lower (n := n) _)
    · simpa only [hl,hu,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some]
        using jmid_upper _
    · simpa only [hl,hu,Option.map_some,Option.getD_some,twoRegularComparisonMiddleRank] using
        (Fin.strictMono_succAbove _ (Fin.strictMono_succAbove _ (w.ordered i _ _ hl hu)))

local notation "pad" => twoRegularComparisonRow
local notation "wi" => twoRegularComparisonIndices

/-- Inserting both physical endpoints preserves strict order and ranked
incidence for a supplied upper row in the closed interval. -/
theorem padded_geometry (w : InterlacingWallIndices ι (Fin (n+1))) {l u : ℝ} (hlu : l < u)
    (X : ι → ℝ) (Y : Fin (n+1) → ℝ)
    (hY : StrictMono Y) (hYI : ∀ j, Y j ∈ Ioo l u) (hX : ∀ i, X i ∈ Icc l u)
    (hL : ∀ i j, w.lower i = some j → Y j ≤ X i)
    (hU : ∀ i j, w.upper i = some j → X i ≤ Y j) :
    StrictMono (pad l u Y) ∧
      (∀ i j, (wi w).lower i = some j → pad l u Y j ≤ X i) ∧
      (∀ i j, (wi w).upper i = some j → X i ≤ pad l u Y j) := by
  have hMid := oneWallComparisonRow_strictMono true l Y hY (fun j => (hYI j).1)
  refine ⟨oneWallComparisonRow_strictMono false u _ hMid ?_,?_,?_⟩
  · intro i
    rcases Fin.eq_self_or_eq_succAbove lo i with rfl | ⟨j,rfl⟩
    · simpa [oneWallComparisonRow_wall] using hlu
    · simpa [oneWallComparisonRow_original] using (hYI j).2
  · intro i j h
    simp only [twoRegularComparisonIndices] at h
    have he := Option.some.inj h
    rw [← he]
    cases hl : w.lower i with
    | none => simpa only [hl,Option.map_none,Option.getD_none,twoRegularComparisonRow_lower]
        using (hX i).1
    | some k => simpa only [hl,Option.map_some,Option.getD_some,twoRegularComparisonRow_original]
        using hL i k hl
  · intro i j h
    simp only [twoRegularComparisonIndices] at h
    have he := Option.some.inj h
    rw [← he]
    cases hu : w.upper i with
    | none => simpa only [hu,Option.map_none,Option.getD_none,twoRegularComparisonRow_upper]
        using (hX i).2
    | some k => simpa only [hu,Option.map_some,Option.getD_some,twoRegularComparisonRow_original]
        using hU i k hu

/-- Re-label the same contacts, equations and individual pushes. -/
@[no_expose] def SuppliedTwoRegularRankedReflectedPrefix.toComparisonRank
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {σ b σ' b' : ℝ → ℝ} {l u : ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
    {X : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ} {r : Ω → ℝ≥0}
    (U : SuppliedTwoRegularRankedReflectedPrefix P B hB ℱ hBa hind σ b w l u X Y r)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, X t ω i ∈ Icc l u)
    (hσ : EqOn σ σ' (Icc l u)) (hb : EqOn b b' (Icc l u)) :
    SuppliedRankedReflectedPrefix P B hB ℱ hBa hind σ' b' (wi w)
      X (fun t ω => pad l u (Y t ω)) r where
  lower := U.lower
  upper := U.upper
  equation i := {
    U.equation i with
    noise_prefix := by
      filter_upwards [U.path_eq,hX,(U.equation i).noise_prefix] with ω he hx hn t ht
      rw [hn t ht,he t ht i]
      exact hσ (hx t ht i)
    drift_prefix := by
      filter_upwards [U.path_eq,hX,(U.equation i).drift_prefix] with ω he hx hn t ht
      rw [hn t ht,he t ht i]
      exact hb (hx t ht i) }
  path_eq := U.path_eq
  lower_rank i := (U.lower_support i).mono fun ω h =>
    h.mono fun t ht => by
      rcases ht with ⟨hw,he⟩ | ⟨j,hw,he⟩
      · exact ⟨low,by simp [twoRegularComparisonIndices,hw],by simpa only [twoRegularComparisonRow_lower] using he⟩
      · exact ⟨jmid j,by simp [twoRegularComparisonIndices,hw],
          by simpa only [twoRegularComparisonRow_original] using he⟩
  upper_rank i := (U.upper_support i).mono fun ω h =>
    h.mono fun t ht => by
      rcases ht with ⟨hw,he⟩ | ⟨j,hw,he⟩
      · exact ⟨hi,by simp [twoRegularComparisonIndices,hw],by simpa only [twoRegularComparisonRow_upper] using he⟩
      · exact ⟨jmid j,by simp [twoRegularComparisonIndices,hw],
          by simpa only [twoRegularComparisonRow_original] using he⟩

/-- Inserting the two physical ranks preserves each original regulator. -/
theorem SuppliedTwoRegularRankedReflectedPrefix.toComparisonRank_pushes
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {σ b σ' b' : ℝ → ℝ} {l u : ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
    {X : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ} {r : Ω → ℝ≥0}
    (U : SuppliedTwoRegularRankedReflectedPrefix P B hB ℱ hBa hind σ b w l u X Y r)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, X t ω i ∈ Icc l u)
    (hσ : EqOn σ σ' (Icc l u)) (hb : EqOn b b' (Icc l u)) (i : ι) :
    ((U.toComparisonRank hX hσ hb).equation i).lowerPush = (U.equation i).lowerPush ∧
      ((U.toComparisonRank hX hσ hb).equation i).upperPush = (U.equation i).upperPush :=
  ⟨rfl,rfl⟩

variable [Fintype ι] [Nonempty ι]

/-- With the same joint law of the original lower path and all upper
drivers, the two actual two-wall reflected equations have the same
pair law. The added reflecting wall ranks are discarded. -/
theorem suppliedTwoRegular_pair_joint_identDistrib_of_ae_continuous
    (w : InterlacingWallIndices ι (Fin (n+1)))
    {a b : ℝ → ℝ} {l u : ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (x : ι → ℝ) (fallback : Fin (n+1) → ℝ)
    (hXstart : ∀ i, x i ∈ Icc l u) (hFallbackI : ∀ j, fallback j ∈ Ioo l u)
    (hFallbackStrict : StrictMono fallback)
    (hFallbackL : ∀ i j, w.lower i = some j → fallback j ≤ x i)
    (hFallbackU : ∀ i j, w.upper i = some j → x i ≤ fallback j)
    {Ω Ω' δ : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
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
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hNull' : ∀ N : Set Ω', MeasurableSet N → Q N = 0 → MeasurableSet[𝒢 0] N)
    (driver : ι → ℝ≥0 → δ) (Wread : Ω → δ → ℝ) (Wread' : Ω' → δ → ℝ)
    (hW : ∀ i ω t, Wread ω (driver i t) = B i t ω)
    (hW' : ∀ i ω t, Wread' ω (driver i t) = B' i t ω)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (Y' : ℝ≥0 → Ω' → Fin (n+1) → ℝ)
    (hYA : StronglyAdapted ℱ Y) (hYA' : StronglyAdapted 𝒢 Y')
    (hYC : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hYC' : ∀ᵐ ω ∂Q, Continuous (fun t => Y' t ω))
    (hLaw : IdentDistrib (fun ω => (Wread ω,fun t => Y t ω))
      (fun ω => (Wread' ω,fun t => Y' t ω)) P Q)
    (X : ℝ≥0 → Ω → ι → ℝ) (X' : ℝ≥0 → Ω' → ι → ℝ)
    (hXA : StronglyAdapted ℱ X) (hXA' : StronglyAdapted 𝒢 X')
    (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hXC' : ∀ᵐ ω ∂Q, Continuous (fun t => X' t ω))
    (hx : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i) (hx' : ∀ᵐ ω ∂Q, ∀ i, X' 0 ω i = x i)
    (hGeo : ∀ᵐ ω ∂P, ∀ t,
      StrictMono (Y t ω) ∧ (∀ k, Y t ω k ∈ Ioo l u) ∧ (∀ i, X t ω i ∈ Icc l u) ∧
        (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
        (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))
    (hGeo' : ∀ᵐ ω ∂Q, ∀ t,
      StrictMono (Y' t ω) ∧ (∀ k, Y' t ω k ∈ Ioo l u) ∧ (∀ i, X' t ω i ∈ Icc l u) ∧
        (∀ i k, w.lower i = some k → Y' t ω k ≤ X' t ω i) ∧
        (∀ i k, w.upper i = some k → X' t ω i ≤ Y' t ω k))
    (hUpper : ∀ T : ℝ≥0, Nonempty (SuppliedTwoRegularRankedReflectedPrefix P B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b w l u X Y (fun _ => T)))
    (hUpper' : ∀ T : ℝ≥0, Nonempty (SuppliedTwoRegularRankedReflectedPrefix Q B' hB' 𝒢 hB'a hind'
      (fun r => Real.sqrt (2*a r)) b w l u X' Y' (fun _ => T))) :
    IdentDistrib (fun ω => (Wread ω,fun t => (X t ω,Y t ω)))
      (fun ω => (Wread' ω,fun t => (X' t ω,Y' t ω))) P Q := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion (I := (univ : Set ℝ))
    isOpen_univ ordConnected_univ (mem_univ l)
  obtain ⟨hStrict,hL,hU⟩ := padded_geometry w hlu x fallback hFallbackStrict hFallbackI hXstart hFallbackL hFallbackU
  obtain ⟨Dcap⟩ := SuppliedLiveLowerCharts.exists_charts E
    (fun i => mem_univ (x i)) (fun i => mem_univ (pad l u fallback i)) hStrict hL hU
  let σ (v : ℝ) := Real.sqrt (2*a v)
  let σ' := retractCoefficient σ l u hlu.le
  let b' := retractCoefficient b l u hlu.le
  obtain ⟨K,hbC,hσ,hN⟩ := exists_closed_coefficients R hlu Dₗ Dᵤ L hb
  have hσC : ContinuousOn σ' univ := (retractCoefficient_uniformContinuous hlu.le hσ).continuous.continuousOn
  have hbL : LipschitzOnWith L b' univ := (lipschitzWith_retractCoefficient_of_lipschitzOnWith hlu.le hbC).lipschitzOnWith
  have hσEq : EqOn σ σ' (Icc l u) := fun _ hv => (retractCoefficient_eq hlu.le hv).symm
  have hbEq : EqOn b b' (Icc l u) := fun _ hv => (retractCoefficient_eq hlu.le hv).symm
  have hNoise (s : ℝ) (_hs : s ∈ univ) (r : ℝ) (_hr : r ∈ univ) (hne : s ≠ r) :
      (σ' s - σ' r)^2 ≤ (K : ℝ)*|s-r| :=
    yw_bound_retractCoefficient hlu.le scalarLinearYWModulus K (fun x hx y hy _ => hN x hx y hy) hne
  let Z (t : ℝ≥0) (ω : Ω) := pad l u (Y t ω)
  let Z' (t : ℝ≥0) (ω : Ω') := pad l u (Y' t ω)
  have hp : Continuous (pad l u : (Fin (n+1) → ℝ) → Fin (n+3) → ℝ) :=
    (continuous_oneWallComparisonRow false u).comp (continuous_oneWallComparisonRow true l)
  let augment (q : (δ → ℝ) × (ℝ≥0 → Fin (n+1) → ℝ)) := (q.1,fun t => pad l u (q.2 t))
  have hPadLaw : IdentDistrib (fun ω => (Wread ω,fun t => Z t ω))
      (fun ω => (Wread' ω,fun t => Z' t ω)) P Q :=
    hLaw.comp (u := augment) (measurable_fst.prodMk (Measurable.of_eval fun t =>
      hp.measurable.comp ((measurable_pi_apply t).comp measurable_snd)))
  have hCast :=
    Dcap.supplied_live_pair_joint_identDistrib_of_ae_continuousNoise
      hσC L K hbL scalarLinearYWModulus hNoise hB hBa hind hB' hB'a hind' hNull hNull' driver Wread Wread' hW hW'
      Z Z' (fun t => hp.comp_stronglyMeasurable (hYA t)) (fun t => hp.comp_stronglyMeasurable (hYA' t))
      (hYC.mono fun _ ht => hp.comp ht) (hYC'.mono fun _ ht => hp.comp ht) hPadLaw
      X X' hXA hXA' hXC hXC' hx hx'
      (by
        filter_upwards [hGeo] with ω hg t
        obtain ⟨hs,hy,hx,hL,hU⟩ := hg t
        obtain ⟨hs',hL',hU'⟩ := padded_geometry w hlu _ _ hs hy hx hL hU
        exact ⟨hs',fun _ => mem_univ _,hL',hU'⟩)
      (by
        filter_upwards [hGeo'] with ω hg t
        obtain ⟨hs,hy,hx,hL,hU⟩ := hg t
        obtain ⟨hs',hL',hU'⟩ := padded_geometry w hlu _ _ hs hy hx hL hU
        exact ⟨hs',fun _ => mem_univ _,fun _ => mem_univ _,hL',hU'⟩)
      (fun T => (hUpper T).map fun U =>
        U.toComparisonRank (hGeo.mono fun _ hg t _ => (hg t).2.2.1) hσEq hbEq)
      (fun T => (hUpper' T).map fun U =>
        U.toComparisonRank (hGeo'.mono fun _ hg t _ => (hg t).2.2.1) hσEq hbEq)
  let retain (q : (δ → ℝ) × (ℝ≥0 → (ι → ℝ) × (Fin (n+3) → ℝ))) :=
    (q.1,fun t => ((q.2 t).1,fun j : Fin (n+1) => (q.2 t).2 (jmid j)))
  have hRetain : Measurable retain :=
    measurable_fst.prodMk (Measurable.of_eval fun t =>
      (measurable_fst.prodMk (Measurable.of_eval fun j : Fin (n+1) =>
        (measurable_pi_apply (jmid j)).comp measurable_snd)).comp
          ((measurable_pi_apply t).comp measurable_snd))
  simpa only [Function.comp_def,retain,Z,Z',twoRegularComparisonRow_original] using hCast.comp hRetain

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
