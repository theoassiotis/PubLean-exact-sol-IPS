module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedLivePairLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobComparisonDomain
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobComparisonRank

/-! The two actual reflected upper systems have a common law whenever
the full lower and upper-driver inputs do. No transformed lower SDE is
needed, and the physical regular-wall visits remain in the observed law. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

variable {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
  (W : ScalarOneWallExhaustion I isLower wall)
  (w : InterlacingWallIndices ι (Fin (n+1)))

private theorem physicalSide_le
    (hSide : ∀ r ∈ I, if isLower then wall < r else r < wall)
    {r : ℝ} (hr : r ∈ insert wall I) : if isLower then wall ≤ r else r ≤ wall := by
  rcases mem_insert_iff.mp hr with rfl | hr
  · cases isLower <;> exact le_rfl
  · have hs := hSide r hr
    cases isLower <;> exact hs.le

local notation "J" => oneWallComparisonDomain I isLower
local notation "pad" => oneWallComparisonRow (n := n) isLower wall
local notation "wi" => oneWallComparisonIndices w isLower

include W in
omit [Fintype ι] [Nonempty ι] in
private theorem padded_live_geometry
    (hSide : ∀ r ∈ I, if isLower then wall < r else r < wall)
    (X : ι → ℝ) (Y : Fin (n+1) → ℝ)
    (hY : StrictMono Y) (hYI : ∀ j, Y j ∈ I) (hX : ∀ i, X i ∈ insert wall I)
    (hL : ∀ i j, w.lower i = some j → Y j ≤ X i)
    (hU : ∀ i j, w.upper i = some j → X i ≤ Y j) :
    StrictMono (pad Y) ∧ (∀ j, pad Y j ∈ J) ∧ (∀ i, X i ∈ J) ∧
      (∀ i j, (wi).lower i = some j → pad Y j ≤ X i) ∧
      (∀ i j, (wi).upper i = some j → X i ≤ pad Y j) := by
  have hJ := insertWall_subset_oneWallComparisonDomain W
  exact ⟨oneWallComparisonRow_strictMono isLower wall Y hY (fun j => hSide _ (hYI j)),
    oneWallComparisonRow_mem (isLower := isLower) (hJ (mem_insert wall I))
      (fun j => hJ (mem_insert_of_mem _ (hYI j))),
    fun i => hJ (hX i),
    oneWallComparisonIncidence w isLower wall X Y (fun i => physicalSide_le hSide (hX i)) hL hU⟩

include W in
/-- Identical laws of the original lower paths and the upper-driver
histories identify the original reflected joint position law, including a
finite regular reflector. Both upper equations are used on actual prefixes;
the auxiliary rank and coefficient extension are eliminated from the law. -/
theorem suppliedOneWall_pair_joint_identDistrib_of_ae_continuous
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r → (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (x : ι → ℝ) (fallback : Fin (n+1) → ℝ)
    (hXstart : ∀ i, x i ∈ insert wall I) (hFallbackI : ∀ j, fallback j ∈ I)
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
      StrictMono (Y t ω) ∧ (∀ k, Y t ω k ∈ I) ∧ (∀ i, X t ω i ∈ insert wall I) ∧
        (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
        (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))
    (hGeo' : ∀ᵐ ω ∂Q, ∀ t,
      StrictMono (Y' t ω) ∧ (∀ k, Y' t ω k ∈ I) ∧ (∀ i, X' t ω i ∈ insert wall I) ∧
        (∀ i k, w.lower i = some k → Y' t ω k ≤ X' t ω i) ∧
        (∀ i k, w.upper i = some k → X' t ω i ≤ Y' t ω k))
    (hUpper : ∀ T : ℝ≥0, Nonempty (SuppliedOneWallRankedReflectedPrefix P B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b w isLower wall X Y (fun _ => T)))
    (hUpper' : ∀ T : ℝ≥0, Nonempty (SuppliedOneWallRankedReflectedPrefix Q B' hB' 𝒢 hB'a hind'
      (fun r => Real.sqrt (2*a r)) b w isLower wall X' Y' (fun _ => T))) :
    IdentDistrib (fun ω => (Wread ω,fun t => (X t ω,Y t ω)))
      (fun ω => (Wread' ω,fun t => (X' t ω,Y' t ω))) P Q := by
  have hSide (r : ℝ) (hr : r ∈ I) := W.strict_side_of_mem R.ordConnected D.endpoint_outside hr
  have hJ := insertWall_subset_oneWallComparisonDomain W
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion (isOpen_oneWallComparisonDomain (I := I) (isLower := isLower))
    (ordConnected_oneWallComparisonDomain (I := I) (isLower := isLower))
    (hJ (mem_insert wall I))
  obtain ⟨hm,hf,hX,hL,hU⟩ :=
    padded_live_geometry W w hSide x fallback hFallbackStrict hFallbackI hXstart hFallbackL hFallbackU
  obtain ⟨Dcap⟩ := SuppliedLiveLowerCharts.exists_charts E hX hf hm hL hU
  obtain ⟨hc,hLip,hMod⟩ := oneWallComparison_coefficients W R D L hb hρ hNoise
  let clamp := oneWallComparisonClamp isLower wall
  let σ (r : ℝ) := Real.sqrt (2*a (clamp r))
  have hσEq : EqOn (fun r => Real.sqrt (2*a r)) σ (insert wall I) :=
    fun _ hr => congrArg (fun r => Real.sqrt (2*a r)) (oneWallComparisonClamp_eq_of_mem hr hSide).symm
  have hbEq : EqOn b (b ∘ clamp) (insert wall I) :=
    fun _ hr => congrArg b (oneWallComparisonClamp_eq_of_mem hr hSide).symm
  let Z (t : ℝ≥0) (ω : Ω) := pad (Y t ω)
  let Z' (t : ℝ≥0) (ω : Ω') := pad (Y' t ω)
  have hp := continuous_oneWallComparisonRow (n := n) isLower wall
  let augment (q : (δ → ℝ) × (ℝ≥0 → Fin (n+1) → ℝ)) := (q.1,fun t => pad (q.2 t))
  have hPadLaw : IdentDistrib (fun ω => (Wread ω,fun t => Z t ω))
      (fun ω => (Wread' ω,fun t => Z' t ω)) P Q :=
    hLaw.comp (u := augment) (measurable_fst.prodMk (Measurable.of_eval fun t =>
      hp.measurable.comp ((measurable_pi_apply t).comp measurable_snd)))
  have hCast :=
    Dcap.supplied_live_pair_joint_identDistrib_of_ae_continuousNoise
      hc L 2 hLip hρ hMod hB hBa hind hB' hB'a hind' hNull hNull' driver Wread Wread' hW hW'
      Z Z' (fun t => hp.comp_stronglyMeasurable (hYA t)) (fun t => hp.comp_stronglyMeasurable (hYA' t))
      (hYC.mono fun _ ht => hp.comp ht) (hYC'.mono fun _ ht => hp.comp ht) hPadLaw
      X X' hXA hXA' hXC hXC' hx hx'
      (by
        filter_upwards [hGeo] with ω hg t
        obtain ⟨hs,hy,hx,hL,hU⟩ := hg t
        obtain ⟨hs',hy',_,hL',hU'⟩ := padded_live_geometry W w hSide _ _ hs hy hx hL hU
        exact ⟨hs',hy',hL',hU'⟩)
      (by
        filter_upwards [hGeo'] with ω hg t
        obtain ⟨hs,hy,hx,hL,hU⟩ := hg t
        exact padded_live_geometry W w hSide _ _ hs hy hx hL hU)
      (fun T => (hUpper T).map fun U =>
        U.toComparisonRank w isLower wall (hGeo.mono fun _ hg t _ => (hg t).2.2.1) hσEq hbEq)
      (fun T => (hUpper' T).map fun U =>
        U.toComparisonRank w isLower wall (hGeo'.mono fun _ hg t _ => (hg t).2.2.1) hσEq hbEq)
  let retain (q : (δ → ℝ) × (ℝ≥0 → (ι → ℝ) × (Fin (n+2) → ℝ))) :=
    (q.1,fun t => ((q.2 t).1,fun j => (q.2 t).2 ((oneWallComparisonRank isLower : Fin (n+2)).succAbove j)))
  have hRetain : Measurable retain :=
    measurable_fst.prodMk (Measurable.of_eval fun t =>
      (measurable_fst.prodMk (Measurable.of_eval fun j =>
        (measurable_pi_apply ((oneWallComparisonRank isLower : Fin (n+2)).succAbove j)).comp measurable_snd)).comp
          ((measurable_pi_apply t).comp measurable_snd))
  simpa only [Function.comp_def,retain,Z,Z',oneWallComparisonRow_original] using hCast.comp hRetain

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
