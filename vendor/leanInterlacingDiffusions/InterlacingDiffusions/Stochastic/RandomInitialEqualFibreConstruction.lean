module

public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibreProduct
public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibreKilledLaw
public import InterlacingDiffusions.Stochastic.RandomInitialDualFiltration
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedKilledLaw
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedSolution

/-! The actual equal-size reflected solution with an unrestricted
initial lower fibre. Each chart is constructed on the common Brownian
basis. The canonical reflected and autonomous equations, both pushes,
and the earlier-event killed block law are pasted along the initial
measurable partition. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic

/-- The equal-size source system on a common basis through its actual
lifetime, with canonical equations on an exhausting sequence of clocks. -/
structure EqualInitialReflectedSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (B : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (ℱL : Filtration ℝ≥0 mΩ) (a b : ℝ → ℝ) {I : Set ℝ}
    (x : interiorStrictChamber I (n+1)) (y : Ω → StrictEqualInitialFibre x)
    (z₀ : EqualInitialLive I (n+1))
    (K : ℝ≥0 → Kernel (EqualInitialLive I (n+1)) (EqualInitialLive I (n+1))) where
  observation : ℝ≥0 → Ω → (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)
  lifetime : Ω → WithTop ℝ≥0
  lowerLifetime : Ω → WithTop ℝ≥0
  lowerPush : ℝ≥0 → Ω → Fin (n+1) → ℝ
  upperPush : ℝ≥0 → Ω → Fin (n+1) → ℝ
  clock : ℕ → Ω → ℝ≥0
  lowerWall : ℕ → Fin (n+1) → Ω → C(ℝ≥0,ℝ)
  upperWall : ℕ → Fin (n+1) → Ω → C(ℝ≥0,ℝ)
  reflectedPrefix : ∀ j i, ReflectedPrefixEquation P (B (.inl i)) (hB (.inl i)) ℱ
    (hBa (.inl i)) (hind (.inl i)) (fun r => Real.sqrt (2*a r)) b (lowerWall j i) (upperWall j i) (clock j)
  dualPrefix : ∀ j i, UnreflectedPrefixEquation P (B (.inr i)) (hB (.inr i)) ℱ
    (hBa (.inr i)) (hind (.inr i)) (fun r => Real.sqrt (2*a r)) (fun r => deriv a r-b r) (clock j)
  initial : ∀ ω, observation 0 ω = (x.val,(y ω).lowerState)
  observation_adapted : StronglyAdapted ℱ observation
  lower_adapted : StronglyAdapted ℱL (fun t ω => (observation t ω).2)
  lowerPush_adapted : StronglyAdapted ℱ lowerPush
  upperPush_adapted : StronglyAdapted ℱ upperPush
  lifetime_isStoppingTime : IsStoppingTime ℱ lifetime
  lowerLifetime_isStoppingTime : IsStoppingTime ℱL lowerLifetime
  lifetime_eq_lower : lifetime =ᵐ[P] lowerLifetime
  lifetime_pos : ∀ ω, 0 < lifetime ω
  clock_isStoppingTime : ∀ j, IsStoppingTime ℱ (fun ω => (clock j ω : WithTop ℝ≥0))
  lifetime_eq_iSup : ∀ ω, lifetime ω = ⨆ j, (clock j ω : WithTop ℝ≥0)
  clock_mono : ∀ᵐ ω ∂P, Monotone (fun j => clock j ω)
  continuous_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    ContinuousAt (fun u => observation u ω) t
  live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    observation t ω ∈ interlacingLiveSet (equalInitialWeak (n+1)) I I
  strict_rank_live : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < lifetime ω →
    StrictMono (Sum.elim (observation t ω).1 (observation t ω).2 ∘ equalFlowRankEquiv (n+1))
  patch : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock j ω → ∀ i,
    (reflectedPrefix j i).path t ω = (observation t ω).1 i ∧
    (dualPrefix j i).path t ω = (observation t ω).2 i ∧
    (reflectedPrefix j i).lowerPush ω t = lowerPush t ω i ∧
    (reflectedPrefix j i).upperPush ω t = upperPush t ω i
  regulator_contacts : ∀ᵐ ω ∂P, ∀ j i,
    (∀ᵐ t ∂((reflectedPrefix j i).lowerPush ω).measure.restrict (Iic (clock j ω)),
      ∃ k, (InterlacingWallIndices.equal (n+1)).lower i = some k ∧ (observation t ω).1 i = (observation t ω).2 k) ∧
    (∀ᵐ t ∂((reflectedPrefix j i).upperPush ω).measure.restrict (Iic (clock j ω)),
      ∃ k, (InterlacingWallIndices.equal (n+1)).upper i = some k ∧ (observation t ω).1 i = (observation t ω).2 k)
  killed : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
    nnrealKilledCarrierMeasure (P.restrict A) z₀ observation lifetime t =
      (nnrealKilledCarrierMeasure (P.restrict A) z₀ observation lifetime s).bind (K (t-s))

end InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω₀ Ω : Type*} {m₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  (B : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (ℱL : Filtration ℝ≥0 mΩ) (hLe : ℱL ≤ ℱ) (hLBa : ∀ i, StronglyAdapted ℱL (B (.inr i)))
  (hindL : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B (.inr i) t ω-B (.inr i) s ω) inferInstance) (ℱL s) P)

set_option quotPrecheck false
local notation "K" => actualEqualFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk

include hLe hLBa hindL in
/-- Actual equal-size construction. The free first lower coordinate is
localized by its measurable chart index, so no smoothness, support, or
moment condition is imposed on the initial fibre law. -/
theorem exists_equalInitialReflectedSolution_of_nonregular_BC
    (hNullJ : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hNullL : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱL 0] N)
    (hPathInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    (hCross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hJoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly Kσ : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (Kσ : ℝ)*ρ |s-r|)
    (x : interiorStrictChamber I (n+1)) (y : Ω → StrictEqualInitialFibre x)
    (hya : Measurable[ℱL 0] y) (fallback : StrictEqualInitialFibre x) :
    Nonempty (EqualInitialReflectedSolution P B hB ℱ hBa hind ℱL a b x y fallback.pair K) := by
  let D := (exists_equalInitialCharts E fallback).some
  let index (ω : Ω) : ℕ := StrictEqualInitialFibre.chartIndex D.dual (y ω)
  have hiL : Measurable[ℱL 0] index := (StrictEqualInitialFibre.chartIndex_measurable D.dual).comp hya
  have hi : Measurable[ℱ 0] index := hiL.mono (hLe 0) le_rfl
  let ξ (q : ℕ) (ω : Ω) := (D.branch y q ω).lowerState
  have hξa (q : ℕ) : StronglyMeasurable[ℱL 0] (ξ q) :=
    (StrictEqualInitialFibre.lowerState_measurable.comp (D.branch_measurable hya q)).stronglyMeasurable
  have hY (q : ℕ) (ω : Ω) : StrictMono (ξ q ω) := (D.branch y q ω).strictMono
  have hBounds (q : ℕ) (i : Fin (n+1)) (ω : Ω) :
      ξ q ω i ∈ Ioo ((D.dual.shift q).lower 0) ((D.dual.shift q).upper 0) :=
    D.branch_contains y q 0 ω i
  have hLC (q : ℕ) (i : Fin (n+1)) :
      Nonempty (RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱL (hLBa i) (hindL i)
        a (fun r => deriv a r-b r) (D.dual.shift q) (fun ω => ξ q ω i)) :=
    exists_randomInitialInteriorFamily_yw (hB (.inr i)) ℱL (hLBa i) (hindL i)
      hNullL R.dual Ly hyb hρ Kσ hnoise (D.dual.shift q) _
      ((continuous_apply i).comp_stronglyMeasurable (hξa q)) (hBounds q i)
  let Gsmall (q : ℕ) (i : Fin (n+1)) := (hLC q i).some
  let G (q : ℕ) (i : Fin (n+1)) : RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱ
      (hBa (.inr i)) (hind (.inr i)) a (fun r => deriv a r-b r)
      (D.dual.shift q) (fun ω => ξ q ω i) := (Gsmall q i).enlargeFiltration hLe
  let w := InterlacingWallIndices.equal (n+1)
  let u (i : Fin (n+1)) : I := ⟨x.val i, x.property.2 i⟩
  let C (q : ℕ) := (RandomInitialTwoLevelCompactStage.exists_interiorStageConstruction
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i))
    (G q) w u R hNullJ hc hk hv (Or.inl fun i => ⟨i,rfl⟩) (Or.inr hUpper)
    Lb Kσ hb hρ hnoise (hY q) (fun ω => (D.branch y q ω).weak_incidence.1)
    (fun ω => (D.branch y q ω).weak_incidence.2)).some
  let Z (q : ℕ) := RandomInitialTwoLevelCompactStage.observation
    B hB ℱ hBa hind (G q) w u (C q).outer (C q).prefixes
  let κ (q j : ℕ) := RandomInitialTwoLevelCompactStage.clock (RandomInitialDualClock.prefixes (G q))
    w u (C q).outer (C q).inner (C q).prefixes j
  let τ (q : ℕ) := RandomInitialTwoLevelCompactStage.lifetime (RandomInitialDualClock.prefixes (G q))
    w u (C q).outer (C q).inner (C q).prefixes
  let σ (q : ℕ) := RandomInitialDualClock.lifetime (Gsmall q)
  let L (q : ℕ) := RandomInitialTwoLevelCompactStage.lowerPush
    (RandomInitialDualClock.prefixes (G q)) w u (C q).outer (C q).prefixes
  let U (q : ℕ) := RandomInitialTwoLevelCompactStage.upperPush
    (RandomInitialDualClock.prefixes (G q)) w u (C q).outer (C q).prefixes
  let lo (q j : ℕ) := RandomInitialTwoLevelCompactStage.lower
    (RandomInitialDualClock.prefixes (G q)) w (C q).outer j
  let hiWall (q j : ℕ) := RandomInitialTwoLevelCompactStage.upper
    (RandomInitialDualClock.prefixes (G q)) w (C q).outer j
  have hτ (q : ℕ) : IsStoppingTime ℱ (τ q) :=
    RandomInitialTwoLevelCompactStage.lifetime_isStoppingTime
      (RandomInitialDualClock.prefixes (G q)) w u (C q).outer (C q).inner (C q).prefixes
  have hκ (q j : ℕ) : IsStoppingTime ℱ (fun ω => (κ q j ω : WithTop ℝ≥0)) :=
    boundedClosedExitTime_isStoppingTime_of_continuous ℱ _
      (RandomInitialTwoLevelCompactStage.sensor_adapted
        (RandomInitialDualClock.prefixes (G q)) w u (C q).outer (C q).inner (C q).prefixes j)
      (RandomInitialTwoLevelCompactStage.sensor_continuous
        (RandomInitialDualClock.prefixes (G q)) w u (C q).outer (C q).inner (C q).prefixes j)
      (scalarInteriorHorizon j)
  have hZa (q : ℕ) : StronglyAdapted ℱ (Z q) :=
    RandomInitialTwoLevelCompactStage.observation_adapted B hB ℱ hBa hind
      (G q) w u (C q).outer (C q).prefixes
  have hVm : MeasurableSet (interlacingLiveSet (equalInitialWeak (n+1)) I I) :=
    interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hPatch (q : ℕ) := (C q).patch.mono fun ω h j t ht i => (h j t ht i).1
  have hLive (q : ℕ) :=
    RandomInitialTwoLevelCompactStage.observation_mem_live B hB ℱ hBa hind (G q) w u
      (C q).outer (C q).inner (C q).prefixes (hPatch q) (hY q)
      (C q).x_inside (C q).y_inside (equalInitialWeak (n+1))
      InterlacingWallIndices.equalInterlaces_of_incidence
  let PE (q j : ℕ) (i : Fin (n+1)) := (C q).prefixEquation j i
  let DE (q j : ℕ) (i : Fin (n+1)) :=
    ((G q i).prefix_data j).equation.scalarRestrict (κ q j) (Eventually.of_forall fun ω =>
      (RandomInitialTwoLevelCompactStage.clock_le_wall (RandomInitialDualClock.prefixes (G q))
        w u (C q).outer (C q).inner (C q).prefixes j ω).trans
        (RandomInitialDualClock.stageClock_le_coordinate (RandomInitialDualClock.prefixes (G q)) j i ω))
  refine ⟨{
    observation := fun t ω => Z (index ω) t ω
    lifetime := fun ω => τ (index ω) ω
    lowerLifetime := fun ω => σ (index ω) ω
    lowerPush := fun t ω => L (index ω) t ω
    upperPush := fun t ω => U (index ω) t ω
    clock := fun j ω => κ (index ω) j ω
    lowerWall := fun j i ω => lo (index ω) j i ω
    upperWall := fun j i ω => hiWall (index ω) j i ω
    reflectedPrefix := fun j i => ReflectedPrefixEquation.pasteInitialNat index hi (fun q => PE q j i)
    dualPrefix := fun j i => UnreflectedPrefixEquation.pasteInitialNat index hi (fun q => DE q j i)
    initial := ?_
    observation_adapted := ?_
    lower_adapted := ?_
    lowerPush_adapted := ?_
    upperPush_adapted := ?_
    lifetime_isStoppingTime := isStoppingTime_initial_nat_select index hi τ hτ
    lowerLifetime_isStoppingTime := isStoppingTime_initial_nat_select index hiL σ
      (fun q => RandomInitialDualClock.lifetime_isStoppingTime (Gsmall q))
    lifetime_eq_lower := ae_select_initial_nat index (fun q => (C q).lifetime_eq)
    lifetime_pos := fun ω => (C (index ω)).lifetime_pos (hY (index ω)) ω
    clock_isStoppingTime := fun j => isStoppingTime_initial_nat_select index hi
      (fun q ω => (κ q j ω : WithTop ℝ≥0)) (fun q => hκ q j)
    lifetime_eq_iSup := fun _ => rfl
    clock_mono := ae_select_initial_nat index (fun q => (C q).clock_mono)
    continuous_live := ?_
    live := ae_select_initial_nat index hLive
    strict_rank_live := ?_
    patch := ?_
    regulator_contacts := ?_
    killed := ?_ }⟩
  · intro ω
    have h := RandomInitialTwoLevelCompactStage.observation_initial B hB ℱ hBa hind
      (G (index ω)) w u (C (index ω)).outer (C (index ω)).prefixes ω
    change Z (index ω) 0 ω = (x.val, ξ (index ω) ω) at h
    rw [h]
    exact Prod.ext rfl (congrArg StrictEqualInitialFibre.lowerState (D.branch_eq_of_index y ω))
  · have ha := adapted_initial_nat_select index hi Z (fun q t => (hZa q t).measurable)
    exact fun t => (ha t).stronglyMeasurable
  · let J (q : ℕ) := RandomInitialDualClock.path (Gsmall q)
    have hJ := adapted_initial_nat_select index hiL J
      (fun q t => (RandomInitialDualClock.path_adapted (Gsmall q) t).measurable)
    exact fun t => (hJ t).stronglyMeasurable
  · have hL := adapted_initial_nat_select index hi L (fun q t => ((C q).lowerPush_adapted t).measurable)
    exact fun t => (hL t).stronglyMeasurable
  · have hU := adapted_initial_nat_select index hi U (fun q t => ((C q).upperPush_adapted t).measurable)
    exact fun t => (hU t).stronglyMeasurable
  · exact ae_select_initial_nat index fun q =>
      RandomInitialTwoLevelCompactStage.observation_continuousAt_before_lifetime
        B hB ℱ hBa hind (G q) w u (C q).outer (C q).inner (C q).prefixes (hPatch q)
  · intro t
    by_cases ht : t = 0
    · subst t
      exact Eventually.of_forall fun ω _ => by
        rw [show Z (index ω) 0 ω = (x.val, ξ (index ω) ω) from
          RandomInitialTwoLevelCompactStage.observation_initial B hB ℱ hBa hind
            (G (index ω)) w u (C (index ω)).outer (C (index ω)).prefixes ω]
        exact (D.branch y (index ω) ω).strict_rank
    · have hRank (q : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ q ω →
          StrictMono (Sum.elim (Z q t ω).1 (Z q t ω).2 ∘ equalFlowRankEquiv (n+1)) :=
        RandomInitialTwoLevelCompactStage.ae_strict_sourceRank_before_lifetime
          B hB ℱ hBa hind (G q) w u (C q).outer (C q).inner (C q).prefixes (hPatch q)
          (hY q) (C q).padded (C q).y_inside R hPathInd (lt_of_le_of_ne bot_le (Ne.symm ht))
          (equalFlowRankEquiv (n+1)) InterlacingWallIndices.strictMono_equal_rank_of_incidence
      exact ae_select_initial_nat index hRank
  · have hBranchPatch (q : ℕ) : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ q j ω → ∀ i,
        (PE q j i).path t ω = (Z q t ω).1 i ∧
        (DE q j i).path t ω = (Z q t ω).2 i ∧
        (PE q j i).lowerPush ω t = L q t ω i ∧
        (PE q j i).upperPush ω t = U q t ω i := by
      filter_upwards [(C q).patch,RandomInitialDualClock.path_eq_raw_on_common_prefix (G q)]
        with ω hp hyEq j t ht i
      have hyCl := (RandomInitialTwoLevelCompactStage.clock_le_wall
        (RandomInitialDualClock.prefixes (G q)) w u (C q).outer (C q).inner (C q).prefixes j ω).trans
          (RandomInitialDualClock.stageClock_le_physical (RandomInitialDualClock.prefixes (G q)) j ω)
      have hDual :
          (DE q j i).path t ω = (Z q t ω).2 i := by
        change ((G q i).prefix_data j).equation.path t ω = (Z q t ω).2 i
        rw [((G q i).prefix_data j).equation_path]
        exact (congrFun (hyEq j t (ht.trans hyCl)) i).symm
      obtain ⟨hX,hLo,hHi⟩ := hp j t ht i
      exact ⟨hX,hDual,hLo,hHi⟩
    exact ae_select_initial_nat index hBranchPatch
  · exact ae_select_initial_nat index fun q => (ae_all_iff.mpr (fun i => (C q).regulator_contacts (hY q) i)).mono
      fun _ h j i => h i j
  · intro s t hst A hA
    exact nnrealKilledCarrierMeasure_bind_initial_nat_select hi hVm fallback.pair
      (fun q t => ((hZa q t).mono (ℱ.le t)).measurable) hτ hA (K (t-s))
      (fun q D₀ hD₀ => RandomInitialTwoLevelCompactStage.equal_killedLaw_eq_bind_block_of_nonregular_BC
        F₀ G₀ R hNull hc hk B hB ℱ hBa hind (G q) u (C q) hv hLower hUpper
        (hY q) hPathInd hCross hJoint fallback.pair hst D₀ hD₀)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
