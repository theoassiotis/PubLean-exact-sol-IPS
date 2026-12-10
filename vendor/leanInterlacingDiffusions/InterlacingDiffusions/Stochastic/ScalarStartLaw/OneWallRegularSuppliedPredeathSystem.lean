module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedUpperComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedLowerComparison

/-! The literal supplied regular-wall system and its comparison with the
constructed reference before the first lower collision or endpoint death. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

/-- Actual upper equations on a closed stopping prefix whose physical
reflecting endpoint stays live. The supports name the fixed wall or the
ranked lower coordinate. An absent artificial side carries no mass. -/
structure SuppliedOneWallRankedReflectedPrefix {Ω ι κ : Type*} [LT κ]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (w : InterlacingWallIndices ι κ)
    (isLower : Bool) (wall : ℝ)
    (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → κ → ℝ) (r : Ω → ℝ≥0) where
  lower : ι → Ω → C(ℝ≥0,ℝ)
  upper : ι → Ω → C(ℝ≥0,ℝ)
  equation : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    σ b (lower i) (upper i) r
  path_eq : ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (equation i).path t ω = X t ω i
  lower_support : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂((equation i).lowerPush ω).measure.restrict (Iic (r ω)),
    (physicalLower w isLower i = true ∧ X t ω i = wall) ∨
      ∃ k, w.lower i = some k ∧ X t ω i = Y t ω k
  upper_support : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂((equation i).upperPush ω).measure.restrict (Iic (r ω)),
    (physicalUpper w isLower i = true ∧ X t ω i = wall) ∨
      ∃ k, w.upper i = some k ∧ X t ω i = Y t ω k

/-- A supplied pair with one regular reflecting primal endpoint. Only its
original equations strictly before the genuine lower death are used. -/
structure SuppliedOneWallPredeathSystem {Ω ι : Type*} {n : ℕ}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (I : Set ℝ) (w : InterlacingWallIndices ι (Fin (n+1)))
    (isLower : Bool) (wall : ℝ) (x : ι → ℝ) (y : Ω → Fin (n+1) → ℝ) where
  upper : ℝ≥0 → Ω → ι → ℝ
  lower : ℝ≥0 → Ω → Fin (n+1) → ℝ
  lifetime : Ω → WithTop ℝ≥0
  lifetime_isStoppingTime : IsStoppingTime ℱ lifetime
  upper_initial : ∀ᵐ ω ∂P, ∀ i, upper 0 ω i = x i
  lower_initial : lower 0 =ᵐ[P] y
  lower_adapted : StronglyAdapted ℱ lower
  lower_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    (∀ i, lower t ω i ∈ I) ∧ StrictMono (lower t ω) ∧ ContinuousAt (fun s => lower s ω) t
  upper_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    ∀ i, upper t ω i ∈ insert wall I
  ranked_incidence : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    (∀ i k, w.lower i = some k → lower t ω k ≤ upper t ω i) ∧
    (∀ i k, w.upper i = some k → upper t ω i ≤ lower t ω k)
  lower_death : ∀ᵐ ω ∂P, ∀ d : ℝ≥0, lifetime ω = (d : WithTop ℝ≥0) →
    0 < d ∧ IsLowerDeathTrace I (fun t => lower t ω) d
  lower_prefix : ∀ (T : ℝ≥0) (r : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    ∃ U : ∀ i, UnreflectedPrefixEquation P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i))
      (hind (.inr i)) (fun z => Real.sqrt (2*a z)) (fun z => deriv a z-b z) r,
      ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (U i).path t ω = lower t ω i
  upper_prefix : ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    Nonempty (SuppliedOneWallRankedReflectedPrefix P (fun i => B (.inl i)) (fun i => hB (.inl i))
      ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i)) (fun z => Real.sqrt (2*a z))
      b w isLower wall upper lower r)

namespace SuppliedOneWallPredeathSystem

variable {Ω ι : Type*} {n : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {isLower : Bool} {wall : ℝ} {x : ι → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (S : SuppliedOneWallPredeathSystem P B hB ℱ hBa hind a b I w isLower wall x y)

/-- Literal observation of the upper and lower coordinates. -/
def observation (t : ℝ≥0) (ω : Ω) : (ι → ℝ) × (Fin (n+1) → ℝ) :=
  (S.upper t ω,S.lower t ω)

theorem ae_lifetime_pos : ∀ᵐ ω ∂P, 0 < S.lifetime ω := by
  filter_upwards [S.lower_death] with ω h
  by_contra! h'
  have he : S.lifetime ω = (0 : WithTop ℝ≥0) := le_antisymm h' bot_le
  exact (lt_irrefl (0 : ℝ≥0)) ((h 0 he).1)

end SuppliedOneWallPredeathSystem

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {isLower : Bool} {wall : ℝ} {x : ι → ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (S : SuppliedOneWallPredeathSystem P B hB ℱ hBa hind a b I w isLower wall x (fun _ => y))
  (F : ∀ j, ScalarInteriorFamily P (B (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
    a (fun r => deriv a r-b r) (E j))
  (C : StageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) F w isLower wall x)

local notation "δ" => C.delta
local notation "A" => C.charts
local notation "J" => C.prefixes
local notation "τ" => lifetime F w δ A J
local notation "κ" => clock F w δ A J
local notation "τY" => fun j => DualInterlacingClock.stageClock F (δ j) j
local notation "Xref" => path F w δ A J
local notation "Yref" => DualInterlacingClock.path F
local notation "pL" => physicalLower w isLower
local notation "pU" => physicalUpper w isLower

set_option maxHeartbeats 2500000 in
/-- The actual regular upper prefixes determine the surviving supplied pair
once the literal lower lifetime and lower stages agree on the same basis. -/
theorem suppliedOneWall_predeathAgreement_of_lowerStages
    (hlife : S.lifetime =ᵐ[P] DualInterlacingClock.lifetime F δ)
    (hLower : ∀ j, ∀ᵐ ω ∂P, (τY j ω : WithTop ℝ≥0) < S.lifetime ω ∧
      ∀ t ≤ τY j ω, S.lower t ω = DualInterlacingClock.raw F j t ω)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|) :
    S.lifetime =ᵐ[P] τ ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      S.observation t ω = (Xref t ω,Yref t ω) := by
  refine ⟨hlife.trans C.lifetime_eq.symm,?_⟩
  have hStage (j : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, S.observation t ω = (Xref t ω,Yref t ω) := by
    have hCut : IsStoppingTime ℱ (fun ω => (τY j ω : WithTop ℝ≥0)) :=
      DualInterlacingClock.stageClock_isStoppingTime F (δ j) j
    obtain ⟨U⟩ := S.upper_prefix (τY j) hCut
      ⟨scalarInteriorHorizon j,DualInterlacingClock.stageClock_le_horizon F (δ j) j⟩
      ((hLower j).mono fun _ he => he.1)
    let V := fun t ω i => (U.equation i).path t ω
    let d := C.suppliedUpperClock j V
    have hd (ω : Ω) : d ω ≤ τY j ω := C.suppliedUpperClock_le_stageClock j V ω
    have hInit : ∀ i, (U.equation i).path 0 =ᵐ[P] fun _ => x i := by
      intro i
      filter_upwards [U.path_eq,S.upper_initial] with ω hp h
      exact (hp 0 bot_le i).trans (h i)
    have hRank : ∀ᵐ ω ∂P, ∀ t ≤ d ω,
        (∀ i k, w.lower i = some k → DualInterlacingClock.raw F j t ω k ≤ V t ω i) ∧
        (∀ i k, w.upper i = some k → V t ω i ≤ DualInterlacingClock.raw F j t ω k) ∧
        (∀ i, pL i = true → wall ≤ V t ω i) ∧
        (∀ i, pU i = true → V t ω i ≤ wall) := by
      filter_upwards [U.path_eq,hLower j,S.ranked_incidence,S.upper_live] with ω hp hY hi hPhys t ht
      have htY := ht.trans (hd ω)
      have hl := (WithTop.coe_le_coe.mpr htY).trans_lt hY.1
      have hPath (i : ι) : V t ω i = S.upper t ω i := hp t htY i
      have hSide (i : ι) := hPhys t hl i
      refine ⟨fun i k hk => ?_,fun i k hk => ?_,fun i hs => ?_,fun i hs => ?_⟩
      · rw [hPath,← hY.2 t htY]
        exact (hi t hl).1 i k hk
      · rw [hPath,← hY.2 t htY]
        exact (hi t hl).2 i k hk
      · rw [hPath]
        rcases mem_insert_iff.mp (hSide i) with he | he
        · exact he.ge
        · have h := C.charts.wall_side _ he
          have hs' := (Bool.and_eq_true_iff.mp hs).1
          simp only [hs',ite_true] at h
          exact h.le
      · rw [hPath]
        rcases mem_insert_iff.mp (hSide i) with he | he
        · exact he.le
        · have h := C.charts.wall_side _ he
          have hs' := Bool.eq_false_of_ne_true (Bool.not_eq.mp (Bool.and_eq_true_iff.mp hs).1)
          simp only [hs',Bool.false_eq_true,ite_false] at h
          exact h.le
    have hL (i : ι) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U.equation i).lowerPush ω).measure.restrict (Iic (d ω)),
        (pL i = true ∧ V t ω i = wall) ∨
          ∃ k, w.lower i = some k ∧ V t ω i = DualInterlacingClock.raw F j t ω k := by
      filter_upwards [U.lower_support i,U.path_eq,hLower j] with ω hc hp hY
      have hc' := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hd ω)) hc
      filter_upwards [hc',ae_restrict_mem measurableSet_Iic] with t h htd
      have htY := htd.trans (hd ω)
      rcases h with ⟨hm,he⟩ | ⟨k,hk,he⟩
      · exact Or.inl ⟨hm,(hp t htY i).trans he⟩
      · exact Or.inr ⟨k,hk,(hp t htY i).trans (he.trans (congrFun (hY.2 t htY) k))⟩
    have hU (i : ι) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U.equation i).upperPush ω).measure.restrict (Iic (d ω)),
        (pU i = true ∧ V t ω i = wall) ∨
          ∃ k, w.upper i = some k ∧ V t ω i = DualInterlacingClock.raw F j t ω k := by
      filter_upwards [U.upper_support i,U.path_eq,hLower j] with ω hc hp hY
      have hc' := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hd ω)) hc
      filter_upwards [hc',ae_restrict_mem measurableSet_Iic] with t h htd
      have htY := htd.trans (hd ω)
      rcases h with ⟨hm,he⟩ | ⟨k,hk,he⟩
      · exact Or.inl ⟨hm,(hp t htY i).trans he⟩
      · exact Or.inr ⟨k,hk,(hp t htY i).trans (he.trans (congrFun (hY.2 t htY) k))⟩
    have hComp := C.supplied_ranked_prefix_agreement U.equation R D L hb hρ hnoise j
      (fun _ => Eventually.of_forall hd) hInit hRank hL hU
    filter_upwards [hComp,C.patch,U.path_eq,hLower j,
      DualInterlacingClock.path_eq_raw_on_common_prefix F] with ω hc hp hU hY hRaw t ht
    have htd := ht.trans_eq hc.1
    have htY := htd.trans (hd ω)
    exact Prod.ext (funext fun i =>
      (hU t htY i).symm.trans ((hc.2 t htd i).1.symm.trans (hp j t ht i).1))
      ((hY.2 t htY).trans (hRaw j t (htY.trans
        (DualInterlacingClock.stageClock_le_physical F (δ j) j ω))).symm)
  filter_upwards [ae_all_iff.mpr hStage] with ω hs t ht
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w δ A J ω t).mp ht
  exact hs j t hj.le

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
