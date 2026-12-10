module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalDoobFiniteHorizons
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalFibreProduct
public import InterlacingDiffusions.Stochastic.RandomInitialDualFiltration

/-! The two-wall random-start reference on the original product Brownian
basis, with its autonomous lower inputs and physical upper regulators. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option quotPrecheck false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology CompactlySupported
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
open ScalarStartLaw ScalarTwoRegularSiegmundFamily

variable {a b : ℝ → ℝ} {l u c : ℝ} {n : ℕ}

section FromStages

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Pj : Measure Ω} [IsProbabilityMeasure Pj]
  (C : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hC : ∀ i, IsBrownianReal (C i) Pj)
  (ℱj ℱl : Filtration ℝ≥0 mΩ)
  (hCa : ∀ i, StronglyAdapted ℱj (C i))
  (hInd : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => C i t ω-C i s ω) inferInstance) (ℱj s) Pj)
  (hLCa : ∀ i, StronglyAdapted ℱl (C (.inr i)))
  (hLInd : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => C (.inr i) t ω - C (.inr i) s ω) inferInstance) (ℱl s) Pj)
  (hLe : ℱl ≤ ℱj)
  (x : interiorStrictChamber (Ioo l u) (n+2)) (initialFibre : Ω → StrictUnequalInitialFibre x)
  {E : ScalarInteriorExhaustion (Ioo l u) c}
  (FL : ∀ i : Fin (n+1), RandomInitialInteriorFamily Pj (C (.inr i)) (hC (.inr i)) ℱl
    (hLCa i) (hLInd i) a (fun r => deriv a r-b r) E (fun ω => (initialFibre ω).val i))


local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "G" => (fun i => (FL i).enlargeFiltration (hBg := hCa (.inr i)) (hindG := hInd (.inr i)) hLe)
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)

variable (A : StageConstruction (XB := fun i => C (.inl i))
  (hXB := fun i => hC (.inl i)) (hXBa := fun i => hCa (.inl i))
  (hindX := fun i => hInd (.inl i)) (fun i => (FL i).enlargeFiltration (hBg := hCa (.inr i)) (hindG := hInd (.inr i)) hLe)
  (InterlacingWallIndices.unequal (n+1)) x.val)
  (K : ℝ≥0 → Kernel (twoRegularUnequalBlockLiveSet l u (n+1)) (twoRegularUnequalBlockLiveSet l u (n+1)))

local notation "τ" => RandomInitialDualClock.lifetime G
local notation "Z" => A.observation G w x.val

/-- Package the exact paths obtained from the original Brownian drivers
and autonomous lower stages. Its law input is the checked earlier-event
identity for those very paths. -/
def TwoRegularUnequalCouplingBasis.of_stageConstruction
    (hKilled : ∀ z₀ : Live, ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱj s] A →
      nnrealKilledCarrierMeasure (Pj.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (Pj.restrict A) z₀ Z τ s).bind (K (t-s))) :
    TwoRegularUnequalCouplingBasis Pj ℱj ℱl (fun i => C (.inl i)) a b l u x
      (fun ω => (initialFibre ω).val) K := by
  have hy (ω : Ω) : StrictMono (initialFibre ω).val := (initialFibre ω).strictMono
  have hCont := A.continuous_live G w x.val hy
  have hG := A.live_geometry G w x.val hy
  refine {
    observation := Z
    lowerPush := TwoRegularJointRandomStage.lowerPush G w x.val A.prefixes
    upperPush := TwoRegularJointRandomStage.upperPush G w x.val A.prefixes
    lifetime := τ
    lowerLifetime := RandomInitialDualClock.lifetime FL
    initial := A.observation_initial G w x.val
    adapted := A.observation_adapted G w x.val
    lower_adapted := RandomInitialDualClock.path_adapted FL
    lowerPush_adapted := (A.individual_pushes_adapted G w x.val).1
    upperPush_adapted := (A.individual_pushes_adapted G w x.val).2
    lifetime_isStoppingTime := RandomInitialDualClock.lifetime_isStoppingTime G
    lowerLifetime_isStoppingTime := RandomInitialDualClock.lifetime_isStoppingTime FL
    lifetime_eq_lower := ae_of_all _ fun ω => rfl
    lifetime_pos := ae_of_all _ (RandomInitialDualClock.lifetime_pos G hy)
    continuous_live := hCont.mono fun _ h t ht => (h t ht).1
    regulator_continuous_live := ?_
    live := ?_
    killed := hKilled
    reflected := ?_
  }
  · filter_upwards [hCont] with ω hP t ht
    exact ⟨fun s hs => (hP s ((WithTop.coe_le_coe.mpr (show s ≤ t from hs)).trans_lt ht)).2.1.continuousWithinAt,
      fun s hs => (hP s ((WithTop.coe_le_coe.mpr (show s ≤ t from hs)).trans_lt ht)).2.2.continuousWithinAt⟩
  · filter_upwards [hG] with ω hw t ht
    obtain ⟨hX,hY,hMono,hLower,hUpper⟩ := hw t ht
    exact ⟨InterlacingWallIndices.unequalInterlaces_of_incidence _ _ hLower hUpper,hMono,hX,hY⟩
  · intro Q _ hBQ _ hindQ hAC T hSurv
    exact ⟨A.reflectedContactHorizon G w x.val Q hBQ hindQ hAC T hSurv,rfl,rfl⟩

end FromStages

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
