module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelOriginalRowCanonicalData
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel

/-! Physical support and moving-wall incidence on the same continuous
canonical record, obtained from the original closed prefixes. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ}
  {B : Fin (n+2) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {eL eU : Option ℝ}
  {X LP UP : ℝ≥0 → Ω → Fin (n+2) → ℝ} {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ}

/-- Countably many original closed prefixes cover all physical times. -/
theorem ae_originalRow_unequalInterlaces
    (hS : ∀ T : ℝ≥0, Nonempty (MultilevelOriginalRowPrefix P B hB ℱ hBa hind
      σ b (InterlacingWallIndices.unequal (n+1)) eL eU X Y LP UP (fun _ => T))) :
    ∀ᵐ ω ∂P, ∀ t, unequalInterlaces (X t ω) (Y t ω) := by
  have hAll := ae_all_iff.mpr (fun k : ℕ => (Classical.choice (hS (k : ℝ≥0))).incidence)
  filter_upwards [hAll] with ω h t
  obtain ⟨k,hk⟩ := exists_nat_ge t
  exact InterlacingWallIndices.unequalInterlaces_of_incidence _ _ (h k t hk).1 (h k t hk).2.1

variable {I : Set ℝ} {F : Ω → C(ℝ≥0,ReflectedPathValues (Fin (n+2)) (Fin (n+1)))}
  (hF : Measurable F)
  (hRead : ∀ᵐ ω ∂P, ∀ t, F ω t=reflectedPathValues
    (fun t ω => (X t ω,Y t ω)) LP UP B t ω)

include hF hRead in
/-- All-time lower interior support transfers through the actual bundle. -/
theorem ae_canonicalOriginalRow_lower_interior (hI : IsOpen I)
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ (interiorStrictChamber I (n+1) : Set _)) :
    ∀ᵐ f ∂P.map F, ∀ t, (f t).1.2 ∈ (interiorStrictChamber I (n+1) : Set _) := by
  have ho : IsOpen {v : ReflectedPathValues (Fin (n+2)) (Fin (n+1)) |
      v.1.2 ∈ (interiorStrictChamber I (n+1) : Set _)} :=
    (isOpen_interiorStrictChamber hI (n+1)).preimage (continuous_snd.comp continuous_fst)
  apply (ae_map_iff hF.aemeasurable
    (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem ho.isLocallyClosed)).mpr
  filter_upwards [hRead,hY] with ω hr hy t
  simpa only [hr t,reflectedPathValues] using hy t

include hF hRead in
/-- Initial upper chamber support transfers without changing the label. -/
theorem ae_canonicalOriginalRow_initial_interior (hI : IsOpen I)
    (hX : ∀ᵐ ω ∂P, X 0 ω ∈ (interiorStrictChamber I (n+2) : Set _)) :
    ∀ᵐ f ∂P.map F, (f 0).1.1 ∈ (interiorStrictChamber I (n+2) : Set _) := by
  apply (ae_map_iff hF.aemeasurable
    (((isOpen_interiorStrictChamber hI (n+2)).measurableSet).preimage
      (measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))))).mpr
  filter_upwards [hRead,hX] with ω hr hx
  change (F ω 0).1.1 ∈ (interiorStrictChamber I (n+2) : Set _)
  simpa only [hr 0,reflectedPathValues] using hx

include hF hRead in
/-- Actual moving-wall inequalities hold simultaneously on the canonical record. -/
theorem ae_canonicalOriginalRow_incidence
    (hXY : ∀ᵐ ω ∂P, ∀ t, unequalInterlaces (X t ω) (Y t ω)) :
    ∀ᵐ f ∂P.map F, ∀ t,
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).lower i=some k → (f t).1.2 k≤(f t).1.1 i) ∧
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).upper i=some k → (f t).1.1 i≤(f t).1.2 k) := by
  have hc : IsClosed {v : ReflectedPathValues (Fin (n+2)) (Fin (n+1)) |
      unequalInterlaces v.1.1 v.1.2} :=
    (isClosed_unequalInterlacing (n+1)).preimage continuous_fst
  have hm := OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hc.isLocallyClosed
  have he : ∀ᵐ f ∂P.map F, ∀ t, unequalInterlaces (f t).1.1 (f t).1.2 := by
    apply (ae_map_iff hF.aemeasurable hm).mpr
    filter_upwards [hRead,hXY] with ω hr hh t
    simpa only [hr t,reflectedPathValues] using hh t
  exact he.mono fun f hf t => InterlacingWallIndices.unequal_weak_incidence (hf t)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
