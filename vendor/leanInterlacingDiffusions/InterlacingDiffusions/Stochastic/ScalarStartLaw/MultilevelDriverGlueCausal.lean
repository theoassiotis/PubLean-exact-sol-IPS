module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGlueContacts
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGluePrefixes
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRowOneRegular
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRowTwoRegular

/-! The original reflected array equations yield causal local position
and regulator readouts in all physical reflecting-endpoint cases. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open OneWallRegularTwoLevelStage TwoRegularJointStage

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
  (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
  {n : ℕ} {I : Set ℝ} (w : InterlacingWallIndices ι (Fin (n+1))) (ξ : Ω → ι → ℝ)
  (X LP UP : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ)
  (hξ : StronglyMeasurable[ℱ 0] ξ)
  (hXA : StronglyAdapted ℱ X) (hYA : StronglyAdapted ℱ Y)
  (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
  (hYC : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
  (hInit : X 0 =ᵐ[P] ξ)

include hξ hXA hYA hXC hYC hInit in
/-- Causal readout of an original adjacent row with no regular physical
wall, preserving the actual named pushes. -/
theorem original_reflected_row_readouts_nonregular
    {σ b : ℝ → ℝ} {c : ℝ} (E : ScalarInteriorExhaustion I c)
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    (hσ : ContinuousOn σ I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ z ∈ I, ∀ z' ∈ I, z ≠ z' → (σ z - σ z')^2 ≤ (K : ℝ) * ρ |z-z'|)
    (hXI : ∀ᵐ ω ∂P, ∀ t i, X t ω i ∈ I)
    (hYI : ∀ᵐ ω ∂P, ∀ t, StrictMono (Y t ω) ∧ ∀ i, Y t ω i ∈ I)
    (hEq : ∀ T : ℝ≥0, Nonempty (MultilevelOriginalRowPrefix P B hB ℱ hBa hind σ b w none none
      X Y LP UP (fun _ => T))) :
    HasOriginalReflectedRowReadouts P ξ B X LP UP Y := by
  intro T
  obtain ⟨U⟩ := hEq T
  obtain ⟨F,hF,he⟩ := suppliedRandomLiveReflectedRow_prefixDataFactor ℱ B hB hBa hind
    E w ξ hξ X Y hXA hYA hXC hYC L K hb hσ hρ hNoise hInit hXI hYI
    (MultilevelOriginalRowPrefix.allTime_ranked_incidence hEq) T U.toRanked
  refine ⟨F,hF,?_⟩
  filter_upwards [he,U.readout] with ω hω hU s
  rw [← hω s]
  funext i
  exact Prod.ext rfl (Prod.ext (hU s.val s.property i).2.1.symm (hU s.val s.property i).2.2.symm)

include hξ hXA hYA hXC hYC hInit in
/-- Causal readout retaining the physical regular wall in either
orientation and the actual named pushes. -/
theorem original_reflected_row_readouts_oneRegular
    {a b : ℝ → ℝ} {isLower : Bool} {wall : ℝ}
    (W : ScalarOneWallExhaustion I isLower wall) (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r → (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (hXI : ∀ᵐ ω ∂P, ∀ t i, X t ω i ∈ insert wall I)
    (hYI : ∀ᵐ ω ∂P, ∀ t, StrictMono (Y t ω) ∧ ∀ i, Y t ω i ∈ I)
    (hEq : ∀ T : ℝ≥0, Nonempty (MultilevelOriginalRowPrefix P B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b w (if isLower then some wall else none)
      (if isLower then none else some wall) X Y LP UP (fun _ => T))) :
    HasOriginalReflectedRowReadouts P ξ B X LP UP Y := by
  have hGeo : ∀ᵐ ω ∂P, ∀ t,
      StrictMono (Y t ω) ∧ (∀ k, Y t ω k ∈ I) ∧ (∀ i, X t ω i ∈ insert wall I) ∧
        (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
        (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k) := by
    filter_upwards [hXI,hYI,MultilevelOriginalRowPrefix.allTime_ranked_incidence hEq]
      with ω hx hy hi t
    exact ⟨(hy t).1,(hy t).2,hx t,hi t⟩
  intro T
  obtain ⟨U⟩ := hEq T
  obtain ⟨F,hF,he⟩ := suppliedOneRegularReflectedRow_prefixDataFactor ℱ B hB hBa hind
    W R D L hb hρ hNoise w ξ hξ X Y hXA hYA hXC hYC hInit hGeo T U.toOneWall
  refine ⟨F,hF,?_⟩
  filter_upwards [he,U.readout] with ω hω hU s
  rw [← hω s]
  funext i
  exact Prod.ext rfl (Prod.ext (hU s.val s.property i).2.1.symm (hU s.val s.property i).2.2.symm)

include hξ hXA hYA hXC hYC hInit in
/-- Causal readout retaining both physical regular endpoints and the
actual named pushes on the original basis. -/
theorem original_reflected_row_readouts_twoRegular
    {a b : ℝ → ℝ} {l u : ℝ} (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (hlu : l < u) (Dl : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Du : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (hXI : ∀ᵐ ω ∂P, ∀ t i, X t ω i ∈ Icc l u)
    (hYI : ∀ᵐ ω ∂P, ∀ t, StrictMono (Y t ω) ∧ ∀ i, Y t ω i ∈ Ioo l u)
    (hEq : ∀ T : ℝ≥0, Nonempty (MultilevelOriginalRowPrefix P B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b w (some l) (some u) X Y LP UP (fun _ => T))) :
    HasOriginalReflectedRowReadouts P ξ B X LP UP Y := by
  have hGeo : ∀ᵐ ω ∂P, ∀ t,
      StrictMono (Y t ω) ∧ (∀ k, Y t ω k ∈ Ioo l u) ∧ (∀ i, X t ω i ∈ Icc l u) ∧
        (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
        (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k) := by
    filter_upwards [hXI,hYI,MultilevelOriginalRowPrefix.allTime_ranked_incidence hEq]
      with ω hx hy hi t
    exact ⟨(hy t).1,(hy t).2,hx t,hi t⟩
  intro T
  obtain ⟨U⟩ := hEq T
  obtain ⟨F,hF,he⟩ := suppliedTwoRegularReflectedRow_prefixDataFactor ℱ B hB hBa hind
    R hlu Dl Du L hb w ξ hξ X Y hXA hYA hXC hYC hInit hGeo T U.toTwoWall
  refine ⟨F,hF,?_⟩
  filter_upwards [he,U.readout] with ω hω hU s
  rw [← hω s]
  funext i
  exact Prod.ext rfl (Prod.ext (hU s.val s.property i).2.1.symm (hU s.val s.property i).2.2.symm)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
