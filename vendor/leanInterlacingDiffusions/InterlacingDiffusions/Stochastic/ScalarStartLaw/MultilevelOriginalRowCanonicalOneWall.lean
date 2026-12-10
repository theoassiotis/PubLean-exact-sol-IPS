module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelOriginalRowCanonicalData

/-! Push forward one actual globally live original row bundle to the
canonical one-wall SDER, preserving both individual original regulators. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon TwoRegularJointRandomStage

variable {Ω ι κ : Type*} [Fintype ι] [Fintype κ] [Preorder κ]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ} {w : InterlacingWallIndices ι κ}
  {X : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → κ → ℝ}
  {LP UP : ℝ≥0 → Ω → ι → ℝ}

/-- Original lower contact retains the designated one regular wall. -/
theorem multilevelOneRegular_lower_contact_gap (i : ι) (z : (ι → ℝ) × (κ → ℝ))
    (h : MultilevelRowContact (w.lower i) (if isLower then some wall else none) z.2 (z.1 i)) :
    oneWallLowerContactGap w isLower wall i z = 0 := by
  apply (oneWallLowerContactGap_zero_iff w isLower wall i z).mpr
  cases isLower <;> simpa [MultilevelRowContact,eq_comm] using h

/-- Original upper contact retains the designated one regular wall. -/
theorem multilevelOneRegular_upper_contact_gap (i : ι) (z : (ι → ℝ) × (κ → ℝ))
    (h : MultilevelRowContact (w.upper i) (if isLower then none else some wall) z.2 (z.1 i)) :
    oneWallUpperContactGap w isLower wall i z = 0 := by
  apply (oneWallUpperContactGap_zero_iff w isLower wall i z).mpr
  cases isLower <;> simpa [MultilevelRowContact,eq_comm] using h

/-- The pushforward of the actual continuous row/push/driver record has
the canonical original SDER. Every finite horizon uses its original prefix. -/
theorem hasCanonicalOneWallReflectedSDER_of_originalRow
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hCarrier : IsLocallyClosed (insert wall I))
    (hS : ∀ T : ℝ≥0, Nonempty (MultilevelOriginalRowPrefix P B hB ℱ hBa hind
      (fun z => Real.sqrt (2*a z)) b w (if isLower then some wall else none) (if isLower then none else some wall) X Y LP UP (fun _ => T)))
    (hX : StronglyAdapted ℱ X) (hY : StronglyAdapted ℱ Y)
    (hLP : StronglyAdapted ℱ LP) (hUP : StronglyAdapted ℱ UP)
    (hPhysical : ∀ᵐ ω ∂P, ∀ t i, X t ω i ∈ insert wall I)
    (F : Ω → C(ℝ≥0,ReflectedPathValues ι κ)) (hF : Measurable F)
    (hRead : ∀ᵐ ω ∂P, ∀ t, F ω t=reflectedPathValues (fun t ω => (X t ω,Y t ω)) LP UP B t ω) :
    letI : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
    HasCanonicalOneWallReflectedSDER (P.map F) a b I w isLower wall := by
  letI : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  let Z := fun t ω => (X t ω,Y t ω)
  have hZ : StronglyAdapted ℱ Z := fun t => (hX t).prodMk (hY t)
  let seg (n : ℕ) := restrict (E := ReflectedPathValues ι κ) n ∘ F
  have hseg (n : ℕ) : Measurable (seg n) := (measurable_restrict n).comp hF
  have hν (n : ℕ) : (P.map F).map (restrict n) = P.map (seg n) := Measure.map_map (measurable_restrict n) hF
  let C (n : ℕ) := (Classical.choice (hS (n : ℝ≥0))).toContactHorizon hLP hUP
    (oneWallLowerContactGap w isLower wall) (oneWallUpperContactGap w isLower wall)
    (fun i z h => multilevelOneRegular_lower_contact_gap i z h)
    (fun i z h => multilevelOneRegular_upper_contact_gap i z h)
  exact hasCanonicalOneWallReflectedSDER_of_horizons R w D hCarrier (P.map F) (fun _ => P) seg hseg hν
    Z LP UP B (fun n => hRead.mono fun ω hr t => hr t.val) hZ hLP hUP hBa
    (fun _ => hB) (fun _ => hind) C (fun _ => ⟨rfl,rfl⟩)
    (fun _ => hPhysical.mono fun ω hh t _ i => hh t i)

/-- Construct the actual measurable canonical bundle and its one-wall
original SDER law directly from globally live original coordinate prefixes. -/
theorem exists_canonicalOneWallReflectedSDER_of_originalRow
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hCarrier : IsLocallyClosed (insert wall I))
    (hS : ∀ T : ℝ≥0, Nonempty (MultilevelOriginalRowPrefix P B hB ℱ hBa hind
      (fun z => Real.sqrt (2*a z)) b w (if isLower then some wall else none) (if isLower then none else some wall) X Y LP UP (fun _ => T)))
    (hX : StronglyAdapted ℱ X) (hY : StronglyAdapted ℱ Y)
    (hLP : StronglyAdapted ℱ LP) (hUP : StronglyAdapted ℱ UP)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hLPc : ∀ᵐ ω ∂P, Continuous (fun t => LP t ω))
    (hUPc : ∀ᵐ ω ∂P, Continuous (fun t => UP t ω))
    (hPhysical : ∀ᵐ ω ∂P, ∀ t i, X t ω i ∈ insert wall I) :
    ∃ (F : Ω → C(ℝ≥0,ReflectedPathValues ι κ)) (hF : Measurable F),
      (∀ᵐ ω ∂P, ∀ t, F ω t=reflectedPathValues (fun t ω => (X t ω,Y t ω)) LP UP B t ω) ∧
      letI : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
      HasCanonicalOneWallReflectedSDER (P.map F) a b I w isLower wall := by
  obtain ⟨F,hF,hRead⟩ := exists_originalRow_continuous_bundle (hB := hB) (hBa := hBa)
    hX hY hLP hUP hXc hYc hLPc hUPc
  exact ⟨F,hF,hRead,hasCanonicalOneWallReflectedSDER_of_originalRow R D hCarrier hS hX hY hLP hUP hPhysical F hF hRead⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
