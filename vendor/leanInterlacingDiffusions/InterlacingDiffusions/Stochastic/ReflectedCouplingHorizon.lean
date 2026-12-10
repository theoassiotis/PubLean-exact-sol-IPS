module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedChangeMeasure

/-! The reflected equations of the physical upper row on a finite horizon.
The stochastic integrals, regulators, observation and genuine contacts
share the same probability space and filtration. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- A finite-horizon reflected coupling represented by compatible actual
compact equations. One chart covers the whole horizon almost surely. -/
structure ReflectedCouplingHorizon {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [Fintype κ] [LT κ]
    (Q : Measure Ω) [IsProbabilityMeasure Q] {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) Q) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) Q)
    (a b : ℝ → ℝ) (w : InterlacingWallIndices ι κ)
    (Z : ℝ≥0 → Ω → (ι → ℝ) × (κ → ℝ)) (T : ℝ≥0) where
  lowerPush : ℝ≥0 → Ω → ι → ℝ
  upperPush : ℝ≥0 → Ω → ι → ℝ
  lowerPush_adapted : StronglyAdapted ℱ lowerPush
  upperPush_adapted : StronglyAdapted ℱ upperPush
  cutoff : ℕ → Ω → ℝ≥0
  lo : ℕ → ι → Ω → C(ℝ≥0, ℝ)
  hi : ℕ → ι → Ω → C(ℝ≥0, ℝ)
  equation : ∀ j i, ReflectedPrefixEquation Q (B i) (hB i) ℱ (hBa i) (hind i)
    (fun r => Real.sqrt (2*a r)) b (lo j i) (hi j i) (cutoff j)
  covers : ∀ᵐ ω ∂Q, ∃ j, (∀ t ≤ T, t ≤ cutoff j ω) ∧ ∀ t ≤ T, ∀ i,
    (equation j i).path t ω = (Z t ω).1 i ∧
      (equation j i).lowerPush ω t = lowerPush t ω i ∧
      (equation j i).upperPush ω t = upperPush t ω i
  genuine_contacts : ∀ i, ∀ᵐ ω ∂Q, ∀ j,
    (∀ᵐ t ∂((equation j i).lowerPush ω).measure.restrict (Iic (cutoff j ω)),
      ∃ k, w.lower i = some k ∧ (Z t ω).1 i = (Z t ω).2 k) ∧
    (∀ᵐ t ∂((equation j i).upperPush ω).measure.restrict (Iic (cutoff j ω)),
      ∃ k, w.upper i = some k ∧ (Z t ω).1 i = (Z t ω).2 k)
  physical_equation : ∀ i, ∀ᵐ ω ∂Q, ∀ j t, t ≤ cutoff j ω →
    (equation j i).noise t ω = Real.sqrt (2*a ((Z t ω).1 i)) ∧
    (Z t ω).1 i - (Z 0 ω).1 i - (∫ r in Ioc (0 : ℝ) (t : ℝ), b ((Z r.toNNReal ω).1 i)) -
      (lowerPush t ω i - upperPush t ω i) =
        continuousLocalIto (hB i) ℱ (hBa i) (hind i) (equation j i).noise
          (equation j i).noise_adapted (equation j i).noise_continuous t ω

namespace RandomInitialTwoLevelCompactStage.InteriorStageConstruction

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c₀ : ℝ} {E : ScalarInteriorExhaustion I c₀}
  {y : Ω → Fin (n+1) → ℝ}
  {G : ∀ i : Fin (n+1), RandomInitialInteriorFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    a (fun r => deriv a r-b r) E (fun ω => y ω i)}
  {w : InterlacingWallIndices ι (Fin (n+1))} {x : ι → I}
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : InteriorStageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G w x)

set_option quotPrecheck false
local notation "F" => RandomInitialDualClock.prefixes G
local notation "S" => C.prefixes
local notation "κ" => clock F w x C.outer C.inner S
local notation "X" => path F w x C.outer S
local notation "Y" => RandomInitialDualClock.path G

/-- Repackage the original chart witnesses with the tilted drivers. -/
def reflectedCouplingHorizon
    (hBQ : ∀ i, IsBrownianReal (XB i) Q)
    (hindQ : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q)
    (hac : Q ≪ P) (T : ℝ≥0) (hy : ∀ ω, StrictMono (y ω))
    (hLive : ∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < RandomInitialDualClock.lifetime G ω) :
    ReflectedCouplingHorizon Q hBQ ℱ hXBa hindQ a b w (fun t ω => (X t ω,Y t ω)) T where
  lowerPush := lowerPush F w x C.outer S
  upperPush := upperPush F w x C.outer S
  lowerPush_adapted := C.lowerPush_adapted
  upperPush_adapted := C.upperPush_adapted
  cutoff := fun j ω => min T (κ j ω)
  lo := lower F w C.outer
  hi := upper F w C.outer
  equation := C.tiltedPrefixEquation hBQ hindQ hac T
  covers := by
    filter_upwards [C.ae_tilted_horizon_prefix hBQ hindQ hac T hLive] with ω h
    obtain ⟨j,hj,he⟩ := h
    exact ⟨j,fun t ht => le_min ht (ht.trans hj.le),he⟩
  genuine_contacts := C.tilted_regulator_contacts hBQ hindQ hac T hy
  physical_equation := fun i => by
    have he := C.tilted_original_equation_prefix hBQ hindQ hac T i
    simpa only [path_initial] using he

end RandomInitialTwoLevelCompactStage.InteriorStageConstruction
end InterlacingDiffusions.Stochastic
