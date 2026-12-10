module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedTransformedSystem
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedPredeathSystem

/-! Supplied already-transformed SDERs with a physical regular wall. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

/-- Actual data in the supplied transformed coupling. The lower coordinates lie in the strict interior chamber. The upper
equations hold on every bounded cap with their original physical and
adjacent moving reflector contacts. -/
structure SuppliedOneWallTransformedSystem {Ω ι : Type*} {n : ℕ}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (I : Set ℝ) (w : InterlacingWallIndices ι (Fin (n+1)))
    (isLower : Bool) (wall : ℝ) (x : ι → ℝ) where
  upper : ℝ≥0 → Ω → ι → ℝ
  lower : ℝ≥0 → Ω → interiorStrictChamber I (n+1)
  upper_initial : ∀ᵐ ω ∂P, ∀ i, upper 0 ω i = x i
  upper_adapted : StronglyAdapted ℱ upper
  lower_adapted : StronglyAdapted ℱ lower
  upper_continuous : ∀ᵐ ω ∂P, Continuous (fun t => upper t ω)
  lower_continuous : ∀ᵐ ω ∂P, Continuous (fun t => (lower t ω).val)
  upper_physical : ∀ᵐ ω ∂P, ∀ t i, upper t ω i ∈ insert wall I
  ranked_incidence : ∀ᵐ ω ∂P, ∀ t,
    (∀ i k, w.lower i = some k → (lower t ω).val k ≤ upper t ω i) ∧
    (∀ i k, w.upper i = some k → upper t ω i ≤ (lower t ω).val k)
  drivers_independent : iIndepFun (fun i ω t => B i t ω) P
  lower_independent_of_drivers : IndepFun (fun ω t => (lower t ω).val) (fun ω i t => B i t ω) P
  upper_prefix : ∀ T : ℝ≥0, Nonempty
    (SuppliedOneWallRankedReflectedPrefix P B hB ℱ hBa hind (fun v => Real.sqrt (2*a v)) b w isLower wall
      upper (fun t ω => (lower t ω).val) (fun _ => T))

namespace SuppliedOneWallTransformedSystem

variable {Ω ι : Type*} {n : ℕ} [Fintype ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices ι (Fin (n+1))} {isLower : Bool} {wall : ℝ} {x : ι → ℝ}
  (S : SuppliedOneWallTransformedSystem P B hB ℱ hBa hind a b I w isLower wall x)

/-- Literal supplied physical state. -/
def observation (t : ℝ≥0) (ω : Ω) : (ι → ℝ) × (Fin (n+1) → ℝ) :=
  (S.upper t ω,(S.lower t ω).val)

theorem lower_real_adapted : StronglyAdapted ℱ (fun t ω => (S.lower t ω).val) :=
  fun t => continuous_subtype_val.comp_stronglyMeasurable (S.lower_adapted t)

theorem observation_measurable (t : ℝ≥0) : Measurable (S.observation t) :=
  (((S.upper_adapted t).mono (ℱ.le t)).measurable).prodMk
    (((S.lower_real_adapted t).mono (ℱ.le t)).measurable)

theorem actual_geometry : ∀ᵐ ω ∂P, ∀ t,
    StrictMono (S.lower t ω).val ∧ (∀ k, (S.lower t ω).val k ∈ I) ∧
      (∀ i, S.upper t ω i ∈ insert wall I) ∧
    (∀ i k, w.lower i = some k → (S.lower t ω).val k ≤ S.upper t ω i) ∧
      (∀ i k, w.upper i = some k → S.upper t ω i ≤ (S.lower t ω).val k) := by
  filter_upwards [S.ranked_incidence,S.upper_physical] with ω ha hX t
  exact ⟨(S.lower t ω).property.1,(S.lower t ω).property.2,hX t,ha t⟩

end SuppliedOneWallTransformedSystem

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] [P.IsComplete] {n : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ}
  {D : ι → ℝ≥0 → Ω → ℝ} {hD : ∀ i, IsBrownianReal (D i) P}
  {hDa : ∀ i, StronglyAdapted ℱ (D i)}
  {hindD : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => D i t ω-D i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {isLower : Bool} {wall : ℝ} {x : ι → ℝ}

/-- Null augmentation retains the literal supplied positions, regulators and drivers. -/
def SuppliedOneWallTransformedSystem.nullAugmented (S : SuppliedOneWallTransformedSystem P D hD ℱ hDa hindD a b I w isLower wall x) :
    SuppliedOneWallTransformedSystem P D hD (nullAugmentedFiltration ℱ P)
      (fun i => stronglyAdapted_nullAugmentedFiltration ℱ P (D i) (hDa i))
      (fun i _ _ hst => nullAugmented_increment_indep (hindD := hindD) i hst) a b I w isLower wall x where
  upper := S.upper
  lower := S.lower
  upper_initial := S.upper_initial
  upper_adapted := fun t => (S.upper_adapted t).mono (le_nullAugmentedFiltration ℱ P t)
  lower_adapted := fun t => (S.lower_adapted t).mono (le_nullAugmentedFiltration ℱ P t)
  upper_continuous := S.upper_continuous
  lower_continuous := S.lower_continuous
  upper_physical := S.upper_physical
  ranked_incidence := S.ranked_incidence
  drivers_independent := S.drivers_independent
  lower_independent_of_drivers := S.lower_independent_of_drivers
  upper_prefix T := by
    obtain ⟨U⟩ := S.upper_prefix T
    exact ⟨{
      lower := U.lower
      upper := U.upper
      equation := fun i => (U.equation i).monotoneFiltrationLift (le_nullAugmentedFiltration ℱ P)
      path_eq := U.path_eq
      lower_support := U.lower_support
      upper_support := U.upper_support }⟩

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
