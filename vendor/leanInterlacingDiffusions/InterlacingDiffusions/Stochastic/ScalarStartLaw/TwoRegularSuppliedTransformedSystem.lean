module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointSupplied
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedTransformedSystem

/-! Supplied already-transformed SDERs with a physical regular wall. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

/-- Actual data in the supplied transformed coupling. The lower coordinates lie in the strict interior chamber. The upper
equations hold on every bounded cap with their original physical and
adjacent moving reflector contacts. -/
structure SuppliedTwoRegularTransformedSystem {Ω ι : Type*} {n : ℕ}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (l u : ℝ) (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → ℝ) where
  upper : ℝ≥0 → Ω → ι → ℝ
  lower : ℝ≥0 → Ω → interiorStrictChamber (Ioo l u) (n+1)
  upper_initial : ∀ᵐ ω ∂P, ∀ i, upper 0 ω i = x i
  upper_adapted : StronglyAdapted ℱ upper
  lower_adapted : StronglyAdapted ℱ lower
  upper_continuous : ∀ᵐ ω ∂P, Continuous (fun t => upper t ω)
  lower_continuous : ∀ᵐ ω ∂P, Continuous (fun t => (lower t ω).val)
  upper_physical : ∀ᵐ ω ∂P, ∀ t i, upper t ω i ∈ Icc l u
  ranked_incidence : ∀ᵐ ω ∂P, ∀ t,
    (∀ i k, w.lower i = some k → (lower t ω).val k ≤ upper t ω i) ∧
    (∀ i k, w.upper i = some k → upper t ω i ≤ (lower t ω).val k)
  drivers_independent : iIndepFun (fun i ω t => B i t ω) P
  lower_independent_of_drivers : IndepFun (fun ω t => (lower t ω).val) (fun ω i t => B i t ω) P
  upper_prefix : ∀ T : ℝ≥0, Nonempty
    (SuppliedTwoRegularRankedReflectedPrefix P B hB ℱ hBa hind (fun v => Real.sqrt (2*a v)) b w l u
      upper (fun t ω => (lower t ω).val) (fun _ => T))

namespace SuppliedTwoRegularTransformedSystem

variable {Ω ι : Type*} {n : ℕ} [Fintype ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {w : InterlacingWallIndices ι (Fin (n+1))} {x : ι → ℝ}
  (S : SuppliedTwoRegularTransformedSystem P B hB ℱ hBa hind a b l u w x)

/-- Literal supplied physical state. -/
def observation (t : ℝ≥0) (ω : Ω) : (ι → ℝ) × (Fin (n+1) → ℝ) :=
  (S.upper t ω,(S.lower t ω).val)

theorem lower_real_adapted : StronglyAdapted ℱ (fun t ω => (S.lower t ω).val) :=
  fun t => continuous_subtype_val.comp_stronglyMeasurable (S.lower_adapted t)

theorem observation_measurable (t : ℝ≥0) : Measurable (S.observation t) :=
  (((S.upper_adapted t).mono (ℱ.le t)).measurable).prodMk
    (((S.lower_real_adapted t).mono (ℱ.le t)).measurable)

theorem actual_geometry : ∀ᵐ ω ∂P, ∀ t,
    StrictMono (S.lower t ω).val ∧ (∀ k, (S.lower t ω).val k ∈ Ioo l u) ∧
      (∀ i, S.upper t ω i ∈ Icc l u) ∧
    (∀ i k, w.lower i = some k → (S.lower t ω).val k ≤ S.upper t ω i) ∧
      (∀ i k, w.upper i = some k → S.upper t ω i ≤ (S.lower t ω).val k) := by
  filter_upwards [S.ranked_incidence,S.upper_physical] with ω ha hX t
  exact ⟨(S.lower t ω).property.1,(S.lower t ω).property.2,hX t,ha t⟩

end SuppliedTwoRegularTransformedSystem

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
