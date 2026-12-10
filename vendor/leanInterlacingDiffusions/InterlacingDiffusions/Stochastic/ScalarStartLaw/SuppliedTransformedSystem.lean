module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobPairLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ContinuousPathSupportTransport
public import InterlacingDiffusions.Stochastic.LocalItoChangeMeasure

/-! The supplied live upper reflected equation, coupled to a transformed
lower process specified by its state law. No transformed lower
stochastic differential equation is required. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic
open ScalarStartLaw

/-- Actual data in the supplied transformed coupling. The lower
coordinates are the typed original carrier observations and the upper
equation is the original reflected equation on every bounded cap. -/
structure SuppliedTransformedSystem {Ω ι : Type*} {n : ℕ}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (I : Set ℝ) (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → ℝ) where
  upper : ℝ≥0 → Ω → ι → ℝ
  lower : ℝ≥0 → Ω → interiorStrictChamber I (n+1)
  upper_initial : ∀ᵐ ω ∂P, ∀ i, upper 0 ω i = x i
  upper_adapted : StronglyAdapted ℱ upper
  lower_adapted : StronglyAdapted ℱ lower
  upper_continuous : ∀ᵐ ω ∂P, Continuous (fun t => upper t ω)
  lower_continuous : ∀ᵐ ω ∂P, Continuous (fun t => (lower t ω).val)
  ranked_incidence : ∀ᵐ ω ∂P, ∀ t,
    (∀ i k, w.lower i = some k → (lower t ω).val k ≤ upper t ω i) ∧
    (∀ i k, w.upper i = some k → upper t ω i ≤ (lower t ω).val k)
  drivers_independent : iIndepFun (fun i ω t => B i t ω) P
  lower_independent_of_drivers : IndepFun (fun ω t => (lower t ω).val) (fun ω i t => B i t ω) P
  upper_prefix : ∀ T : ℝ≥0, Nonempty
    (SuppliedRankedReflectedPrefix P B hB ℱ hBa hind (fun v => Real.sqrt (2*a v)) b w
      upper (fun t ω => (lower t ω).val) (fun _ => T))

namespace SuppliedTransformedSystem

variable {Ω ι : Type*} {n : ℕ} [Fintype ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices ι (Fin (n+1))} {x : ι → ℝ}
  (S : SuppliedTransformedSystem P B hB ℱ hBa hind a b I w x)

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
      (∀ i k, w.lower i = some k → (S.lower t ω).val k ≤ S.upper t ω i) ∧
      (∀ i k, w.upper i = some k → S.upper t ω i ≤ (S.lower t ω).val k) := by
  exact S.ranked_incidence.mono fun ω ha t =>
    ⟨(S.lower t ω).property.1,(S.lower t ω).property.2,ha t⟩

end SuppliedTransformedSystem

section NullAugmentation
open LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ 𝒢 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {hBa : StronglyAdapted ℱ B} {hBg : StronglyAdapted 𝒢 B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {hindg : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (𝒢 s) P}
  {σ b : ℝ → ℝ} {l u : Ω → C(ℝ≥0,ℝ)} {r : Ω → ℝ≥0}

/-- Lift the exact equation to a larger filtration retaining Brownian increments. -/
def ReflectedPrefixEquation.monotoneFiltrationLift
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u r) (hFG : ℱ ≤ 𝒢) :
    ReflectedPrefixEquation P B hB 𝒢 hBg hindg σ b l u r where
  path := S.path
  noise := S.noise
  drift := S.drift
  lowerPush := S.lowerPush
  upperPush := S.upperPush
  adapted := fun t => (S.adapted t).mono (hFG t)
  continuous_path := S.continuous_path
  continuous_lower := S.continuous_lower
  continuous_upper := S.continuous_upper
  lower_zero := S.lower_zero
  upper_zero := S.upper_zero
  regulator_adapted := fun t => (S.regulator_adapted t).mono (hFG t)
  lower_bound := S.lower_bound
  upper_bound := S.upper_bound
  lower_contact := S.lower_contact
  upper_contact := S.upper_contact
  noise_adapted := fun t => (S.noise_adapted t).mono (hFG t)
  noise_continuous := S.noise_continuous
  drift_adapted := fun t => (S.drift_adapted t).mono (hFG t)
  drift_continuous := S.drift_continuous
  drift_integrable := S.drift_integrable
  noise_prefix := S.noise_prefix
  drift_prefix := S.drift_prefix
  integral_equation := by
    have heq := continuousLocalIto_absolutelyContinuous_agreement_of_filtrations
      hB hB ℱ 𝒢 hBa hBg hind hindg (Measure.AbsolutelyContinuous.rfl)
      S.noise S.noise_adapted (fun t => (S.noise_adapted t).mono (hFG t)) S.noise_continuous
    filter_upwards [heq,S.integral_equation] with ω he hj t ht
    exact (hj t ht).trans (he t)

variable {ι : Type*} {n : ℕ} [P.IsComplete]
  {D : ι → ℝ≥0 → Ω → ℝ} {hD : ∀ i, IsBrownianReal (D i) P}
  {hDa : ∀ i, StronglyAdapted ℱ (D i)}
  {hindD : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => D i t ω - D i s ω) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices ι (Fin (n+1))} {x : ι → ℝ}

include hindD in
theorem nullAugmented_increment_indep
    (i : ι) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => D i t ω - D i s ω) inferInstance)
      (nullAugmentedFiltration ℱ P s) P :=
  indep_nullAugmentation_of_absolutelyContinuous Measure.AbsolutelyContinuous.rfl _ _ (hindD i s t hst)

/-- Null augmentation retains the literal supplied positions, regulators and drivers. -/
def SuppliedTransformedSystem.nullAugmented (S : SuppliedTransformedSystem P D hD ℱ hDa hindD a b I w x) :
    SuppliedTransformedSystem P D hD (nullAugmentedFiltration ℱ P)
      (fun i => stronglyAdapted_nullAugmentedFiltration ℱ P (D i) (hDa i))
      (fun i _ _ hst => nullAugmented_increment_indep (hindD := hindD) i hst) a b I w x where
  upper := S.upper
  lower := S.lower
  upper_initial := S.upper_initial
  upper_adapted := fun t => (S.upper_adapted t).mono (le_nullAugmentedFiltration ℱ P t)
  lower_adapted := fun t => (S.lower_adapted t).mono (le_nullAugmentedFiltration ℱ P t)
  upper_continuous := S.upper_continuous
  lower_continuous := S.lower_continuous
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
      lower_rank := U.lower_rank
      upper_rank := U.upper_rank }⟩

end NullAugmentation
end InterlacingDiffusions.Stochastic
