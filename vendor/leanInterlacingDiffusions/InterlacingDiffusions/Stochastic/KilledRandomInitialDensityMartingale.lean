module

public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltConsistency
public import InterlacingDiffusions.Stochastic.FiniteHorizonBayesMartingale

/-! The real finite-horizon density for the actual killed Doob law is
a martingale in the original filtration. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace InterlacingDiffusions

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {S : Set E}

/-- The real density of the actual finite-horizon random-start killed
Doob measure. The denominator is the observed initial value of (h). -/
def nnrealKilledRandomInitialDoobDensity (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (h : S → ℝ≥0∞) (η : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (({ω | (t : WithTop ℝ≥0) < τ ω} : Set Ω).indicator (fun ω =>
    ((η t)⁻¹ / h (liveCarrierPath z₀ Z 0 ω)) * h (liveCarrierPath z₀ Z t ω)) ω).toReal

omit [MeasurableSpace E] in
theorem nnrealKilledRandomInitialDoobDensity_nonneg
    (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (h : S → ℝ≥0∞) (η : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) :
    0 ≤ nnrealKilledRandomInitialDoobDensity z₀ Z τ h η t ω :=
  ENNReal.toReal_nonneg

omit [MeasurableSpace E] in
private theorem killedRandomInitialWeight_ne_top
    (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (h : S → ℝ≥0∞) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη : ∀ t, 0 < η t) (t : ℝ≥0) (ω : Ω) :
    ({ω | (t : WithTop ℝ≥0) < τ ω} : Set Ω).indicator (fun ω =>
      ((η t)⁻¹ / h (liveCarrierPath z₀ Z 0 ω)) * h (liveCarrierPath z₀ Z t ω)) ω ≠ ∞ := by
  by_cases hω : ω ∈ {ω | (t : WithTop ℝ≥0) < τ ω}
  · rw [indicator_of_mem hω, div_eq_mul_inv]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (hη t).ne')
        (ENNReal.inv_ne_top.mpr (hPosFin (liveCarrierPath z₀ Z 0 ω)).1.ne'))
      (hPosFin (liveCarrierPath z₀ Z t ω)).2.ne
  · rw [indicator_of_notMem hω]
    exact ENNReal.zero_ne_top

/-- The real density gives exactly the existing killed Doob measure. -/
theorem nnrealKilledRandomInitialDoobMeasure_eq_withDensity_real
    (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (h : S → ℝ≥0∞) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη : ∀ t, 0 < η t) (t : ℝ≥0) :
    nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η t =
      P.withDensity (fun ω => ENNReal.ofReal (nnrealKilledRandomInitialDoobDensity z₀ Z τ h η t ω)) := by
  unfold nnrealKilledRandomInitialDoobMeasure nnrealKilledRandomInitialDoobDensity
  apply congrArg (fun f => P.withDensity f)
  funext ω
  exact (ENNReal.ofReal_toReal (killedRandomInitialWeight_ne_top z₀ Z τ h hPosFin η hη t ω)).symm

/-- The actual killed conditional transitions and the all-time
eigenrelation give a true density martingale in the original filtration. -/
theorem nnrealKilledRandomInitialDoobDensity_martingale
    (P : Measure Ω) [IsProbabilityMeasure P] (z₀ : S)
    (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (hStop : IsStoppingTime ℱ τ)
    (hAdapt : ∀ u : ℝ≥0, Measurable[ℱ u] (liveCarrierPath z₀ Z u))
    (K : ℝ≥0 → Kernel S S)
    (h : S → ℝ≥0∞) (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1)
    (hη : ∀ t, 0 < η t ∧ η t < ∞) (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (heigen : ∀ d z, ∫⁻ z', h z' ∂K d z = η d * h z)
    (hTransition : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (K (t-s)))
    (hAlive : ∀ᵐ ω ∂P, 0 < τ ω) :
    let W := nnrealKilledRandomInitialDoobDensity z₀ Z τ h η
    Martingale W ℱ P ∧ W 0 =ᵐ[P] 1 ∧ ∀ t, IsProbabilityMeasure (P.withDensity (fun ω => ENNReal.ofReal (W t ω))) := by
  intro W
  let D (t : ℝ≥0) (ω : Ω) :=
    ({ω | (t : WithTop ℝ≥0) < τ ω} : Set Ω).indicator (fun ω =>
      ((η t)⁻¹ / h (liveCarrierPath z₀ Z 0 ω)) * h (liveCarrierPath z₀ Z t ω)) ω
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ℱ.le t _ (hStop.measurableSet_gt t)
  have hDm (t : ℝ≥0) : Measurable[ℱ t] (D t) := by
    have hZ₀ := (hAdapt 0).mono (ℱ.mono (show (0 : ℝ≥0) ≤ t from bot_le)) le_rfl
    exact ((measurable_const.div (hh.comp hZ₀)).mul (hh.comp (hAdapt t))).indicator
      (hStop.measurableSet_gt t)
  have hW (t : ℝ≥0) : StronglyMeasurable[ℱ t] (W t) := ((hDm t).ennreal_toReal).stronglyMeasurable
  have hD_eq (t : ℝ≥0) (ω : Ω) : ENNReal.ofReal (W t ω) = D t ω :=
    ENNReal.ofReal_toReal (killedRandomInitialWeight_ne_top z₀ Z τ h hPosFin η (fun u => (hη u).1) t ω)
  have hDensity (t : ℝ≥0) : nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η t =
      P.withDensity (fun ω => ENNReal.ofReal (W t ω)) :=
    nnrealKilledRandomInitialDoobMeasure_eq_withDensity_real P z₀ Z τ h hPosFin η (fun u => (hη u).1) t
  have hMass (t : ℝ≥0) : (∫⁻ ω, D t ω ∂P) = 1 := by
    have hEqual := nnrealKilledRandomInitialDoobMeasure_consistent P z₀ Z τ ℱ hτ hAdapt K h hh
      hPosFin η hη hηAdd heigen hTransition 0 t bot_le univ MeasurableSet.univ
    rw [nnrealKilledRandomInitialDoobMeasure_zero P z₀ Z τ h hPosFin η hη₀ hAlive,
      show P Set.univ = 1 from measure_univ] at hEqual
    change (P.withDensity (D t)) univ = 1 at hEqual
    simpa only [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] using hEqual
  have hI (t : ℝ≥0) : Integrable (W t) P :=
    integrable_toReal_of_lintegral_ne_top ((hDm t).mono (ℱ.le t) le_rfl).aemeasurable
      (by rw [hMass]; exact ENNReal.one_ne_top)
  have hMean (t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet A) :
      nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η t A = ENNReal.ofReal (∫ ω in A, W t ω ∂P) := by
    rw [hDensity, withDensity_apply _ hA,ofReal_integral_eq_lintegral_ofReal (hI t).integrableOn
      (ae_of_all _ (nnrealKilledRandomInitialDoobDensity_nonneg z₀ Z τ h η t))]
  refine ⟨⟨hW,fun s t hst => ?_⟩,?_,fun t => ⟨?_⟩⟩
  · symm
    apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hI t)
      (fun _ _ _ => (hI s).integrableOn) _ (hW s).aestronglyMeasurable
    intro A hA _
    have hm := ℱ.le s A hA
    have hEqual := nnrealKilledRandomInitialDoobMeasure_consistent P z₀ Z τ ℱ hτ hAdapt K h hh
      hPosFin η hη hηAdd heigen hTransition s t hst A hA
    rw [hMean t A hm,hMean s A hm] at hEqual
    have hN (u : ℝ≥0) : 0 ≤ ∫ ω in A, W u ω ∂P :=
      integral_nonneg (nnrealKilledRandomInitialDoobDensity_nonneg z₀ Z τ h η u)
    simpa only [ENNReal.toReal_ofReal (hN s),ENNReal.toReal_ofReal (hN t)] using
      congrArg ENNReal.toReal hEqual.symm
  · filter_upwards [hAlive] with ω hω
    have hmem : ω ∈ {ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < τ ω} := by
      simpa only [mem_ofPred_eq,WithTop.coe_zero] using hω
    simp only [W,nnrealKilledRandomInitialDoobDensity,indicator_of_mem hmem,NNReal.coe_zero,hη₀,inv_one,
      one_div,ENNReal.inv_mul_cancel (hPosFin (liveCarrierPath z₀ Z 0 ω)).1.ne'
        (hPosFin (liveCarrierPath z₀ Z 0 ω)).2.ne,ENNReal.toReal_one,Pi.one_apply]
  · rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    simpa only [hD_eq] using hMass t

end InterlacingDiffusions
