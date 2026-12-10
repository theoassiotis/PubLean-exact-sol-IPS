module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Bounded earlier tests under a terminal martingale density and the
corresponding finite-horizon transport of real martingales. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- On an earlier event, a bounded test measurable at the earlier time
can be integrated against the earlier martingale weight directly. -/
theorem setIntegral_terminalDensity_eq_weight_at_time
    (hW : Martingale W ℱ P) {s T : ℝ≥0} (hsT : s ≤ T)
    (hWT : 0 ≤ᵐ[P] W T) {f : Ω → ℝ} (hf : StronglyMeasurable[ℱ s] f)
    {C : ℝ} (hC : ∀ᵐ ω ∂P, ‖f ω‖ ≤ C)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, f ω ∂P.withDensity (fun ω => ENNReal.ofReal (W T ω))) =
      ∫ ω in A, W s ω * f ω ∂P := by
  have hAm : MeasurableSet A := ℱ.le s A hA
  have hWTm : Measurable (W T) := ((hW.stronglyMeasurable T).mono (ℱ.le T)).measurable
  have hProd : Integrable (W T * f) P :=
    (hW.integrable T).mul_bdd ((hf.mono (ℱ.le s)).aestronglyMeasurable) hC
  have hCE := condExp_mul_of_stronglyMeasurable_right hf hProd (hW.integrable T)
  have hEq : P[W T * f | ℱ s] =ᵐ[P] W s * f :=
    hCE.trans ((hW.condExp_ae_eq hsT).mul EventuallyEq.rfl)
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (hWTm.ennreal_ofReal.aemeasurable : AEMeasurable _ (P.restrict A))
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f hAm]
  calc
    _ = ∫ ω in A, (W T * f) ω ∂P := by
      apply setIntegral_congr_ae hAm
      filter_upwards [hWT] with ω hω _
      rw [ENNReal.toReal_ofReal hω]
      rfl
    _ = ∫ ω in A, P[W T * f | ℱ s] ω ∂P :=
      (setIntegral_condExp (ℱ.le s) hProd hA).symm
    _ = _ := setIntegral_congr_ae hAm (hEq.mono fun _ h _ => h)

/-- The terminal law is a probability when the nonnegative martingale
weight has mean one at time zero. -/
theorem isProbabilityMeasure_terminalMartingaleDensity
    (hW : Martingale W ℱ P) (T : ℝ≥0) (hWT : 0 ≤ᵐ[P] W T)
    (hW₀ : (∫ ω, W 0 ω ∂P) = 1) :
    IsProbabilityMeasure (P.withDensity (fun ω => ENNReal.ofReal (W T ω))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hW.integrable T) hWT]
  have hMean := hW.setIntegral_eq (show (0 : ℝ≥0) ≤ T from zero_le)
    (s := univ) MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ,hW₀] at hMean
  rw [← hMean,ENNReal.ofReal_one]

/-- Earlier-event integral identities for the weighted observable through
the density horizon suffice for the bounded observable to be a martingale
under the terminal change of measure. -/
theorem martingale_clamp_of_terminalDensity_of_setIntegral_eq
    (hW : Martingale W ℱ P) (T : ℝ≥0) (hWT : 0 ≤ᵐ[P] W T)
    (U : ℝ≥0 → Ω → ℝ) (hU : StronglyAdapted ℱ U)
    (hWU : ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      (∫ ω in A, W s ω * U s ω ∂P) = ∫ ω in A, W t ω * U t ω ∂P)
    (C : ℝ) (hC : ∀ t ≤ T, ∀ᵐ ω ∂P, ‖U t ω‖ ≤ C) :
    Martingale (fun t => U (min t T)) ℱ
      (P.withDensity (fun ω => ENNReal.ofReal (W T ω))) := by
  let Q := P.withDensity (fun ω => ENNReal.ofReal (W T ω))
  have hQabs : Q ≪ P := withDensity_absolutelyContinuous _ _
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal (hW.integrable T) hWT]
    exact ENNReal.ofReal_ne_top)
  let V (t : ℝ≥0) := U (min t T)
  have hV : StronglyAdapted ℱ V := fun t =>
    (hU (min t T)).mono (ℱ.mono (min_le_left _ _))
  have hVI (t : ℝ≥0) : Integrable (V t) Q :=
    Integrable.of_bound ((hV t).mono (ℱ.le t)).aestronglyMeasurable C
      (hQabs.ae_le (hC (min t T) (min_le_right _ _)))
  have hEarlier {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
      (∫ ω in A, V t ω ∂Q) = ∫ ω in A, V s ω ∂Q := by
    by_cases hsT : s ≤ T
    · have hs : s ≤ min t T := le_min hst hsT
      have hA' := ℱ.mono hs A hA
      change (∫ ω in A, U (min t T) ω ∂Q) = ∫ ω in A, U (min s T) ω ∂Q
      rw [min_eq_left hsT]
      calc
        _ = ∫ ω in A, W (min t T) ω * U (min t T) ω ∂P :=
          setIntegral_terminalDensity_eq_weight_at_time hW (min_le_right _ _) hWT
            (hU _) (hC _ (min_le_right _ _)) hA'
        _ = ∫ ω in A, W s ω * U s ω ∂P := (hWU _ _ hs (min_le_right _ _) _ hA).symm
        _ = _ := (setIntegral_terminalDensity_eq_weight_at_time hW hsT hWT (hU s) (hC s hsT) hA).symm
    · have hs := le_of_not_ge hsT
      change (∫ ω in A, U (min t T) ω ∂Q) = ∫ ω in A, U (min s T) ω ∂Q
      rw [min_eq_right (hs.trans hst),min_eq_right hs]
  refine ⟨hV,fun s t hst => ?_⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hVI t)
    (fun _ _ _ => (hVI s).integrableOn) (fun _ hA _ => (hEarlier hst hA).symm)
    (hV s).aestronglyMeasurable).symm

/-- If the weight and the weighted observable are martingales under the
original law, the bounded observable stopped at the deterministic
density horizon is a martingale under the terminal change of measure. -/
theorem martingale_clamp_of_terminalDensity
    (hW : Martingale W ℱ P) (T : ℝ≥0) (hWT : 0 ≤ᵐ[P] W T)
    (U : ℝ≥0 → Ω → ℝ) (hU : StronglyAdapted ℱ U)
    (hWU : Martingale (fun t => W t * U t) ℱ P)
    (C : ℝ) (hC : ∀ t ≤ T, ∀ᵐ ω ∂P, ‖U t ω‖ ≤ C) :
    Martingale (fun t => U (min t T)) ℱ
      (P.withDensity (fun ω => ENNReal.ofReal (W T ω))) :=
  martingale_clamp_of_terminalDensity_of_setIntegral_eq hW T hWT U hU
    (fun _ _ hst _ _ hA => hWU.setIntegral_eq hst hA) C hC

end InterlacingDiffusions.Stochastic
