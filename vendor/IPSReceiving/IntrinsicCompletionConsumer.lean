import ExactSolIPS.Model
import InterlacingDiffusions.Stochastic.CompletionBrownian

/-! An ambient completion and a null augmentation preserve the actual
intrinsic martingale law and the original localizing sequence. -/

open MeasureTheory InterlacingDiffusions.Stochastic
open scoped NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {F : Filtration ℝ≥0 mΩ}

def completionForget (μ : Measure Ω) (ω : NullMeasurableSpace Ω μ) : Ω := ω

/-- The original and completed measures agree on every original event. -/
theorem measurePreserving_completion_id :
    @MeasurePreserving (NullMeasurableSpace Ω μ) Ω inferInstance mΩ
      (completionForget μ) μ.completion μ := by
  have hm : @Measurable (NullMeasurableSpace Ω μ) Ω inferInstance mΩ (completionForget μ) :=
    fun _ hs => hs.nullMeasurableSet
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  rfl

theorem setIntegral_completion_of_measurableSet (U : Set Ω) (hU : MeasurableSet U)
    (f : Ω → ℝ) (hf : AEStronglyMeasurable f μ) :
    (∫ ω : NullMeasurableSpace Ω μ in U, f ω ∂μ.completion) = ∫ ω in U, f ω ∂μ := by
  have h := measurePreserving_completion_id (μ := μ)
  rw [← integral_indicator hU.nullMeasurableSet, ← integral_indicator hU]
  have hm : AEStronglyMeasurable (U.indicator f) (Measure.map (completionForget μ) μ.completion) :=
    h.map_eq.symm ▸ hf.indicator hU
  have he := (integral_map h.measurable.aemeasurable hm).symm
  rw [h.map_eq] at he
  exact he

/-- Both completions use the original measure and hence preserve original
martingales on the same sample trajectories and at every time. -/
theorem martingale_completedNullAugmentation [IsProbabilityMeasure μ]
    {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X F μ) :
    Martingale (fun t (ω : NullMeasurableSpace Ω μ) => X t ω)
      (nullAugmentedFiltration (completionFiltration F μ) μ.completion) μ.completion := by
  let Fc := completionFiltration F μ
  let G := nullAugmentedFiltration Fc μ.completion
  let : IsProbabilityMeasure μ.completion := completion_probability μ
  have hGa : StronglyAdapted G X := stronglyAdapted_nullAugmentedFiltration Fc μ.completion X hX.1
  have hGi (t : ℝ≥0) : Integrable (X t) μ.completion :=
    (measurePreserving_completion_id (μ := μ)).integrable_comp_of_integrable (hX.integrable t)
  refine ⟨hGa, fun s t hst => ?_⟩
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (G.le s) (hGi t)
    (fun _ _ _ => (hGi s).integrableOn) _ (hGa s).aestronglyMeasurable
  intro U hU _
  obtain ⟨V,hV,he⟩ := hU
  rw [setIntegral_congr_set he, setIntegral_congr_set he]
  calc
    _ = ∫ ω in V, X s ω ∂μ := setIntegral_completion_of_measurableSet (μ := μ) V
      (F.le s V hV) _ (hX.integrable s).aestronglyMeasurable
    _ = ∫ ω in V, X t ω ∂μ := hX.setIntegral_eq hst hV
    _ = _ := (setIntegral_completion_of_measurableSet (μ := μ) V
      (F.le s V hV) _ (hX.integrable t).aestronglyMeasurable).symm

/-- Localizers are preserved literally by completion, so even the full
intrinsic local-martingale hypothesis transports without a new stopping rule. -/
theorem localMartingale_completedNullAugmentation [IsProbabilityMeasure μ]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsLocalMartingale μ F X) :
    IsLocalMartingale μ.completion
      (nullAugmentedFiltration (completionFiltration F μ) μ.completion)
      (fun t (ω : NullMeasurableSpace Ω μ) => X t ω) := by
  obtain ⟨τ,hτ,hC,hM⟩ := hX
  refine ⟨τ,fun n t => ?_, hC,fun n => martingale_completedNullAugmentation (hM n)⟩
  exact le_nullAugmentedFiltration (completionFiltration F μ) μ.completion t _ (hτ n t)

#print axioms martingale_completedNullAugmentation
#print axioms localMartingale_completedNullAugmentation

end ExactSolIPS
