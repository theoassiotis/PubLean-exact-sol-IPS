module

public import InfiniteDyson.FiniteDysonBackwardTerminal
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Compactly supported tests determine the finite-dimensional Gaussian
Vandermonde transition as a measure in the original filtration. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped NNReal ENNReal Topology ProbabilityTheory CompactlySupported

namespace InfiniteDyson

/-- A total map to the strict chamber, agreeing with the original row on
the common full-measure event of strict order. -/
def strictDysonState {n : ℕ} (y : Fin n → ℝ) : StrictY n := by
  classical
  exact if hy : y ∈ strictChamber n then ⟨y, hy⟩
    else ⟨fun i => (i.val : ℝ), fun i j hij => by
      change (i.val : ℝ) < j.val
      exact_mod_cast hij⟩

theorem strictDysonState_val {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ strictChamber n) :
    (strictDysonState y).val = y := by
  simp only [strictDysonState, dite_eq_left hy]

theorem measurable_strictDysonState (n : ℕ) : Measurable (@strictDysonState n) := by
  classical
  have hval : (Subtype.val : StrictY n → Fin n → ℝ) ∘ strictDysonState =
      (strictChamber n).piecewise id (fun _ i => (i.val : ℝ)) := by
    funext y
    by_cases hy : y ∈ strictChamber n
    · simp [strictDysonState, hy]
    · simp [strictDysonState, hy]
  change Measurable (fun y => (⟨(strictDysonState y).val, (strictDysonState y).property⟩ :
    StrictY n))
  apply Measurable.subtype_mk
  change Measurable ((Subtype.val : StrictY n → Fin n → ℝ) ∘ strictDysonState)
  rw [hval]
  exact measurable_id.piecewise (measurableSet_strictChamber n) measurable_const

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration Time m} {n : ℕ} {Y : Time → Ω → StrictY n}

/-- Conditional transition laws of the strict chamber process. Restricting
to every event in the past gives an ordinary equality of finite measures. -/
def HasGaussianDysonTransitions (P : Measure Ω) (ℱ : Filtration Time m)
    (Y : Time → Ω → StrictY n) : Prop :=
  ∀ s t : Time, s ≤ t → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
    (P.restrict A).map (Y t) = gaussianDyson n (t - s) ∘ₘ (P.restrict A).map (Y s)

private theorem integral_gaussianDyson_comp {μ : Measure (StrictY n)} [IsFiniteMeasure μ]
    (v : Time) {f : StrictY n → ℝ} (hf : Integrable f (gaussianDyson n v ∘ₘ μ)) :
    (∫ y, f y ∂(gaussianDyson n v ∘ₘ μ)) =
      ∫ x, ∫ y, f y ∂gaussianDyson n v x ∂μ := by
  have hp := (Measure.integrable_compProd_snd_iff hf.aestronglyMeasurable).mpr hf
  have hm : AEStronglyMeasurable f ((μ ⊗ₘ gaussianDyson n v).map Prod.snd) := by
    change AEStronglyMeasurable f (μ ⊗ₘ gaussianDyson n v).snd
    rw [Measure.snd_compProd]
    exact hf.aestronglyMeasurable
  calc
    _ = ∫ p, f p.2 ∂(μ ⊗ₘ gaussianDyson n v) := by
      rw [← Measure.snd_compProd, Measure.snd]
      exact integral_map measurable_snd.aemeasurable hm
    _ = _ := Measure.integral_compProd hp

/-- Compact continuous tests in the ambient space identify the actual
transition kernel for arbitrary past events. -/
theorem hasGaussianDysonTransitions_of_compact_tests (ha : Adapted ℱ Y)
    (h : ∀ (s t : Time), s < t → ∀ f : C_c((Fin n → ℝ), ℝ),
      P[(fun ω => f (Y t ω).val) | ℱ s] =ᵐ[P]
        fun ω => ∫ y, f y.val ∂gaussianDyson n (t - s) (Y s ω)) :
    HasGaussianDysonTransitions P ℱ Y := by
  intro s t hst A hA
  rcases eq_or_lt_of_le hst with rfl | hst'
  · simp [gaussianDyson_zero]
  let μ := P.restrict A
  let hs : Measurable (Y s) := (ha s).mono (ℱ.le s) le_rfl
  let ht : Measurable (Y t) := (ha t).mono (ℱ.le t) le_rfl
  let ι : StrictY n → Fin n → ℝ := Subtype.val
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe (measurableSet_strictChamber n)
  let νs := μ.map (Y s)
  let νt := μ.map (Y t)
  let K := gaussianDyson n (t - s)
  let ν := K ∘ₘ νs
  change νt = ν
  apply hι.map_injective
  have : IsFiniteMeasure νs := Measure.isFiniteMeasure_map μ (Y s)
  have : IsFiniteMeasure νt := Measure.isFiniteMeasure_map μ (Y t)
  have : IsMarkovKernel K := isMarkovKernel_gaussianDyson n (t - s)
  have : IsFiniteMeasure ν := by infer_instance
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hf : ∀ p, ‖f p‖ ≤ C := hC
  have hm : Measurable (fun y : StrictY n => f y.val) := f.continuous.measurable.comp hι.measurable
  have hi (η : Measure (StrictY n)) [IsFiniteMeasure η] :
      Integrable (fun y : StrictY n => f y.val) η :=
    (integrable_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall fun y => hf y.val)
  have hFt : Integrable (fun ω => f (Y t ω).val) P :=
    (integrable_const C).mono' (hm.comp ht).aestronglyMeasurable (Eventually.of_forall fun ω => hf _)
  have hKernel : Measurable (fun u : StrictY n => ∫ y, f y.val ∂K u) :=
    hm.stronglyMeasurable.integral_kernel.measurable
  have htest : Measurable (f : (Fin n → ℝ) → ℝ) := f.continuous.measurable
  have hpull (η : Measure (StrictY n)) : (∫ y, f y ∂η.map ι) = ∫ y, f y.val ∂η :=
    integral_map hι.measurable.aemeasurable htest.aestronglyMeasurable
  rw [hpull νt, hpull ν]
  rw [integral_gaussianDyson_comp (t - s) (hi ν)]
  rw [show (∫ y, f y.val ∂νt) = ∫ ω, f (Y t ω).val ∂μ from
      integral_map ht.aemeasurable hm.aestronglyMeasurable,
    show (∫ x, ∫ y, f y.val ∂K x ∂νs) = ∫ ω, ∫ y, f y.val ∂K (Y s ω) ∂μ from
      integral_map hs.aemeasurable hKernel.aestronglyMeasurable]
  exact (setIntegral_condExp (ℱ.le s) hFt hA).symm.trans
    (integral_congr_ae (ae_restrict_of_ae (h s t hst' f)))

end InfiniteDyson
