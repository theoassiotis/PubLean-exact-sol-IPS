module

public import InterlacingDiffusions.Kernel.ProcessDoobFuture
public import Mathlib.Probability.HasCondDistrib

/-! Convert bounded-test posterior laws to joint measure identities
with the literal observed history. -/

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions

set_option backward.isDefEq.respectTransparency false in
/-- A posterior given the sigma algebra of a measurable observation
gives its joint law with that observation. -/
theorem hasCondDistrib_of_indicator_condExp
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Ω → A) (hH : Measurable H) (Y : Ω → B) (hY : Measurable Y)
    (K : Kernel A B) [IsMarkovKernel K]
    (h : ∀ V : Set B, MeasurableSet V →
      μ[(fun ω => V.indicator (fun _ => (1 : ℝ)) (Y ω)) |
        MeasurableSpace.comap H inferInstance] =ᵐ[μ] fun ω => (K (H ω) V).toReal) :
    HasCondDistrib Y H K μ := by
  refine ⟨(hH.prodMk hY).aemeasurable,?_⟩
  have : IsProbabilityMeasure (μ.map H) :=
    (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).mpr inferInstance
  apply Measure.ext_prod
  intro U V hU hV
  let A₀ := H ⁻¹' U
  let f : Ω → ℝ := (Y ⁻¹' V).indicator (fun _ => 1)
  have hA₀ : MeasurableSet[MeasurableSpace.comap H inferInstance] A₀ := ⟨U,hU,rfl⟩
  have hVm : MeasurableSet (Y ⁻¹' V) := hY hV
  have hf : Integrable f μ := (integrable_const 1).indicator hVm
  have hTest : (fun ω => V.indicator (fun _ => (1 : ℝ)) (Y ω)) = f := rfl
  have hCond := h V hV
  rw [hTest] at hCond
  have hInt := setIntegral_condExp hH.comap_le hf hA₀
  have he : (∫ ω in A₀, f ω ∂μ) = ∫ ω in A₀, (K (H ω) V).toReal ∂μ :=
    hInt.symm.trans (integral_congr_ae (ae_restrict_of_ae hCond))
  rw [Measure.map_apply (hH.prodMk hY) (hU.prod hV), Set.mk_preimage_prod,
    Measure.compProd_apply_prod hU hV, setLIntegral_map hU (K.measurable_coe hV) hH]
  calc
    _ = ENNReal.ofReal (∫ ω in A₀, f ω ∂μ) := by
      rw [show f = (Y ⁻¹' V).indicator (1 : Ω → ℝ) from rfl, integral_indicator_one hVm, measureReal_restrict_apply hVm,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), inter_comm]
    _ = ENNReal.ofReal (∫ ω in A₀, (K (H ω) V).toReal ∂μ) := congrArg ENNReal.ofReal he
    _ = _ := by
      have hm : Measurable (fun ω => K (H ω) V) := (K.measurable_coe hV).comp hH
      have hBound (ω : Ω) : K (H ω) V ≤ 1 := prob_le_one
      have hfin : (∫⁻ ω in A₀, K (H ω) V ∂μ) ≠ ∞ := by
        apply ne_of_lt
        calc
          _ ≤ ∫⁻ _ in A₀, (1 : ℝ≥0∞) ∂μ := lintegral_mono hBound
          _ < ∞ := by rw [setLIntegral_one]; exact measure_lt_top _ _
      rw [integral_toReal hm.aemeasurable
        (Eventually.of_forall (fun _ => measure_lt_top _ _)),
        ENNReal.ofReal_toReal hfin]

/-- The bounded-test lower posterior on the natural filtration is the
conditional law given the actual row history, including every past time. -/
theorem hasCondDistrib_of_natural_posterior
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ≥0 → Ω → A) (hX : ∀ s, StronglyMeasurable (X s))
    (t : ℝ≥0) (Y : Ω → B) (hY : Measurable Y)
    (K : Kernel A B) [IsMarkovKernel K]
    (h : ∀ f : B → ℝ, Measurable f → ∀ C : ℝ≥0, (∀ b, ‖f b‖ ≤ (C : ℝ)) →
      μ[(fun ω => f (Y ω)) | Filtration.natural X hX t] =ᵐ[μ]
        fun ω => ∫ b, f b ∂K (X t ω)) :
    HasCondDistrib Y (fun ω (s : Iic t) => X s.val ω)
      (K.comap (fun p : Iic t → A => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) μ := by
  let H (ω : Ω) (s : Iic t) := X s.val ω
  have hH : Measurable H := Measurable.of_eval fun s => (hX s).measurable
  apply hasCondDistrib_of_indicator_condExp μ H hH Y hY
  intro V hV
  let f : B → ℝ := V.indicator (fun _ => 1)
  have hb (b : B) : ‖f b‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    by_cases he : b ∈ V <;> simp [f,he]
  have hP := h f (measurable_const.indicator hV) 1 hb
  rw [Filtration.natural_eq_comap] at hP
  filter_upwards [hP] with ω hω
  exact hω.trans (integral_indicator_one hV)

end InterlacingDiffusions
