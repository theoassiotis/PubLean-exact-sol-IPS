module

public import InterlacingDiffusions.Analysis.BrownianEntranceLimit
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Adjoining a fixed Markov Gibbs link preserves the actual bounded-Borel
Dyson entrance limit. A common-space almost-sure observable limit then has the
actual mapped Gibbs entrance law, without any continuity assumption on the
link or observable. No coincident-start path construction is asserted here. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Every bounded Borel joint test converges after adjoining any fixed Markov
Gibbs link to the strict Dyson upper transition law. -/
theorem tendsto_integral_brownianGibbs_coalescence
    {α B : Type*} {l : Filter α} [MeasurableSpace B] {n : ℕ}
    (c : ℝ) (t : PositiveBrownianTime) (z : α → StrictY n)
    (hz : Tendsto (fun a => (z a).val) l (𝓝 (fun _ => c)))
    (Λ : Kernel (StrictY n) B) [IsMarkovKernel Λ]
    {f : StrictY n × B → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) :
    Tendsto (fun a => ∫ y, f y ∂(gaussianDyson n t.val (z a) ⊗ₘ Λ)) l
      (𝓝 (∫ y, f y ∂(translatedBrownianEntranceMeasure n c t ⊗ₘ Λ))) := by
  let g : StrictY n → ℝ := fun x => ∫ b, f (x,b) ∂Λ x
  have hgm : Measurable g := hf.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hgC (x : StrictY n) : |g x| ≤ C := by
    simpa only [g,Real.norm_eq_abs,probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := Λ x) (f := fun b => f (x,b)) (C := C)
        (Eventually.of_forall fun b => by simpa only [Real.norm_eq_abs] using hC (x,b))
  have hi (ν : Measure (StrictY n)) [IsProbabilityMeasure ν] : Integrable f (ν ⊗ₘ Λ) :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hC y)
  have he (ν : Measure (StrictY n)) [IsProbabilityMeasure ν] :
      (∫ y, f y ∂(ν ⊗ₘ Λ)) = ∫ x, g x ∂ν := Measure.integral_compProd (hi ν)
  rw [he (translatedBrownianEntranceMeasure n c t)]
  exact (tendsto_integral_gaussianDyson_coalescence c t z hz hgm hgC).congr'
    (Eventually.of_forall fun a => (he (gaussianDyson n t.val (z a))).symm)

/-- Abstract common-space transfer. Bounded Borel convergence of the genuine
laws and almost-sure convergence of a measurable observable identify its
actual limit law by bounded continuous tests and dominated convergence. -/
theorem hasLaw_map_of_boundedBorel_limit_of_ae_tendsto
    {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    [TopologicalSpace E] [MetrizableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : ℕ → Measure D) [∀ k, IsProbabilityMeasure (μ k)] (ν : Measure D) [IsProbabilityMeasure ν]
    (hconv : ∀ f : D → ℝ, Measurable f → ∀ C : ℝ, (∀ d, |f d| ≤ C) →
      Tendsto (fun k => ∫ d, f d ∂μ k) atTop (𝓝 (∫ d, f d ∂ν)))
    (φ : D → E) (hφ : Measurable φ) (X : Ω → E) (hX : Measurable X)
    (Y : ℕ → Ω → D) (hY : ∀ k, HasLaw (Y k) (μ k) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => φ (Y k ω)) atTop (𝓝 (X ω))) :
    HasLaw X (ν.map φ) P := by
  refine ⟨hX.aemeasurable,?_⟩
  let : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (ν.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hX.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map hφ.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have hDCT : Tendsto (fun k => ∫ ω, f (φ (Y k ω)) ∂P) atTop (𝓝 (∫ ω, f (X ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : Ω => ‖f‖)
    · intro k
      exact (f.continuous.measurable.comp_aemeasurable
        (hφ.comp_aemeasurable (hY k).aemeasurable)).aestronglyMeasurable
    · exact integrable_const _
    · intro _
      exact Eventually.of_forall fun ω => f.norm_coe_le_norm _
    · filter_upwards [hlim] with ω hω
      exact f.continuous.continuousAt.tendsto.comp hω
  have hfφ : Measurable (fun d => f (φ d)) := f.continuous.measurable.comp hφ
  have hL := hconv (fun d => f (φ d)) hfφ ‖f‖ (fun d => by
    simpa only [← Real.norm_eq_abs] using f.norm_coe_le_norm (φ d))
  have heq (k : ℕ) : (∫ d, f (φ d) ∂μ k) = ∫ ω, f (φ (Y k ω)) ∂P := by
    rw [← (hY k).map_eq,integral_map (hY k).aemeasurable hfφ.aestronglyMeasurable]
  exact tendsto_nhds_unique hDCT (hL.congr' (Eventually.of_forall heq))

/-- A same-basis observable limit of actual strict Gibbs samples has the
actual Gibbs entrance law. The fixed Markov link and measurable observation
may be discontinuous. -/
theorem hasLaw_brownianGibbsEntrance_of_approximation
    {Ω B E : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace E]
    [TopologicalSpace E] [MetrizableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (c : ℝ) (t : PositiveBrownianTime) (z : ℕ → StrictY n)
    (hz : Tendsto (fun k => (z k).val) atTop (𝓝 (fun _ => c)))
    (Λ : Kernel (StrictY n) B) [IsMarkovKernel Λ]
    (φ : StrictY n × B → E) (hφ : Measurable φ)
    (X : Ω → E) (hX : Measurable X) (Y : ℕ → Ω → StrictY n × B)
    (hY : ∀ k, HasLaw (Y k) (gaussianDyson n t.val (z k) ⊗ₘ Λ) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => φ (Y k ω)) atTop (𝓝 (X ω))) :
    HasLaw X ((translatedBrownianEntranceMeasure n c t ⊗ₘ Λ).map φ) P := by
  apply hasLaw_map_of_boundedBorel_limit_of_ae_tendsto P
    (fun k => gaussianDyson n t.val (z k) ⊗ₘ Λ) (translatedBrownianEntranceMeasure n c t ⊗ₘ Λ)
    _ φ hφ X hX Y hY hlim
  intro f hf C hC
  exact tendsto_integral_brownianGibbs_coalescence c t z hz Λ hf hC

end InterlacingDiffusions.Stochastic.ScalarStartLaw
