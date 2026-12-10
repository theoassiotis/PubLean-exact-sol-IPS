module

public import InterlacingDiffusions.Kernel.MarkovInitialMixtureInput
public import InterlacingDiffusions.Kernel.MarkovInitialLabel
public import InterlacingDiffusions.Kernel.ProcessDoobFuture
public import InterlacingDiffusions.Kernel.EarlierEventFiniteLaws

/-! Weighting a Markov path by a measurable function of its initial
observation changes only the initial distribution. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions

/-- A time-zero density changes the initial measure and preserves all
chronological transition laws. There is no boundedness premise on the
initial density. -/
theorem hasMarkovFiniteDimensionalLaws_withDensity_initial
    {Ω A : Type*} [MeasurableSpace Ω] [TopologicalSpace A] [MetrizableSpace A]
    [MeasurableSpace A] [BorelSpace A]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Z : ℝ≥0 → Ω → A)
    (hZ : ∀ t, StronglyMeasurable (Z t)) (M : MarkovTransitionFamily A)
    (hMarkov : HasNaturalMarkovProperty μ Z hZ M)
    (w : A → ℝ≥0∞) (hw : Measurable w) :
    HasMarkovFiniteDimensionalLaws (μ.withDensity (w ∘ Z 0)) Z ((μ.map (Z 0)).withDensity w) M := by
  let F := Filtration.natural Z hZ
  let d := w ∘ Z 0
  have hd : Measurable d := hw.comp (hZ 0).measurable
  refine hasMarkovFiniteDimensionalLaws_of_earlier_event (μ.withDensity d) _ M F Z
    (fun t => (Filtration.stronglyAdapted_natural hZ t).measurable) ?_ ?_
  · ext U hU
    rw [Measure.map_apply (hZ 0).measurable hU,withDensity_apply _ ((hZ 0).measurable hU),
      withDensity_apply _ hU,setLIntegral_map hU hw (hZ 0).measurable]
    rfl
  intro s t hst C hC
  let K := M.kernel s t
  have hCm : MeasurableSet C := F.le s _ hC
  have h0s := ((Filtration.stronglyAdapted_natural hZ 0).measurable).mono (F.mono (show 0 ≤ s from bot_le)) le_rfl
  have hRet := natural_markov_retained_joint_law μ M Z hZ hMarkov s t hst (Z 0) h0s C hC
  ext U hU
  let f (a : A × A) := w a.1 * U.indicator (fun _ => (1 : ℝ≥0∞)) a.2
  have hi : Measurable (U.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hU
  have hf : Measurable f := (hw.comp measurable_fst).mul (hi.comp measurable_snd)
  let read (p : (A × A) × A) := (p.1.1,p.2)
  have hr : Measurable read := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hPair (v : ℝ≥0) : Measurable (fun ω => (Z 0 ω,Z v ω)) :=
    (hZ 0).measurable.prodMk (hZ v).measurable
  have hEq := congrArg (fun m : Measure (A × A) => ∫⁻ z, f z ∂m) hRet
  change (∫⁻ z, f z ∂((μ.restrict C).map (fun ω => (Z 0 ω,Z t ω)))) =
      ∫⁻ z, f z ∂((((μ.restrict C).map (fun ω => (Z 0 ω,Z s ω))) ⊗ₘ
        K.comap (Prod.snd : A × A → A) measurable_snd).map read) at hEq
  rw [lintegral_map hf (hPair t),lintegral_map hf hr] at hEq
  change _ = ∫⁻ z, (f ∘ read) z ∂(((μ.restrict C).map (fun ω => (Z 0 ω,Z s ω))) ⊗ₘ
    K.comap (Prod.snd : A × A → A) measurable_snd) at hEq
  rw [Measure.lintegral_compProd (hf.comp hr)] at hEq
  simp only [Function.comp_apply] at hEq
  have hInner (p : A × A) :
      (∫⁻ z, f (read (p,z)) ∂(K.comap (Prod.snd : A × A → A)
        (@measurable_snd A A ‹MeasurableSpace A› ‹MeasurableSpace A›) p)) =
        w p.1 * K p.2 U := by
    change (∫⁻ z, w p.1 * U.indicator (fun _ => (1 : ℝ≥0∞)) z ∂K p.2) = _
    rw [lintegral_const_mul _ hi,lintegral_indicator hU]
    simp
  simp_rw [hInner] at hEq
  have hg : Measurable (fun p : A × A => w p.1 * K p.2 U) :=
    (hw.comp measurable_fst).mul ((K.measurable_coe hU).comp measurable_snd)
  rw [lintegral_map hg (hPair s)] at hEq
  have hKg : Measurable (fun ω => K (Z s ω) U) := (K.measurable_coe hU).comp (hZ s).measurable
  rw [Measure.map_apply (hZ t).measurable hU,
    Measure.restrict_apply ((hZ t).measurable hU),
    withDensity_apply _ (((hZ t).measurable hU).inter hCm),
    Measure.bind_apply hU (Kernel.aemeasurable _),
    lintegral_map (K.measurable_coe hU) (hZ s).measurable,
    restrict_withDensity hCm,
    lintegral_withDensity_eq_lintegral_mul _ hd hKg]
  have hInd : (fun ω => f (Z 0 ω,Z t ω)) = (Z t ⁻¹' U).indicator d := by
    funext ω
    by_cases hω : Z t ω ∈ U <;> simp [f,d,hω]
  rw [hInd,lintegral_indicator ((hZ t).measurable hU),Measure.restrict_restrict ((hZ t).measurable hU)] at hEq
  exact hEq

/-- Lift an absolutely continuous initial law through the actual
initial-point conditional path kernel. This is exactly the initial
Radon–Nikodym density on the original paths. -/
theorem condDistrib_initial_comp_eq_withDensity
    {Ω A : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace A] [MeasurableEq A]
    (μ : Measure Ω) [IsFiniteMeasure μ] (read : Ω → A) (hRead : Measurable read)
    (ν : Measure A) [IsFiniteMeasure ν] (hν : ν ≪ μ.map read) :
    condDistrib (id : Ω → Ω) read μ ∘ₘ ν =
      μ.withDensity (ν.rnDeriv (μ.map read) ∘ read) := by
  let R := condDistrib (id : Ω → Ω) read μ
  let w := ν.rnDeriv (μ.map read)
  have hw : Measurable w := Measure.measurable_rnDeriv _ _
  have hR : HasCondDistrib id read R μ :=
    ⟨(hRead.prodMk measurable_id).aemeasurable,
      (compProd_map_condDistrib hRead.aemeasurable measurable_id.aemeasurable).symm⟩
  have hSupport := hasCondDistrib_ae_initial_readout μ read hRead R hR
  have hRmap : R ∘ₘ (μ.map read) = μ :=
    (condDistrib_comp_map hRead.aemeasurable measurable_id.aemeasurable).trans Measure.map_id
  have hwν : (μ.map read).withDensity w = ν := Measure.withDensity_rnDeriv_eq _ _ hν
  change R ∘ₘ ν = μ.withDensity (w ∘ read)
  rw [← hwν]
  ext S hS
  rw [Measure.bind_apply hS R.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hw (R.measurable_coe hS),
    withDensity_apply _ hS,← lintegral_indicator hS]
  conv_rhs => rw [← hRmap,
    Measure.lintegral_bind R.aemeasurable ((hw.comp hRead).indicator hS).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hSupport] with a ha
  have hFun : S.indicator (w ∘ read) =ᵐ[R a]
      fun ω => w a * S.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    filter_upwards [ha] with ω hω
    by_cases h : ω ∈ S <;> simp [h,hω]
  rw [lintegral_congr_ae hFun,lintegral_const_mul _ (measurable_const.indicator hS),
    lintegral_indicator hS]
  simp

/-- Mix the genuine conditional path law over a new initial kernel.
For every initial law dominated by the actual mixed marginal, the
result has exactly the original transitions and the new initial law. -/
theorem hasMarkovFiniteDimensionalLaws_of_dominated_initial_link
    {X Ω A : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [MeasurableEq A]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Z : ℝ≥0 → Ω → A)
    (hZ : ∀ t, StronglyMeasurable (Z t)) (M : MarkovTransitionFamily A)
    (hMarkov : HasNaturalMarkovProperty μ Z hZ M)
    (ν : Measure X) (L : Kernel X A) [IsMarkovKernel L]
    (hDom : ∀ᵐ x ∂ν, L x ≪ μ.map (Z 0)) :
    ∀ᵐ x ∂ν, HasMarkovFiniteDimensionalLaws
      ((condDistrib (id : Ω → Ω) (Z 0) μ ∘ₖ L) x) Z (L x) M := by
  filter_upwards [hDom] with x hx
  rw [Kernel.comp_apply,condDistrib_initial_comp_eq_withDensity μ (Z 0) (hZ 0).measurable (L x) hx]
  have h := hasMarkovFiniteDimensionalLaws_withDensity_initial μ Z hZ M hMarkov
    ((L x).rnDeriv (μ.map (Z 0))) (Measure.measurable_rnDeriv _ _)
  rwa [Measure.withDensity_rnDeriv_eq _ _ hx] at h

/-- If the conditional initial states have a common sigma-finite
dominating measure, almost every conditional law is dominated by the
actual mixed marginal. This rules out the moving-Dirac exception. -/
theorem ae_kernel_absolutelyContinuous_mixture_of_dominated
    {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (ν : Measure X) [IsFiniteMeasure ν] (L : Kernel X A) [IsMarkovKernel L]
    (base : Measure A) [SigmaFinite base] (hDom : ∀ᵐ x ∂ν, L x ≪ base) :
    ∀ᵐ x ∂ν, L x ≪ L ∘ₘ ν := by
  let μ := L ∘ₘ ν
  have hac : μ ≪ base := by
    apply Measure.AbsolutelyContinuous.mk
    intro S hS hzero
    change (L ∘ₘ ν) S = 0
    rw [Measure.bind_apply hS L.aemeasurable]
    exact (lintegral_eq_zero_iff (L.measurable_coe hS)).2 (hDom.mono fun x hx => hx hzero)
  let w := μ.rnDeriv base
  have hw : Measurable w := Measure.measurable_rnDeriv _ _
  have hμ : base.withDensity w = μ := Measure.withDensity_rnDeriv_eq _ _ hac
  let N : Set A := {a | w a = 0}
  have hN : MeasurableSet N := measurableSet_eq_fun hw measurable_const
  have hNull : μ N = 0 := by
    rw [← hμ,withDensity_apply _ hN]
    exact setLIntegral_eq_zero hN (fun a ha => ha)
  have hNullL : ∀ᵐ x ∂ν, L x N = 0 := by
    change (L ∘ₘ ν) N = 0 at hNull
    rw [Measure.bind_apply hN L.aemeasurable] at hNull
    exact (lintegral_eq_zero_iff (L.measurable_coe hN)).mp hNull
  filter_upwards [hDom,hNullL] with x hx hNx
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hZero
  have hNoS : ∀ᵐ a ∂(base.withDensity w), a ∉ S :=
    measure_eq_zero_iff_ae_notMem.mp (hμ ▸ hZero)
  have hImp : ∀ᵐ a ∂L x, w a ≠ 0 → a ∉ S := hx.ae_le ((ae_withDensity_iff hw).mp hNoS)
  have hNz : ∀ᵐ a ∂L x, w a ≠ 0 := measure_eq_zero_iff_ae_notMem.mp hNx
  exact measure_eq_zero_iff_ae_notMem.mpr (hImp.and hNz |>.mono fun _ h => h.1 h.2)

/-- The actual lower path conditioned on its upper initial label has
the original Markov transitions and the linked initial law. The input
reverse law depends on the lower path through its initial state. -/
theorem exists_condDistrib_markov_path_given_initial_label_of_dominated_link
    {Ω X W A : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [MeasurableEq A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (path : Ω → W) (hp : AEMeasurable path μ)
    (label : Ω → X) (Z : ℝ≥0 → W → A) (hZ : ∀ t, StronglyMeasurable (Z t))
    (M : MarkovTransitionFamily A) (hMarkov : HasNaturalMarkovProperty (μ.map path) Z hZ M)
    (L : Kernel X A) [IsMarkovKernel L] (reverse : Kernel A X) [IsSFiniteKernel reverse]
    (hLink : HasCondDistrib (Z 0 ∘ path) label L μ)
    (hReverse : HasCondDistrib label path (reverse.comap (Z 0) (hZ 0).measurable) μ)
    (base : Measure A) [SigmaFinite base] (hDom : ∀ᵐ x ∂μ.map label, L x ≪ base) :
    ∃ C : Kernel X W, IsMarkovKernel C ∧ HasCondDistrib path label C μ ∧
      ∀ᵐ x ∂μ.map label, HasMarkovFiniteDimensionalLaws (C x) Z (L x) M := by
  let R := condDistrib (id : W → W) (Z 0) (μ.map path)
  let init := Z 0 ∘ path
  have hInit : (μ.map path).map (Z 0) = μ.map init :=
    AEMeasurable.map_map_of_aemeasurable (hZ 0).measurable.aemeasurable hp
  have hR : HasCondDistrib path init R μ := by
    have hg : Measurable (fun p : W => (Z 0 p,p)) := (hZ 0).measurable.prodMk measurable_id
    refine ⟨((hZ 0).measurable.comp_aemeasurable hp).prodMk hp,?_⟩
    change μ.map ((fun p : W => (Z 0 p,p)) ∘ path) = (μ.map init) ⊗ₘ R
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hp,← hInit]
    exact (compProd_map_condDistrib (hZ 0).measurable.aemeasurable measurable_id.aemeasurable).symm
  have hMarginal : (μ.map path).map (Z 0) = L ∘ₘ μ.map label := by
    rw [hInit,← Measure.snd_map_prodMk₀ hLink.aemeasurable_fst hLink.aemeasurable_snd,
      hLink.map_eq,Measure.snd_compProd]
  refine ⟨R ∘ₖ L,inferInstance,
    hasCondDistrib_path_given_initial_label μ path init (Z 0) (hZ 0).measurable
      EventuallyEq.rfl label R reverse L hR hLink hReverse,?_⟩
  apply hasMarkovFiniteDimensionalLaws_of_dominated_initial_link
    (μ.map path) Z hZ M hMarkov (μ.map label) L
  rw [hMarginal]
  exact ae_kernel_absolutelyContinuous_mixture_of_dominated (μ.map label) L base hDom

end InterlacingDiffusions
