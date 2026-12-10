module

public import InterlacingDiffusions.Kernel.ProcessDoobFuture
public import InterlacingDiffusions.Kernel.IndependentTilt
public import InterlacingDiffusions.Kernel.LinkedHistoryCausality
public import InterlacingDiffusions.Kernel.MarkovInitialMixtureInput
public import Mathlib.Probability.HasCondDistrib

/-! A label whose conditional law depends only on the initial state
can be retained when applying the lower process's future transition. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory

namespace InterlacingDiffusions

variable {Ω A B W D : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [MeasurableSpace B] [MeasurableSpace W] [MeasurableSpace D]

/-- The law of a datum on a label event is the datum law weighted by
that event's conditional probability. -/
theorem map_restrict_initial_label_eq_withDensity
    (μ : Measure Ω) [SFinite μ] (full : Ω → W) (hFull : Measurable full)
    (label : Ω → B) (K : Kernel W B) [IsSFiniteKernel K]
    (hLabel : HasCondDistrib label full K μ) (E : Set B) (hE : MeasurableSet E) :
    (μ.restrict (label ⁻¹' E)).map full = (μ.map full).withDensity (fun w => K w E) := by
  ext S hS
  have h := congrArg (fun ν : Measure (W × B) => ν (S ×ˢ E)) hLabel.map_eq
  rw [Measure.map_apply_of_aemeasurable hLabel.aemeasurable (hS.prod hE),
    Set.mk_preimage_prod,Measure.compProd_apply_prod hS hE] at h
  rw [Measure.map_apply hFull hS,Measure.restrict_apply (hFull hS),withDensity_apply _ hS]
  exact h

private theorem hasCondDistrib_comp_right_ae
    {μ : Measure Ω} [SFinite μ] {full : Ω → D} {obs : Ω → W} {label : Ω → B}
    {read : D → W} {hRead : Measurable read} {K : Kernel W B} [IsSFiniteKernel K]
    (h : HasCondDistrib label full (K.comap read hRead) μ)
    (hObs : read ∘ full =ᵐ[μ] obs) : HasCondDistrib label obs K μ := by
  have hReadout := h.comp_right
  have hJoint : (fun ω => ((read ∘ full) ω,label ω)) =ᵐ[μ] fun ω => (obs ω,label ω) :=
    hObs.mono fun _ he => Prod.ext he rfl
  exact ⟨hReadout.aemeasurable.congr hJoint,
    by rw [← Measure.map_congr hJoint,hReadout.map_eq,Measure.map_congr hObs]⟩

/-- Read the initial-condition label on the actual lower path using its
almost sure factorization through the lower initial data and drivers. -/
theorem hasCondDistrib_initial_label_of_path_factor
    (μ : Measure Ω) [SFinite μ] (fullData : Ω → D) (path : Ω → W) (label : Ω → B)
    (initial : D → A) (hInitial : Measurable initial)
    (makePath : D → W) (hMakePath : Measurable makePath)
    (read : W → A) (hRead : Measurable read)
    (hPath : makePath ∘ fullData =ᵐ[μ] path)
    (hInit : initial ∘ fullData =ᵐ[μ] read ∘ path)
    (K : Kernel A B) [IsSFiniteKernel K]
    (hLabel : HasCondDistrib label fullData (K.comap initial hInitial) μ) :
    HasCondDistrib label path (K.comap read hRead) μ := by
  have hReadPath : (read ∘ makePath) ∘ fullData =ᵐ[μ] read ∘ path :=
    hPath.mono fun _ he => congrArg read he
  have hEq : initial ∘ fullData =ᵐ[μ] (read ∘ makePath) ∘ fullData := hInit.trans hReadPath.symm
  have h := hasCondDistrib_comap_congr_ae μ fullData label K hInitial (hRead.comp hMakePath) hEq hLabel
  have h' : HasCondDistrib label fullData ((K.comap read hRead).comap makePath hMakePath) μ := by
    simpa only [← Kernel.comap_comp_right] using h
  exact hasCondDistrib_comp_right_ae h' hPath

/-- A conditional initial link and a lower path kernel determine the
whole lower path conditional on the upper initial label. The initial
readout from the actual path may agree almost surely. -/
theorem hasCondDistrib_path_given_initial_label
    (μ : Measure Ω) [SFinite μ] (full : Ω → W) (initial : Ω → A)
    (read : W → A) (hRead : Measurable read) (hInitial : read ∘ full =ᵐ[μ] initial)
    (label : Ω → B) (pathLaw : Kernel A W) [IsMarkovKernel pathLaw]
    (reverse : Kernel A B) [IsSFiniteKernel reverse] (link : Kernel B A) [IsSFiniteKernel link]
    (hPath : HasCondDistrib full initial pathLaw μ)
    (hLink : HasCondDistrib initial label link μ)
    (hLabel : HasCondDistrib label full (reverse.comap read hRead) μ) :
    HasCondDistrib full label (pathLaw ∘ₖ link) μ := by
  let clip (w : W) := (read w,w)
  have hClip : Measurable clip := hRead.prodMk measurable_id
  let pull := reverse.comap (Prod.fst : A × W → A) (@measurable_fst A W ‹MeasurableSpace A› ‹MeasurableSpace W›)
  have hLabel' : HasCondDistrib label full (pull.comap clip hClip) μ := by
    simpa only [pull,← Kernel.comap_comp_right,show Prod.fst ∘ clip = read from rfl] using hLabel
  have hPair : (clip ∘ full) =ᵐ[μ] (fun ω => (initial ω,full ω)) :=
    hInitial.mono fun _ h => Prod.ext h rfl
  have hFresh : HasCondDistrib label (fun ω => (initial ω,full ω)) pull μ :=
    hasCondDistrib_comp_right_ae hLabel' hPair
  have hRetain := hasCondDistrib_tail_given_middle_input μ initial full label pathLaw reverse hPath hFresh
  have hSwap := hRetain.measurableEquiv_comp_right MeasurableEquiv.prodComm
  change HasCondDistrib full (fun ω => (label ω,initial ω))
    ((pathLaw.comap (Prod.fst : A × B → A) (@measurable_fst A B ‹MeasurableSpace A› ‹MeasurableSpace B›)).comap Prod.swap measurable_swap) μ at hSwap
  have hGiven : HasCondDistrib full (fun ω => (label ω,initial ω))
      (pathLaw.comap (Prod.snd : B × A → A) (@measurable_snd B A ‹MeasurableSpace B› ‹MeasurableSpace A›)) μ := by
    simpa only [← Kernel.comap_comp_right,
      show Prod.fst ∘ (Prod.swap : B × A → A × B) = Prod.snd from rfl] using hSwap
  exact hasCondDistrib_comp_of_condDistrib_prod μ label initial full link pathLaw hLink hGiven

variable [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]

/-- The future transition acts on a nonnegative test while a measurable
initial weight stays with the past. -/
theorem natural_markov_initial_weight_lintegral
    (μ : Measure Ω) [IsFiniteMeasure μ] (Q : MarkovTransitionFamily A)
    (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, StronglyMeasurable (Z t))
    (hMarkov : HasNaturalMarkovProperty μ Z hZ Q)
    (s t : ℝ≥0) (hst : s ≤ t) (C : Set Ω)
    (hC : MeasurableSet[Filtration.natural Z hZ s] C)
    (w g : A → ℝ≥0∞) (hw : Measurable w) (hg : Measurable g) :
    (∫⁻ ω in C, w (Z 0 ω) * g (Z t ω) ∂μ) =
      ∫⁻ ω in C, w (Z 0 ω) * ∫⁻ y, g y ∂Q.kernel s t (Z s ω) ∂μ := by
  have hV : @Measurable Ω A (Filtration.natural Z hZ s) inferInstance (Z 0) :=
    ((Filtration.stronglyAdapted_natural hZ).stronglyMeasurable_le (show (0 : ℝ≥0) ≤ s from bot_le)).measurable
  have hJoint := natural_markov_retained_joint_law μ Q Z hZ hMarkov s t hst (Z 0) hV C hC
  let F (p : A × A) := w p.1 * g p.2
  have hF : Measurable F := (hw.comp measurable_fst).mul (hg.comp measurable_snd)
  let p (z : (A × A) × A) := (z.1.1,z.2)
  have hp : Measurable p := measurable_fst.fst.prodMk measurable_snd
  let G (q : A × A) := w q.1 * ∫⁻ y, g y ∂Q.kernel s t q.2
  have hG : Measurable G := (hw.comp measurable_fst).mul
    (hg.lintegral_kernel.comp measurable_snd)
  calc
    _ = ∫⁻ z, F z ∂(μ.restrict C).map (fun ω => (Z 0 ω,Z t ω)) :=
      (lintegral_map hF ((hZ 0).measurable.prodMk (hZ t).measurable)).symm
    _ = ∫⁻ z, F (p z) ∂
        (((μ.restrict C).map (fun ω => (Z 0 ω,Z s ω))) ⊗ₘ
          (Q.kernel s t).comap Prod.snd measurable_snd) := by
      rw [hJoint,lintegral_map hF hp]
    _ = ∫⁻ z : A × A, ∫⁻ y, w z.1 * g y ∂Q.kernel s t z.2 ∂
        (μ.restrict C).map (fun ω => (Z 0 ω,Z s ω)) := by
      exact Measure.lintegral_compProd (f := fun z : (A × A) × A => F (p z)) (hF.comp hp)
    _ = ∫⁻ z, G z ∂(μ.restrict C).map (fun ω => (Z 0 ω,Z s ω)) := by
      apply lintegral_congr
      intro z
      exact lintegral_const_mul _ hg
    _ = _ := lintegral_map hG ((hZ 0).measurable.prodMk (hZ s).measurable)

/-- Reweighting by the initial state preserves the exact future
transition on every earlier event of the actual natural filtration. -/
theorem natural_markov_future_law_under_initial_weight
    (μ : Measure Ω) [IsFiniteMeasure μ] (Q : MarkovTransitionFamily A)
    (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, StronglyMeasurable (Z t))
    (hMarkov : HasNaturalMarkovProperty μ Z hZ Q) (w : A → ℝ≥0∞) (hw : Measurable w)
    (s t : ℝ≥0) (hst : s ≤ t) (C : Set Ω)
    (hC : MeasurableSet[Filtration.natural Z hZ s] C) :
    let ν := μ.withDensity (w ∘ Z 0)
    (ν.restrict C).map (Z t) = Q.kernel s t ∘ₘ ((ν.restrict C).map (Z s)) := by
  intro ν
  have hCm : MeasurableSet C := (Filtration.natural Z hZ).le s _ hC
  have hwZ : Measurable (w ∘ Z 0) := hw.comp (hZ 0).measurable
  ext S hS
  let g : A → ℝ≥0∞ := S.indicator 1
  have hg : Measurable g := measurable_const.indicator hS
  have hInner (a : A) : (∫⁻ y, g y ∂Q.kernel s t a) = Q.kernel s t a S := lintegral_indicator_one hS
  calc
    _ = ∫⁻ ω in C, g (Z t ω) ∂ν := by
      rw [← lintegral_indicator_one hS]
      exact lintegral_map hg (hZ t).measurable
    _ = ∫⁻ ω in C, w (Z 0 ω) * g (Z t ω) ∂μ :=
      setLIntegral_withDensity_eq_setLIntegral_mul μ hwZ (hg.comp (hZ t).measurable) hCm
    _ = ∫⁻ ω in C, w (Z 0 ω) * Q.kernel s t (Z s ω) S ∂μ := by
      simpa only [hInner] using natural_markov_initial_weight_lintegral μ Q Z hZ hMarkov
        s t hst C hC w g hw hg
    _ = ∫⁻ ω in C, Q.kernel s t (Z s ω) S ∂ν :=
      (setLIntegral_withDensity_eq_setLIntegral_mul μ hwZ
        (((Q.kernel s t).measurable_coe hS).comp (hZ s).measurable) hCm).symm
    _ = _ := by
      rw [Measure.bind_apply hS (Q.kernel s t).aemeasurable,
        lintegral_map ((Q.kernel s t).measurable_coe hS) (hZ s).measurable]

/-- A label with conditional law determined by the initial lower row
can be included in an earlier event of the natural lower filtration. -/
theorem natural_markov_future_law_on_initial_label_event
    (μ : Measure Ω) [IsFiniteMeasure μ] (Q : MarkovTransitionFamily A)
    (full : Ω → W) (hFull : Measurable full)
    (eval : ℝ≥0 → W → A) (hEval : ∀ t, Measurable (eval t))
    (label : Ω → B) (K : Kernel A B) [IsSFiniteKernel K]
    (hLabel : HasCondDistrib label full (K.comap (eval 0) (hEval 0)) μ) :
    let Z := fun t => eval t ∘ full
    ∀ (hZ : ∀ t, StronglyMeasurable (Z t)), HasNaturalMarkovProperty μ Z hZ Q →
    ∀ s t : ℝ≥0, s ≤ t → ∀ (C : Set Ω), MeasurableSet[Filtration.natural Z hZ s] C →
    ∀ (E : Set B), MeasurableSet E →
    (μ.restrict (C ∩ label ⁻¹' E)).map (Z t) =
      Q.kernel s t ∘ₘ ((μ.restrict (C ∩ label ⁻¹' E)).map (Z s)) := by
  intro Z hZ hMarkov s t hst C hC E hE
  let w (a : A) := K a E
  have hw : Measurable w := K.measurable_coe hE
  let ν := μ.withDensity (w ∘ Z 0)
  have hPush : (μ.restrict (label ⁻¹' E)).map full = ν.map full := by
    rw [show ν = μ.withDensity ((w ∘ eval 0) ∘ full) from rfl,
      map_withDensity_observable μ full (w ∘ eval 0) hFull (hw.comp (hEval 0))]
    exact map_restrict_initial_label_eq_withDensity μ full hFull label
      (K.comap (eval 0) (hEval 0)) hLabel E hE
  have hComap : (Filtration.natural Z hZ) s ≤ MeasurableSpace.comap full inferInstance := by
    rw [Filtration.natural_eq_comap]
    exact MeasurableSpace.comap_le_comap_of_eq_comp (fun x (r : Iic s) => eval r.val x)
      (Measurable.of_eval fun r => hEval r.val) rfl
  have hCm : MeasurableSet C := (Filtration.natural Z hZ).le s _ hC
  have hPushC : ((μ.restrict (label ⁻¹' E)).restrict C).map full = (ν.restrict C).map full := by
    obtain ⟨S,hS,rfl⟩ := (MeasurableSpace.measurableSet_comap.mp (hComap _ hC))
    rw [← Measure.restrict_map hFull hS,← Measure.restrict_map hFull hS,hPush]
  have hObs (r : ℝ≥0) : (μ.restrict (C ∩ label ⁻¹' E)).map (Z r) = (ν.restrict C).map (Z r) := by
    rw [← Measure.restrict_restrict hCm]
    change (((μ.restrict (label ⁻¹' E)).restrict C).map (eval r ∘ full)) =
      ((ν.restrict C).map (eval r ∘ full))
    rw [← Measure.map_map (hEval r) hFull,← Measure.map_map (hEval r) hFull,hPushC]
  rw [hObs t,hObs s]
  exact natural_markov_future_law_under_initial_weight μ Q Z hZ hMarkov w hw s t hst C hC

end InterlacingDiffusions
