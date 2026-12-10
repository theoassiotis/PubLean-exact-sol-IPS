module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonFiniteLaw
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalSDER
public import MatrixBougerol.PicardLawTransportBrownian
public import Mathlib.Probability.IdentDistribIndep

/-! The input law for a supplied solution driven by the conservative lower
Doob process in Theorem 2.19. The lower law follows from its prescribed
Markov transitions and initial distribution. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory
open InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

section LowerPath

variable {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- A pointwise measurable process with almost surely continuous sample paths
has a measurable continuous-path record agreeing simultaneously at all times. -/
theorem exists_measurable_lowerContinuousPath [Nonempty E]
    (P : Measure Ω) (Y : ℝ≥0 → Ω → E) (hY : ∀ t, Measurable (Y t))
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) :
    ∃ F : Ω → C(ℝ≥0, E), Measurable F ∧ ∀ᵐ ω ∂P, ∀ t, F ω t = Y t ω := by
  classical
  obtain ⟨N,hNsub,hN,hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hCont)
  let e := Classical.choice ‹Nonempty E›
  let F (ω : Ω) : C(ℝ≥0, E) := if h : ω ∉ N then
    ⟨fun t => Y t ω, not_not.mp (fun hb => h (hNsub hb))⟩ else ContinuousMap.const _ e
  refine ⟨F, ContinuousMap.measurable_iff_eval.2 (fun t => ?_), ?_⟩
  · have hEval : (fun ω => F ω t) = fun ω => if ω ∈ N then e else Y t ω := by
      funext ω
      by_cases h : ω ∈ N <;> simp [F,h]
    rw [hEval]
    exact measurable_const.ite hN (hY t)
  · have hOutside : ∀ᵐ ω ∂P, ω ∉ N := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using hNzero
    exact hOutside.mono fun ω h t => by simp [F,h]

/-- The whole lower continuous path law is determined by the initial law and
the same actual ordered Markov transitions. Here `φ` reads the physical row
from the common state space of the conservative lower kernel. -/
theorem lowerContinuousPath_identDistrib_of_common_markov
    {A : Type*} [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {F : Ω → C(ℝ≥0, E)} {G : Ξ → C(ℝ≥0, E)} (hF : Measurable F) (hG : Measurable G)
    {X : ℝ≥0 → Ω → A} {Y : ℝ≥0 → Ξ → A}
    {hX : ∀ t, StronglyMeasurable (X t)} {hY : ∀ t, StronglyMeasurable (Y t)}
    (φ : A → E) (hφ : Measurable φ)
    (hEqX : ∀ t, (fun ω => φ (X t ω)) =ᵐ[P] fun ω => F ω t)
    (hEqY : ∀ t, (fun ω => φ (Y t ω)) =ᵐ[Q] fun ω => G ω t)
    (hInit : P.map (X 0) = Q.map (Y 0))
    {K L : MarkovTransitionFamily A} (hK : ∀ s t, s ≤ t → L.kernel s t = K.kernel s t)
    (hP : HasNaturalMarkovProperty P X hX K) (hQ : HasNaturalMarkovProperty Q Y hY L) :
    IdentDistrib F G P Q := by
  have hQ' : HasNaturalMarkovProperty Q Y hY K := by
    intro s t hst g hg C hC
    have h := hQ s t hst g hg C hC
    rw [hK s t hst] at h
    exact h
  exact ⟨hF.aemeasurable,hG.aemeasurable,
    ContinuousPathHorizon.map_continuousPath_eq_of_common_natural_markov
      (Function.Embedding.refl ℝ≥0) P Q F G hF hG X hX Y hY φ hφ hEqX hEqY hInit K hP hQ'⟩

end LowerPath

/-- Equality of the whole lower path laws and Brownian coordinate independence
identify the full joint input to the reflected system on two probability bases. -/
theorem suppliedDoobInput_identDistrib
    {Ω Ξ E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace E]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {F : Ω → E} {G : Ξ → E} (hLower : IdentDistrib F G P Q)
    {B : ι → ℝ≥0 → Ω → ℝ} {D : ι → ℝ≥0 → Ξ → ℝ}
    (hB : ∀ i, IsPreBrownianReal (B i) P) (hD : ∀ i, IsPreBrownianReal (D i) Q)
    (hmB : ∀ i t, Measurable (B i t)) (hmD : ∀ i t, Measurable (D i t))
    (hiB : iIndepFun (fun i ω t => B i t ω) P) (hiD : iIndepFun (fun i ω t => D i t ω) Q)
    (hFB : IndepFun F (fun ω i t => B i t ω) P)
    (hGD : IndepFun G (fun ω i t => D i t ω) Q) :
    IdentDistrib (fun ω => (F ω, fun i t => B i t ω))
      (fun ω => (G ω, fun i t => D i t ω)) P Q :=
  hLower.prodMk (MatrixBougerol.PicardLawTransportBrownian.brownian_family_identDistrib
    hB hD hmB hmD hiB hiD) hFB hGD

section Canonical

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ] [LT κ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure C(ℝ≥0, ReflectedPathValues ι κ)} [IsProbabilityMeasure ν]
  {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices ι κ}
  {B : ι → ℝ≥0 → Ω → ℝ}

/-- Attach the supplied upper Brownian vector to the common lower path law.
The canonical Brownian witnesses and independence are read directly from
the canonical reflected coupling. -/
theorem suppliedDoobInput_identDistrib_canonicalDriver_of_lowerLaw
    {F : Ω → C(ℝ≥0, κ → ℝ)}
    (hLower : IdentDistrib F (fun f => canonicalReflectedLowerRow.comp f) P ν)
    (hB : ∀ i, IsPreBrownianReal (B i) P) (hmB : ∀ i t, Measurable (B i t))
    (hiB : iIndepFun (fun i ω t => B i t ω) P)
    (hFB : IndepFun F (fun ω i t => B i t ω) P)
    (hD : ∀ i, IsPreBrownianReal (fun t f => canonicalReflectedDriver i (f t)) ν)
    (hiD : iIndepFun (fun (i : ι) (f : C(ℝ≥0, ReflectedPathValues ι κ)) =>
      (canonicalReflectedDriver i).comp f) ν)
    (hGD : IndepFun (fun f => canonicalReflectedDriverVector.comp f)
      (fun f => canonicalReflectedLowerRow.comp f) ν) :
    IdentDistrib (fun ω => (F ω, fun i t => B i t ω))
      (fun f => (canonicalReflectedLowerRow.comp f, fun i t => canonicalReflectedDriver i (f t))) P ν := by
  have hmD (i : ι) (t : ℝ≥0) :
      Measurable (fun f : C(ℝ≥0, ReflectedPathValues ι κ) => canonicalReflectedDriver i (f t)) :=
    (canonicalReflectedDriver i).continuous.measurable.comp (ContinuousMap.measurable_eval t)
  have horder : Measurable (fun (g : C(ℝ≥0, ι → ℝ)) i t => g t i) :=
    Measurable.of_eval fun i => Measurable.of_eval fun t =>
      (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t)
  exact suppliedDoobInput_identDistrib hLower hB hD hmB hmD hiB
    ((ContinuousPathHorizon.iIndepFun_continuousMap_iff_evaluations ν _).mp hiD)
    hFB (hGD.symm.comp measurable_id horder)

theorem suppliedDoobInput_identDistrib_canonical_of_lowerLaw
    {F : Ω → C(ℝ≥0, κ → ℝ)}
    (hLower : IdentDistrib F (fun f => canonicalReflectedLowerRow.comp f) P ν)
    (hB : ∀ i, IsPreBrownianReal (B i) P) (hmB : ∀ i t, Measurable (B i t))
    (hiB : iIndepFun (fun i ω t => B i t ω) P)
    (hFB : IndepFun F (fun ω i t => B i t ω) P)
    (hSDER : HasCanonicalReflectedSDER ν a b I w)
    (hiD : iIndepFun (fun (i : ι) (f : C(ℝ≥0, ReflectedPathValues ι κ)) =>
      (canonicalReflectedDriver i).comp f) ν)
    (hGD : IndepFun (fun f => canonicalReflectedDriverVector.comp f)
      (fun f => canonicalReflectedLowerRow.comp f) ν) :
    IdentDistrib (fun ω => (F ω, fun i t => B i t ω))
      (fun f => (canonicalReflectedLowerRow.comp f, fun i t => canonicalReflectedDriver i (f t))) P ν :=
  suppliedDoobInput_identDistrib_canonicalDriver_of_lowerLaw hLower hB hmB hiB hFB
    (fun i => (hSDER i).choose.toIsPreBrownianReal) hiD hGD

/-- For a supplied conservative transformed lower row, a common typed start
law and common actual Markov kernels identify its whole joint history with
the canonical lower row and upper Brownian vector. The physical lower row
on the supplied basis may be specified as an almost surely continuous process. -/
theorem suppliedDoobInput_identDistrib_canonicalDriver
    {A : Type*} [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    {Y : ℝ≥0 → Ω → A} {Y' : ℝ≥0 → C(ℝ≥0, ReflectedPathValues ι κ) → A}
    {hY : ∀ t, StronglyMeasurable (Y t)} {hY' : ∀ t, StronglyMeasurable (Y' t)}
    (φ : A → κ → ℝ) (hφ : Measurable φ) (Z : ℝ≥0 → Ω → κ → ℝ)
    (hEqY : ∀ᵐ ω ∂P, ∀ t, φ (Y t ω) = Z t ω)
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hEqY' : ∀ t, (fun f => φ (Y' t f)) =ᵐ[ν] fun f => canonicalReflectedLowerRow (f t))
    (hInit : P.map (Y 0) = ν.map (Y' 0))
    {K K' : MarkovTransitionFamily A} (hK : ∀ s t, s ≤ t → K'.kernel s t = K.kernel s t)
    (hMarkov : HasNaturalMarkovProperty P Y hY K)
    (hMarkov' : HasNaturalMarkovProperty ν Y' hY' K')
    (hB : ∀ i, IsPreBrownianReal (B i) P) (hmB : ∀ i t, Measurable (B i t))
    (hiB : iIndepFun (fun i ω t => B i t ω) P)
    (hYB : IndepFun (fun ω t => Z t ω) (fun ω i t => B i t ω) P)
    (hD : ∀ i, IsPreBrownianReal (fun t f => canonicalReflectedDriver i (f t)) ν)
    (hiD : iIndepFun (fun (i : ι) (f : C(ℝ≥0, ReflectedPathValues ι κ)) =>
      (canonicalReflectedDriver i).comp f) ν)
    (hGD : IndepFun (fun f => canonicalReflectedDriverVector.comp f)
      (fun f => canonicalReflectedLowerRow.comp f) ν) :
    IdentDistrib (fun ω => ((fun t => Z t ω), fun i t => B i t ω))
      (fun f => ((fun t => canonicalReflectedLowerRow (f t)),
        fun i t => canonicalReflectedDriver i (f t))) P ν := by
  have hContY : ∀ᵐ ω ∂P, Continuous (fun t => φ (Y t ω)) := by
    filter_upwards [hEqY,hCont] with ω hEq hC
    rw [funext hEq]
    exact hC
  obtain ⟨F,hF,hEq⟩ := exists_measurable_lowerContinuousPath P (fun t ω => φ (Y t ω))
    (fun t => hφ.comp (hY t).measurable) hContY
  have hPhysical : ∀ᵐ ω ∂P, ∀ t, F ω t = Z t ω := by
    filter_upwards [hEq,hEqY] with ω hFω hYω t
    exact (hFω t).trans (hYω t)
  let G (f : C(ℝ≥0, ReflectedPathValues ι κ)) := canonicalReflectedLowerRow.comp f
  have hG : Measurable G := ContinuousMap.measurable_iff_eval.2 fun t =>
    canonicalReflectedLowerRow.continuous.measurable.comp (ContinuousMap.measurable_eval t)
  have hLower : IdentDistrib F G P ν :=
    lowerContinuousPath_identDistrib_of_common_markov hF hG φ hφ
      (fun t => hEq.mono fun _ h => (h t).symm) hEqY' hInit hK hMarkov hMarkov'
  have hFB : IndepFun F (fun ω i t => B i t ω) P := by
    change Indep (MeasurableSpace.comap F inferInstance)
      (MeasurableSpace.comap (fun ω i t => B i t ω) inferInstance) P
    rw [ContinuousPathHorizon.comap_continuousMap_eq_comap_evaluations]
    exact hYB.congr (hPhysical.mono fun _ h => (funext h).symm) EventuallyEq.rfl
  have h := suppliedDoobInput_identDistrib_canonicalDriver_of_lowerLaw hLower hB hmB hiB hFB hD hiD hGD
  let evaluatePair (p : C(ℝ≥0, κ → ℝ) × (ι → ℝ≥0 → ℝ)) := ((fun t => p.1 t), p.2)
  have hEval : Measurable evaluatePair :=
    (Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp measurable_fst).prodMk
      measurable_snd
  have hPairEq : (fun ω => evaluatePair (F ω, fun i t => B i t ω)) =ᵐ[P]
      fun ω => ((fun t => Z t ω), fun i t => B i t ω) :=
    hPhysical.mono fun _ hω => Prod.ext (funext hω) rfl
  have hEvaluated := h.comp hEval
  exact (IdentDistrib.of_ae_eq hEvaluated.aemeasurable_fst hPairEq).symm.trans hEvaluated

theorem suppliedDoobInput_identDistrib_canonical
    {A : Type*} [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    {Y : ℝ≥0 → Ω → A} {Y' : ℝ≥0 → C(ℝ≥0, ReflectedPathValues ι κ) → A}
    {hY : ∀ t, StronglyMeasurable (Y t)} {hY' : ∀ t, StronglyMeasurable (Y' t)}
    (φ : A → κ → ℝ) (hφ : Measurable φ) (Z : ℝ≥0 → Ω → κ → ℝ)
    (hEqY : ∀ᵐ ω ∂P, ∀ t, φ (Y t ω) = Z t ω)
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hEqY' : ∀ t, (fun f => φ (Y' t f)) =ᵐ[ν] fun f => canonicalReflectedLowerRow (f t))
    (hInit : P.map (Y 0) = ν.map (Y' 0))
    {K K' : MarkovTransitionFamily A} (hK : ∀ s t, s ≤ t → K'.kernel s t = K.kernel s t)
    (hMarkov : HasNaturalMarkovProperty P Y hY K)
    (hMarkov' : HasNaturalMarkovProperty ν Y' hY' K')
    (hB : ∀ i, IsPreBrownianReal (B i) P) (hmB : ∀ i t, Measurable (B i t))
    (hiB : iIndepFun (fun i ω t => B i t ω) P)
    (hYB : IndepFun (fun ω t => Z t ω) (fun ω i t => B i t ω) P)
    (hSDER : HasCanonicalReflectedSDER ν a b I w)
    (hiD : iIndepFun (fun (i : ι) (f : C(ℝ≥0, ReflectedPathValues ι κ)) =>
      (canonicalReflectedDriver i).comp f) ν)
    (hGD : IndepFun (fun f => canonicalReflectedDriverVector.comp f)
      (fun f => canonicalReflectedLowerRow.comp f) ν) :
    IdentDistrib (fun ω => ((fun t => Z t ω), fun i t => B i t ω))
      (fun f => ((fun t => canonicalReflectedLowerRow (f t)),
        fun i t => canonicalReflectedDriver i (f t))) P ν :=
  suppliedDoobInput_identDistrib_canonicalDriver φ hφ Z hEqY hCont hEqY' hInit hK
    hMarkov hMarkov' hB hmB hiB hYB (fun i => (hSDER i).choose.toIsPreBrownianReal) hiD hGD

end Canonical

end InterlacingDiffusions.Stochastic.ScalarStartLaw
