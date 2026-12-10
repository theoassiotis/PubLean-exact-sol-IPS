module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedLivePairLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobInputLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobCanonicalPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MarkovLawTransport

/-! The actual supplied transformed pair has the same physical path law
as the canonical realization. Only the law of the transformed lower row
and its independence from the upper Brownian vector enter this step. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon SuppliedLiveLowerCharts

theorem identDistrib_completeObservable
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    (P : Measure Ω) {f : Ω → E} (hf : Measurable f) :
    IdentDistrib (fun ω : NullMeasurableSpace Ω P => f ω) f P.completion P := by
  let k : NullMeasurableSpace Ω P → Ω := fun ω => ω
  have hk : MeasurePreserving k P.completion P := completion_toRaw_measurePreserving P
  refine ⟨(hf.comp hk.measurable).aemeasurable,hf.aemeasurable,?_⟩
  rw [show (fun ω : NullMeasurableSpace Ω P => f ω) = f ∘ k from rfl,
    ← Measure.map_map hf hk.measurable,hk.map_eq]

set_option quotPrecheck false

section PairLaw

variable {Ω ι : Type*} {n : ℕ} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
  {ℱ : Filtration ℝ≥0 mΩ}
  {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
  (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
  (R : ScalarDiffusionRegularOn a b I)
  {w : InterlacingWallIndices ι (Fin (n+1))} {x : ι → ℝ}
  (D : Charts (I := I) (c := c) w x)

local notation "V" => ReflectedPathValues ι (Fin (n+1))
local notation "CPath" => C(ℝ≥0,V)

include hNull R D in
set_option maxHeartbeats 2600000 in
/-- The canonical and supplied physical row paths have identical joint
laws when their lower and upper-driver inputs do. The completed
canonical basis supplies the same literal original upper equations. -/
theorem suppliedDoobPair_identDistrib_canonical_of_inputLaw
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    {ν : Measure CPath} [IsProbabilityMeasure ν]
    (hSDER : HasCanonicalReflectedSDER ν a b I w)
    (hXν₀ : ∀ᵐ f ∂ν, ∀ i, (f 0).1.1 i = x i)
    (hGeoν : ∀ᵐ f ∂ν, ∀ t,
      StrictMono (f t).1.2 ∧ (∀ k, (f t).1.2 k ∈ I) ∧ (∀ i, (f t).1.1 i ∈ I) ∧
        (∀ i k, w.lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
        (∀ i k, w.upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX₀ : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i)
    (hGeo : ∀ᵐ ω ∂P, ∀ t,
      StrictMono (Y t ω) ∧ (∀ k, Y t ω k ∈ I) ∧
        (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
        (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))
    (hUpper : ∀ T : ℝ≥0, Nonempty (SuppliedRankedReflectedPrefix P B hB ℱ hBa hind
      (fun v => Real.sqrt (2*a v)) b w X Y (fun _ => T)))
    (hInput : IdentDistrib (fun ω => ((fun t => Y t ω),fun i t => B i t ω))
      (fun f : CPath => ((fun t => (f t).1.2),fun i t => canonicalReflectedDriver i (f t))) P ν) :
    IdentDistrib (fun ω t => (X t ω,Y t ω)) (fun (f : CPath) t => (f t).1) P ν := by
  let Ξ := NullMeasurableSpace CPath ν
  let Q := ν.completion
  let : IsProbabilityMeasure Q := completion_probability ν
  let Λ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ξ) :=
    completedPrefixFiltration (canonicalFiltration (E := V)) ν
  let raw : Ξ → CPath := fun f => f
  let W' (f : Ξ) (p : ι × ℝ≥0) : ℝ := canonicalReflectedDriver p.1 (raw f p.2)
  let W (ω : Ω) (p : ι × ℝ≥0) : ℝ := B p.1 p.2 ω
  let B' (i : ι) (t : ℝ≥0) (f : Ξ) := canonicalReflectedDriver i (raw f t)
  let X' (t : ℝ≥0) (f : Ξ) := (raw f t).1.1
  let Y' (t : ℝ≥0) (f : Ξ) := (raw f t).1.2
  have hID := completion_toRaw_measurePreserving ν
  have hBraw (i : ι) : StronglyAdapted (canonicalFiltration (E := V))
      (fun t f => canonicalReflectedDriver i (f t)) :=
    canonicalFiltration_adapted (canonicalReflectedDriver (κ := Fin (n+1)) i)
  have hB'a (i : ι) : StronglyAdapted Λ (B' i) :=
    completedPrefixFiltration_adapted (hBraw i)
  have hB' (i : ι) : IsBrownianReal (B' i) Q :=
    completedPrefixDriver_isBrownian (hSDER.driver_isBrownian i) (hBraw i)
  have hind' (i : ι) (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun f => B' i t f - B' i s f) inferInstance) (Λ s) Q :=
    completedPrefixDriver_increment_indep (hSDER.driver_increment_indep i) s t hst
  have hNull' (N : Set Ξ) (_ : MeasurableSet N) (hN : Q N = 0) :
      MeasurableSet[Λ 0] N :=
    completedPrefixFiltration_null_initial (ℱ := canonicalFiltration (E := V)) (P := ν) N hN
  let up : C(V,ι → ℝ) := ⟨fun e => e.1.1,continuous_fst.comp continuous_fst⟩
  have hX'a : StronglyAdapted Λ X' := fun t => by
    let : MeasurableSpace Ξ := Λ t
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro i
    let read : C(V,ℝ) := ⟨fun e => up e i,(continuous_apply i).comp up.continuous⟩
    exact ((completedPrefixFiltration_adapted (P := ν) (canonicalFiltration_adapted read)) t).measurable
  have hY'a : StronglyAdapted Λ Y' := fun t => by
    let : MeasurableSpace Ξ := Λ t
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro k
    let read : C(V,ℝ) := ⟨fun e => canonicalReflectedLowerRow e k,
      (continuous_apply k).comp canonicalReflectedLowerRow.continuous⟩
    exact ((completedPrefixFiltration_adapted (P := ν) (canonicalFiltration_adapted read)) t).measurable
  have hX'c : ∀ᵐ f ∂Q, Continuous (fun t => X' t f) :=
    Eventually.of_forall fun f => up.continuous.comp (raw f).continuous
  have hY'c (f : Ξ) : Continuous (fun t => Y' t f) :=
    canonicalReflectedLowerRow.continuous.comp (raw f).continuous
  have hX'₀ : ∀ᵐ f ∂Q, ∀ i, X' 0 f i = x i := hID.quasiMeasurePreserving.ae hXν₀
  have hGeo' : ∀ᵐ f ∂Q, ∀ t,
      StrictMono (Y' t f) ∧ (∀ k, Y' t f k ∈ I) ∧ (∀ i, X' t f i ∈ I) ∧
        (∀ i k, w.lower i = some k → Y' t f k ≤ X' t f i) ∧
        (∀ i k, w.upper i = some k → X' t f i ≤ Y' t f k) := hID.quasiMeasurePreserving.ae hGeoν
  have hUpper' (T : ℝ≥0) : Nonempty (SuppliedRankedReflectedPrefix Q B' hB' Λ hB'a hind'
      (fun v => Real.sqrt (2*a v)) b w X' Y' (fun _ => T)) := by
    exact ⟨(hSDER.toRankedPrefix R.isOpen.measurableSet R.drift (fun _ => T)
      (hGeoν.mono fun _ h t _ => (h t).2.2.2)).complete⟩
  let unpack : (ℝ≥0 → Fin (n+1) → ℝ) × (ι → ℝ≥0 → ℝ) →
      ((ι × ℝ≥0) → ℝ) × (ℝ≥0 → Fin (n+1) → ℝ) :=
    fun p => ((fun j => p.2 j.1 j.2),p.1)
  have hu : Measurable unpack := (Measurable.of_eval fun j =>
    (measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp measurable_snd)).prodMk measurable_fst
  have hRead : Measurable (fun f : CPath =>
      ((fun p : ι × ℝ≥0 => canonicalReflectedDriver p.1 (f p.2)),fun t => (f t).1.2)) :=
    (Measurable.of_eval fun j : ι × ℝ≥0 => (canonicalReflectedDriver (κ := Fin (n+1)) j.1).continuous.measurable.comp
      (ContinuousMap.measurable_eval j.2)).prodMk (Measurable.of_eval fun t =>
        canonicalReflectedLowerRow.continuous.measurable.comp (ContinuousMap.measurable_eval t))
  have hin : IdentDistrib (fun ω => (W ω,fun t => Y t ω))
      (fun f => (W' f,fun t => Y' t f)) P Q :=
    (hInput.comp hu).trans (identDistrib_completeObservable ν hRead).symm
  have hPair := D.supplied_live_pair_joint_identDistrib_of_ae_continuous
    R L K hb hρ hnoise hB hBa hind hB' hB'a hind' hNull hNull'
    (fun i t => (i,t)) W W' (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    Y Y' hYa hY'a hYc (Eventually.of_forall hY'c) hin X X' hXa hX'a hXc hX'c
    hX₀ hX'₀ hGeo hGeo' hUpper hUpper'
  have hPath : Measurable (fun (f : CPath) t => (f t).1) :=
    Measurable.of_eval fun t => measurable_fst.comp (ContinuousMap.measurable_eval t)
  exact (hPair.comp measurable_snd).trans (identDistrib_completeObservable ν hPath)


include hNull R D in
set_option maxHeartbeats 2200000 in
/-- The supplied transformed pair is determined by its actual lower
Markov law and the independent upper Brownian vector. No lower SDE
equation is imposed on the transformed row. -/
theorem suppliedDoobPair_identDistrib_canonical
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    {ν : Measure CPath} [IsProbabilityMeasure ν]
    (hSDER : HasCanonicalReflectedSDER ν a b I w)
    (hXν₀ : ∀ᵐ f ∂ν, ∀ i, (f 0).1.1 i = x i)
    (hGeoν : ∀ᵐ f ∂ν, ∀ t,
      StrictMono (f t).1.2 ∧ (∀ k, (f t).1.2 k ∈ I) ∧ (∀ i, (f t).1.1 i ∈ I) ∧
        (∀ i k, w.lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
        (∀ i k, w.upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (hiD : iIndepFun (fun (i : ι) (f : CPath) => (canonicalReflectedDriver i).comp f) ν)
    (hGD : IndepFun (fun f => canonicalReflectedDriverVector.comp f)
      (fun f => canonicalReflectedLowerRow.comp f) ν)
    (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX₀ : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i)
    (hGeo : ∀ᵐ ω ∂P, ∀ t,
      StrictMono (Y t ω) ∧ (∀ k, Y t ω k ∈ I) ∧
        (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
        (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))
    (hUpper : ∀ T : ℝ≥0, Nonempty (SuppliedRankedReflectedPrefix P B hB ℱ hBa hind
      (fun v => Real.sqrt (2*a v)) b w X Y (fun _ => T)))
    (hiB : iIndepFun (fun i ω t => B i t ω) P)
    (hYB : IndepFun (fun ω t => Y t ω) (fun ω i t => B i t ω) P)
    {A : Type*} [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    {Z : ℝ≥0 → Ω → A} {Z' : ℝ≥0 → CPath → A}
    {hZ : ∀ t, StronglyMeasurable (Z t)} {hZ' : ∀ t, StronglyMeasurable (Z' t)}
    (φ : A → Fin (n+1) → ℝ) (hφ : Measurable φ)
    (hEq : ∀ᵐ ω ∂P, ∀ t, φ (Z t ω) = Y t ω)
    (hEq' : ∀ t, (fun f => φ (Z' t f)) =ᵐ[ν] fun f => (f t).1.2)
    (hInit : P.map (Z 0) = ν.map (Z' 0))
    {M M' : MarkovTransitionFamily A} (hM : ∀ s t, s ≤ t → M'.kernel s t = M.kernel s t)
    (hMarkov : HasNaturalMarkovProperty P Z hZ M)
    (hMarkov' : HasNaturalMarkovProperty ν Z' hZ' M') :
    IdentDistrib (fun ω t => (X t ω,Y t ω)) (fun (f : CPath) t => (f t).1) P ν := by
  have hmB (i : ι) (t : ℝ≥0) : Measurable (B i t) :=
    (((hBa i) t).mono (ℱ.le t)).measurable
  have hInput := suppliedDoobInput_identDistrib_canonical φ hφ Y hEq hYc hEq' hInit
    hM hMarkov hMarkov' (fun i => (hB i).toIsPreBrownianReal) hmB hiB hYB hSDER hiD hGD
  exact suppliedDoobPair_identDistrib_canonical_of_inputLaw hB hBa hind hNull R D
    L K hb hρ hnoise hSDER hXν₀ hGeoν X Y hXa hYa hXc hYc hX₀ hGeo hUpper hInput

end PairLaw


/-- Any measurable carrier observation of a common physical path law
inherits the reference initial law and full natural Markov law. -/
theorem suppliedPhysicalObservation_markov_and_initial_of_identDistrib
    {Ω Ω' E A : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    [MeasurableSpace E] [TopologicalSpace A] [MetrizableSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {U : ℝ≥0 → Ω → E} {V : ℝ≥0 → Ω' → E}
    (hLaw : IdentDistrib (fun ω t => U t ω) (fun ω t => V t ω) P Q)
    (φ : E → A) (hφ : Measurable φ)
    (hU : ∀ t, Measurable (U t)) (hV : ∀ t, Measurable (V t))
    {M : MarkovTransitionFamily A}
    (hMarkov : HasNaturalMarkovProperty Q (fun t ω => φ (V t ω))
      (fun t => (hφ.comp (hV t)).stronglyMeasurable) M)
    (μ : Measure A) (hInit : Q.map (fun ω => φ (V 0 ω)) = μ) :
    HasNaturalMarkovProperty P (fun t ω => φ (U t ω))
      (fun t => (hφ.comp (hU t)).stronglyMeasurable) M ∧ P.map (fun ω => φ (U 0 ω)) = μ := by
  apply naturalMarkov_and_initialLaw_of_identDistrib
    (fun t => (hφ.comp (hU t)).stronglyMeasurable) (fun t => (hφ.comp (hV t)).stronglyMeasurable)
    _ hMarkov hInit
  exact hLaw.comp (u := fun f : ℝ≥0 → E => fun t => φ (f t))
    (Measurable.of_eval fun t => hφ.comp (measurable_pi_apply t))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
