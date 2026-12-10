module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobCanonicalPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedPredeathSystem
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalSDER

/-! The original canonical regular-wall equations on every bounded prefix,
and their transfer to the completed probability space. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic
open ContinuousPathHorizon OneWallRegularTwoLevelStage

section CanonicalPrefix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [LT κ]
  {ν : Measure C(ℝ≥0,ReflectedPathValues ι κ)} [IsProbabilityMeasure ν]
  {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices ι κ}
  {isLower : Bool} {wall : ℝ}

/-- The actual original upper driver read from the canonical coupling. -/
theorem HasCanonicalOneWallReflectedSDER.driver_isBrownian (h : HasCanonicalOneWallReflectedSDER ν a b I w isLower wall) (i : ι) :
    IsBrownianReal (fun t f => canonicalReflectedDriver i (f t)) ν := by
  obtain ⟨hB,_⟩ := h i
  exact hB

/-- Each actual original upper driver has increments independent of the
whole canonical past. -/
theorem HasCanonicalOneWallReflectedSDER.driver_increment_indep
    (h : HasCanonicalOneWallReflectedSDER ν a b I w isLower wall) (i : ι) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun f : C(ℝ≥0,ReflectedPathValues ι κ) =>
        canonicalReflectedDriver i (f t) - canonicalReflectedDriver i (f s)) inferInstance)
      (canonicalFiltration s) ν := by
  obtain ⟨_,hind,_⟩ := h i
  exact hind s t hst

/-- Every closed prefix of the canonical transformed coupling contains the
actual upper equation with its original drift and diffusion coefficients.
Each supported push has its literal adjacent or physical wall. A dummy
wall on the inaccessible side stays a unit distance from the upper path. -/
@[no_expose]
def HasCanonicalOneWallReflectedSDER.toOneWallRankedPrefix (h : HasCanonicalOneWallReflectedSDER ν a b I w isLower wall)
    (hI : MeasurableSet (insert wall I)) (hb : ContinuousOn b (insert wall I))
    (hSide : ∀ z ∈ I, if isLower then wall < z else z < wall)
    (r : C(ℝ≥0,ReflectedPathValues ι κ) → ℝ≥0)
    (hInc : ∀ᵐ f ∂ν, ∀ t ≤ r f,
      (∀ i k, w.lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, w.upper i = some k → (f t).1.1 i ≤ (f t).1.2 k)) :
    SuppliedOneWallRankedReflectedPrefix ν (fun i t f => canonicalReflectedDriver i (f t))
      h.driver_isBrownian canonicalFiltration
      (fun i => canonicalFiltration_adapted (canonicalReflectedDriver (κ := κ) i))
      h.driver_increment_indep (fun z => Real.sqrt (2*a z)) b w isLower wall
      (fun t f => (f t).1.1) (fun t f => (f t).1.2) r := by
  let V := ReflectedPathValues ι κ
  let x (i : ι) := canonicalUpperPosition (κ := κ) i
  let y (k : κ) := canonicalLowerCoordinate (ι := ι) k
  let lower (i : ι) : C(V,ℝ) :=
    if physicalLower w isLower i then ContinuousMap.const _ wall
    else (w.lower i).elim (x i - ContinuousMap.const _ 1) y
  let upper (i : ι) : C(V,ℝ) :=
    if physicalUpper w isLower i then ContinuousMap.const _ wall
    else (w.upper i).elim (x i + ContinuousMap.const _ 1) y
  let L (i : ι) : C(V,ℝ) := ⟨fun e => e.2.1 i,
    (continuous_apply i).comp canonicalReflectedLowerPush.continuous⟩
  let U (i : ι) : C(V,ℝ) := ⟨fun e => e.2.2.1 i,
    (continuous_apply i).comp canonicalReflectedUpperPush.continuous⟩
  let left (i : ι) := runningPushRegulator (L i)
  let right (i : ι) := runningPushRegulator (U i)
  have hL (i : ι) : ∀ᵐ f ∂ν, left i f 0 = 0 ∧
      (∀ t, left i f t = L i (f t)) ∧
      ∀ᵐ t ∂(left i f).measure.restrict (Iic (r f)),
        (physicalLower w isLower i = true ∧ (f t).1.1 i = wall) ∨
          ∃ k, w.lower i = some k ∧ (f t).1.1 i = (f t).1.2 k := by
    obtain ⟨_,_,_,_,_,_,hL,_⟩ := h i
    filter_upwards [hL] with f hf
    have he := runningPushRegulator_eq (L i) f hf.1
    have hEval (t : ℝ≥0) : left i f t = L i (f t) :=
      (congrArg (fun p : StieltjesFunction ℝ≥0 => p t) he).trans (congrFun (canonicalPathRegulator_eq hf.1) t)
    refine ⟨(hEval 0).trans hf.2.1,hEval,?_⟩
    rw [show left i f = canonicalPathRegulator (L i) f from he]
    filter_upwards [ae_restrict_of_ae hf.2.2 (s := Iic (r f))] with t ht
    rcases ht with hMoving | ⟨hSide,hMissing,hFixed⟩
    · exact Or.inr hMoving
    · exact Or.inl ⟨by simp [physicalLower,hSide,hMissing],hFixed⟩
  have hU (i : ι) : ∀ᵐ f ∂ν, right i f 0 = 0 ∧
      (∀ t, right i f t = U i (f t)) ∧
      ∀ᵐ t ∂(right i f).measure.restrict (Iic (r f)),
        (physicalUpper w isLower i = true ∧ (f t).1.1 i = wall) ∨
          ∃ k, w.upper i = some k ∧ (f t).1.1 i = (f t).1.2 k := by
    obtain ⟨_,_,_,_,_,_,_,hU⟩ := h i
    filter_upwards [hU] with f hf
    have he := runningPushRegulator_eq (U i) f hf.1
    have hEval (t : ℝ≥0) : right i f t = U i (f t) :=
      (congrArg (fun p : StieltjesFunction ℝ≥0 => p t) he).trans (congrFun (canonicalPathRegulator_eq hf.1) t)
    refine ⟨(hEval 0).trans hf.2.1,hEval,?_⟩
    rw [show right i f = canonicalPathRegulator (U i) f from he]
    filter_upwards [ae_restrict_of_ae hf.2.2 (s := Iic (r f))] with t ht
    rcases ht with hMoving | ⟨hSide,hMissing,hFixed⟩
    · exact Or.inr hMoving
    · exact Or.inl ⟨by simp [physicalUpper,hSide,hMissing],hFixed⟩
  let S (i : ι) : ReflectedPrefixEquation ν (fun t f => canonicalReflectedDriver i (f t))
      (h.driver_isBrownian i) canonicalFiltration
      (canonicalFiltration_adapted (canonicalReflectedDriver (κ := κ) i))
      (h.driver_increment_indep i) (fun z => Real.sqrt (2*a z)) b
      (fun f => (lower i).comp f) (fun f => (upper i).comp f) r := by
    have hIntegrand := (h i).choose_spec.choose_spec
    have hKa := hIntegrand.choose
    have hKc := hIntegrand.choose_spec.choose
    have hPhysical := hIntegrand.choose_spec.choose_spec.1
    have hEq := hIntegrand.choose_spec.choose_spec.2.1
    let drift (t : ℝ≥0) (f : C(ℝ≥0,V)) := interiorCoefficient (insert wall I) b ((f t).1.1 i)
    have hXa := canonicalFiltration_adapted (x i)
    have hDriftC : ∀ᵐ f ∂ν, Continuous (fun t => drift t f) :=
      hPhysical.mono fun f hf => (continuousOn_interiorCoefficient hb).comp_continuous
        ((x i).continuous.comp f.continuous) (fun t => (hf t).1)
    refine {
      path := fun t f => (f t).1.1 i
      noise := fun t f => interiorCoefficient (insert wall I) (fun z => Real.sqrt (2*a z)) ((f t).1.1 i)
      drift := drift
      lowerPush := left i
      upperPush := right i
      adapted := hXa
      continuous_path := Eventually.of_forall fun f => (x i).continuous.comp f.continuous
      continuous_lower := Eventually.of_forall fun f => runningPush_continuous (L i) f
      continuous_upper := Eventually.of_forall fun f => runningPush_continuous (U i) f
      lower_zero := (hL i).mono fun _ hf => hf.1
      upper_zero := (hU i).mono fun _ hf => hf.1
      regulator_adapted := fun t => ((runningPush_adapted (L i)) t).sub ((runningPush_adapted (U i)) t)
      lower_bound := ?_
      upper_bound := ?_
      lower_contact := ?_
      upper_contact := ?_
      noise_adapted := hKa
      noise_continuous := hKc
      drift_adapted := fun t => ((measurable_interiorCoefficient hI hb).comp (hXa t).measurable).stronglyMeasurable
      drift_continuous := hDriftC
      drift_integrable := hDriftC.mono fun _ hf s t => (hf.comp continuous_real_toNNReal).intervalIntegrable s t
      noise_prefix := hPhysical.mono fun _ hf t _ => (hf t).2
      drift_prefix := hPhysical.mono fun _ hf t _ => interiorCoefficient_eq_of_mem b (hf t).1
      integral_equation := ?_ }
    · filter_upwards [hInc,hPhysical] with f hf hm t ht
      change lower i (f t) ≤ (f t).1.1 i
      by_cases hp : physicalLower w isLower i = true
      · have hs : isLower = true := by
          cases isLower <;> simp [physicalLower] at hp ⊢
        simp only [lower,ite_eq_left hp]
        change wall ≤ (f t).1.1 i
        rcases mem_insert_iff.mp (hm t).1 with he | he
        · exact he.ge
        · exact (show wall < (f t).1.1 i by simpa [hs] using hSide _ he).le
      · simp only [lower,ite_eq_right hp]
        cases he : w.lower i with
        | none => simp [x,canonicalUpperPosition]
        | some k => simpa [y,canonicalLowerCoordinate] using (hf t ht).1 i k he
    · filter_upwards [hInc,hPhysical] with f hf hm t ht
      change (f t).1.1 i ≤ upper i (f t)
      by_cases hp : physicalUpper w isLower i = true
      · have hs : isLower = false := by
          cases isLower <;> simp [physicalUpper] at hp ⊢
        simp only [upper,ite_eq_left hp]
        change (f t).1.1 i ≤ wall
        rcases mem_insert_iff.mp (hm t).1 with he | he
        · exact he.le
        · exact (show (f t).1.1 i < wall by simpa [hs] using hSide _ he).le
      · simp only [upper,ite_eq_right hp]
        cases he : w.upper i with
        | none => simp [x,canonicalUpperPosition]
        | some k => simpa [y,canonicalLowerCoordinate] using (hf t ht).2 i k he
    · filter_upwards [hL i] with f hf
      filter_upwards [hf.2.2] with t hr
      change (f t).1.1 i = lower i (f t)
      rcases hr with ⟨hWall,hc⟩ | ⟨k,hk,hc⟩
      · simpa [lower,hWall] using hc
      · simpa [lower,physicalLower,hk,y,canonicalLowerCoordinate] using hc
    · filter_upwards [hU i] with f hf
      filter_upwards [hf.2.2] with t hr
      change (f t).1.1 i = upper i (f t)
      rcases hr with ⟨hWall,hc⟩ | ⟨k,hk,hc⟩
      · simpa [upper,hWall] using hc
      · simpa [upper,physicalUpper,hk,y,canonicalLowerCoordinate] using hc
    · filter_upwards [hEq,hPhysical,hL i,hU i] with f he hf hl hu t _
      have hd : (∫ s in Ioc (0 : ℝ) (t : ℝ), drift s.toNNReal f) =
          ∫ s in Ioc (0 : ℝ) (t : ℝ), b ((f s.toNNReal).1.1 i) :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ => interiorCoefficient_eq_of_mem b (hf s.toNNReal).1
      rw [hd,hl.2.1 t,hu.2.1 t]
      exact he t
  exact {
    lower := fun i f => (lower i).comp f
    upper := fun i f => (upper i).comp f
    equation := S
    path_eq := Eventually.of_forall fun _ _ _ _ => rfl
    lower_support := fun i => (hL i).mono fun _ hf => hf.2.2
    upper_support := fun i => (hU i).mono fun _ hf => hf.2.2 }

end CanonicalPrefix

namespace OneWallRegularTwoLevelStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {σ b : ℝ → ℝ} {r : Ω → ℝ≥0}

/-- Completion of the original reflecting prefix retains both individual
pushes and their literal contact with physical or moving walls. -/
def SuppliedOneWallRankedReflectedPrefix.complete {ι κ : Type*} [LT κ]
    {D : ι → ℝ≥0 → Ω → ℝ} {hD : ∀ i, IsBrownianReal (D i) P}
    {hDa : ∀ i, StronglyAdapted ℱ (D i)}
    {hindD : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => D i t ω-D i s ω) inferInstance) (ℱ s) P}
    {w : InterlacingWallIndices ι κ} {X : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → κ → ℝ}
    {isLower : Bool} {wall : ℝ}
    (S : SuppliedOneWallRankedReflectedPrefix P D hD ℱ hDa hindD σ b w isLower wall X Y r) :
    @SuppliedOneWallRankedReflectedPrefix (NullMeasurableSpace Ω P) ι κ _ inferInstance P.completion
      (completion_probability P) (fun i t ω => D i t ω)
      (fun i => completedPrefixDriver_isBrownian (hD i) (hDa i))
      (completedPrefixFiltration ℱ P) (fun i => completedPrefixFiltration_adapted (P := P) (hDa i))
      (fun i => completedPrefixDriver_increment_indep (hindD i)) σ b w isLower wall X Y r := by
  letI : IsProbabilityMeasure P.completion := completion_probability P
  exact {
    lower := S.lower
    upper := S.upper
    equation := fun i => (S.equation i).complete
    path_eq := S.path_eq
    lower_support := S.lower_support
    upper_support := S.upper_support }

end OneWallRegularTwoLevelStage

end InterlacingDiffusions.Stochastic
