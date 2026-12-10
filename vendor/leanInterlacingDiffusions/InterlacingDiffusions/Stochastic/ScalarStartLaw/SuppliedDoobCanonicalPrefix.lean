module

public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalSDER
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedPredeathPairAgreement
public import InterlacingDiffusions.Stochastic.CompletionBrownian
public import MatrixBougerol.CanonicalItoLeftSum

/-! The canonical transformed reflected equation gives the original-coefficient
upper equations on every closed prefix of its original Brownian basis. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic
open ContinuousPathHorizon

section RunningPush

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

private theorem isCompact_nnreal_Iic (t : ℝ≥0) : IsCompact (Iic t) := by
  have he : Iic t = Icc 0 t := by ext s; simp [zero_le]
  rw [he]
  exact isCompact_Icc

def runningPush (p : C(E,ℝ)) (f : C(ℝ≥0,E)) (t : ℝ≥0) : ℝ :=
  sSup ((fun s => p (f s)) '' Iic t)

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem runningPush_continuous (p : C(E,ℝ)) (f : C(ℝ≥0,E)) :
    Continuous (runningPush p f) := by
  have hscale (t : ℝ≥0) : (fun u : ℝ≥0 => t * u) '' Icc 0 1 = Iic t := by
    ext s
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (mul_le_mul_of_nonneg_left hu.2 (show 0 ≤ t from zero_le)).trans_eq (mul_one t)
    · intro hs
      change s ≤ t at hs
      by_cases ht : t = 0
      · have hzero : s = 0 := le_antisymm (ht ▸ hs) zero_le
        exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [hzero]⟩
      · refine ⟨s / t, ⟨zero_le, (div_le_iff₀ (pos_iff_ne_zero.mpr ht)).2 ?_⟩,
          mul_div_cancel₀ s ht⟩
        simpa only [one_mul] using hs
  have h := (isCompact_Icc (α := ℝ≥0) (a := 0) (b := 1)).continuous_sSup
    (f := fun t u => p (f (t * u)))
    ((p.continuous.comp f.continuous).comp (continuous_fst.mul continuous_snd))
  convert h using 1
  funext t
  rw [runningPush,← hscale t,image_image]

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem runningPush_monotone (p : C(E,ℝ)) (f : C(ℝ≥0,E)) :
    Monotone (runningPush p f) := by
  intro s t hst
  exact csSup_le_csSup ((isCompact_nnreal_Iic t).bddAbove_image
      (p.continuous.comp f.continuous).continuousOn)
    ((nonempty_Iic (a := s)).image _) (image_mono (Iic_subset_Iic.mpr hst))

theorem runningPush_adapted (p : C(E,ℝ)) :
    StronglyAdapted (canonicalFiltration (E := E)) (fun t f => runningPush p f t) := by
  intro t
  have : CompactSpace (Iic t) := isCompact_iff_compactSpace.mp (isCompact_nnreal_Iic t)
  let read (g : C(Iic t,E)) : ℝ := sSup ((fun s => p (g s)) '' univ)
  have hread : Continuous read := isCompact_univ.continuous_sSup
    (p.continuous.comp (continuous_eval : Continuous (fun q : C(Iic t,E) × Iic t => q.1 q.2)))
  let segment (f : C(ℝ≥0,E)) := f.restrict (Iic t)
  have hsegment : Measurable[canonicalFiltration t] segment := by
    let : MeasurableSpace C(ℝ≥0,E) := canonicalFiltration t
    apply ContinuousMap.measurable_iff_eval.2
    intro s
    change Measurable[canonicalFiltration t] (fun f : C(ℝ≥0,E) => f s.val)
    rw [canonicalFiltration_eq_comap]
    exact (measurable_pi_apply (X := fun _ : Iic t => E) s).comp
      (Measurable.of_comap_le le_rfl)
  have he : (fun f => runningPush p f t) = read ∘ segment := by
    funext f
    change sSup ((fun s => p (f s)) '' Iic t) = sSup ((fun s : Iic t => p (f s.val)) '' univ)
    congr 1
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩; exact ⟨⟨s,hs⟩,mem_univ _,rfl⟩
    · rintro ⟨s,_,rfl⟩; exact ⟨s.val,s.property,rfl⟩
  change StronglyMeasurable[canonicalFiltration t] (fun f => runningPush p f t)
  rw [he]
  exact (hread.measurable.comp hsegment).stronglyMeasurable

/-- The running maximum is continuous and adapted on every canonical path.
On the full event of monotone push coordinates it represents the actual
canonical Stieltjes regulator. -/
def runningPushRegulator (p : C(E,ℝ)) (f : C(ℝ≥0,E)) : StieltjesFunction ℝ≥0 :=
  ⟨runningPush p f,runningPush_monotone p f,
    fun _ => (runningPush_continuous p f).continuousAt.continuousWithinAt⟩

theorem runningPushRegulator_eq (p : C(E,ℝ)) (f : C(ℝ≥0,E))
    (hm : Monotone (fun t => p (f t))) : runningPushRegulator p f = canonicalPathRegulator p f := by
  apply StieltjesFunction.ext
  intro t
  rw [show (canonicalPathRegulator p f) t = p (f t) from congrFun (canonicalPathRegulator_eq hm) t]
  exact IsGreatest.csSup_eq ⟨⟨t,le_rfl,rfl⟩,by rintro _ ⟨s,hs,rfl⟩; exact hm hs⟩

end RunningPush

section CanonicalPrefix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [LT κ]
  {ν : Measure C(ℝ≥0,ReflectedPathValues ι κ)} [IsProbabilityMeasure ν]
  {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices ι κ}

/-- The actual original upper driver read from the canonical coupling. -/
theorem HasCanonicalReflectedSDER.driver_isBrownian (h : HasCanonicalReflectedSDER ν a b I w) (i : ι) :
    IsBrownianReal (fun t f => canonicalReflectedDriver i (f t)) ν := by
  obtain ⟨hB,_⟩ := h i
  exact hB

/-- Each actual original upper driver has increments independent of the
whole canonical past. -/
theorem HasCanonicalReflectedSDER.driver_increment_indep
    (h : HasCanonicalReflectedSDER ν a b I w) (i : ι) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun f : C(ℝ≥0,ReflectedPathValues ι κ) =>
        canonicalReflectedDriver i (f t) - canonicalReflectedDriver i (f s)) inferInstance)
      (canonicalFiltration s) ν := by
  obtain ⟨_,hind,_⟩ := h i
  exact hind s t hst

def canonicalUpperPosition (i : ι) : C(ReflectedPathValues ι κ,ℝ) :=
  ⟨fun e => e.1.1 i,(continuous_apply i).comp (continuous_fst.comp continuous_fst)⟩

def canonicalLowerCoordinate (k : κ) : C(ReflectedPathValues ι κ,ℝ) :=
  ⟨fun e => e.1.2 k,(continuous_apply k).comp canonicalReflectedLowerRow.continuous⟩

/-- Every closed prefix of the canonical transformed coupling contains the
actual upper equation with its original drift and diffusion coefficients.
At an absent rank a dummy wall stays a unit distance from the upper path.
Both genuine rank support assertions concern the original Stieltjes measures. -/
@[no_expose]
def HasCanonicalReflectedSDER.toRankedPrefix (h : HasCanonicalReflectedSDER ν a b I w)
    (hI : MeasurableSet I) (hb : ContinuousOn b I) (r : C(ℝ≥0,ReflectedPathValues ι κ) → ℝ≥0)
    (hInc : ∀ᵐ f ∂ν, ∀ t ≤ r f,
      (∀ i k, w.lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, w.upper i = some k → (f t).1.1 i ≤ (f t).1.2 k)) :
    SuppliedRankedReflectedPrefix ν (fun i t f => canonicalReflectedDriver i (f t))
      h.driver_isBrownian canonicalFiltration
      (fun i => canonicalFiltration_adapted (canonicalReflectedDriver (κ := κ) i))
      h.driver_increment_indep (fun z => Real.sqrt (2*a z)) b w
      (fun t f => (f t).1.1) (fun t f => (f t).1.2) r := by
  let V := ReflectedPathValues ι κ
  let x (i : ι) := canonicalUpperPosition (κ := κ) i
  let y (k : κ) := canonicalLowerCoordinate (ι := ι) k
  let lower (i : ι) : C(V,ℝ) := (w.lower i).elim (x i - ContinuousMap.const _ 1) y
  let upper (i : ι) : C(V,ℝ) := (w.upper i).elim (x i + ContinuousMap.const _ 1) y
  let L (i : ι) : C(V,ℝ) := ⟨fun e => e.2.1 i,
    (continuous_apply i).comp canonicalReflectedLowerPush.continuous⟩
  let U (i : ι) : C(V,ℝ) := ⟨fun e => e.2.2.1 i,
    (continuous_apply i).comp canonicalReflectedUpperPush.continuous⟩
  let left (i : ι) := runningPushRegulator (L i)
  let right (i : ι) := runningPushRegulator (U i)
  have hL (i : ι) : ∀ᵐ f ∂ν, left i f 0 = 0 ∧
      (∀ t, left i f t = L i (f t)) ∧
      ∀ᵐ t ∂(left i f).measure.restrict (Iic (r f)),
        ∃ k, w.lower i = some k ∧ (f t).1.1 i = (f t).1.2 k := by
    obtain ⟨_,_,_,_,_,_,hL,_⟩ := h i
    filter_upwards [hL] with f hf
    have he := runningPushRegulator_eq (L i) f hf.1
    have hEval (t : ℝ≥0) : left i f t = L i (f t) :=
      (congrArg (fun p : StieltjesFunction ℝ≥0 => p t) he).trans (congrFun (canonicalPathRegulator_eq hf.1) t)
    refine ⟨(hEval 0).trans hf.2.1,hEval,?_⟩
    rw [show left i f = canonicalPathRegulator (L i) f from he]
    exact ae_restrict_of_ae hf.2.2
  have hU (i : ι) : ∀ᵐ f ∂ν, right i f 0 = 0 ∧
      (∀ t, right i f t = U i (f t)) ∧
      ∀ᵐ t ∂(right i f).measure.restrict (Iic (r f)),
        ∃ k, w.upper i = some k ∧ (f t).1.1 i = (f t).1.2 k := by
    obtain ⟨_,_,_,_,_,_,_,hU⟩ := h i
    filter_upwards [hU] with f hf
    have he := runningPushRegulator_eq (U i) f hf.1
    have hEval (t : ℝ≥0) : right i f t = U i (f t) :=
      (congrArg (fun p : StieltjesFunction ℝ≥0 => p t) he).trans (congrFun (canonicalPathRegulator_eq hf.1) t)
    refine ⟨(hEval 0).trans hf.2.1,hEval,?_⟩
    rw [show right i f = canonicalPathRegulator (U i) f from he]
    exact ae_restrict_of_ae hf.2.2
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
    let drift (t : ℝ≥0) (f : C(ℝ≥0,V)) := interiorCoefficient I b ((f t).1.1 i)
    have hXa := canonicalFiltration_adapted (x i)
    have hDriftC : ∀ᵐ f ∂ν, Continuous (fun t => drift t f) :=
      hPhysical.mono fun f hf => (continuousOn_interiorCoefficient hb).comp_continuous
        ((x i).continuous.comp f.continuous) (fun t => (hf t).1)
    refine {
      path := fun t f => (f t).1.1 i
      noise := fun t f => interiorCoefficient I (fun z => Real.sqrt (2*a z)) ((f t).1.1 i)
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
    · filter_upwards [hInc] with f hf t ht
      cases he : w.lower i with
      | none =>
        change lower i (f t) ≤ (f t).1.1 i
        simp [lower,he,x,canonicalUpperPosition]
      | some k =>
        change lower i (f t) ≤ (f t).1.1 i
        simpa [lower,he,y,canonicalLowerCoordinate] using (hf t ht).1 i k he
    · filter_upwards [hInc] with f hf t ht
      cases he : w.upper i with
      | none =>
        change (f t).1.1 i ≤ upper i (f t)
        simp [upper,he,x,canonicalUpperPosition]
      | some k =>
        change (f t).1.1 i ≤ upper i (f t)
        simpa [upper,he,y,canonicalLowerCoordinate] using (hf t ht).2 i k he
    · filter_upwards [hL i] with f hf
      filter_upwards [hf.2.2] with t hr
      obtain ⟨k,hk,hc⟩ := hr
      change (f t).1.1 i = lower i (f t)
      simpa [lower,hk,y,canonicalLowerCoordinate] using hc
    · filter_upwards [hU i] with f hf
      filter_upwards [hf.2.2] with t hr
      obtain ⟨k,hk,hc⟩ := hr
      change (f t).1.1 i = upper i (f t)
      simpa [upper,hk,y,canonicalLowerCoordinate] using hc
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
    lower_rank := fun i => (hL i).mono fun _ hf => hf.2.2
    upper_rank := fun i => (hU i).mono fun _ hf => hf.2.2 }

end CanonicalPrefix

section Completion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

/-- Complete the ambient probability and include its null events in each past. -/
def completedPrefixFiltration (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) :=
  nullAugmentedFiltration (completionFiltration ℱ P) P.completion

/-- The completed basis retains the law of every original measurable
observable through the identity map to the original basis. -/
theorem completion_toRaw_measurePreserving (P : Measure Ω) :
    @MeasurePreserving (NullMeasurableSpace Ω P) Ω inferInstance mΩ
      (fun ω => ω) P.completion P := by
  have hId : @Measurable (NullMeasurableSpace Ω P) Ω inferInstance mΩ (fun ω => ω) :=
    fun _ hS => hS.nullMeasurableSet
  refine ⟨hId,?_⟩
  ext S hS
  rw [Measure.map_apply hId hS]
  rfl

/-- All null events of the completed probability are present at time zero. -/
theorem completedPrefixFiltration_null_initial (N : Set (NullMeasurableSpace Ω P))
    (hN : P.completion N = 0) : MeasurableSet[completedPrefixFiltration ℱ P 0] N :=
  nullAugmentedFiltration_null_initial (completionFiltration ℱ P) P.completion N hN

/-- Actual adapted real observables on the original basis remain adapted. -/
theorem completedPrefixFiltration_adapted {B : ℝ≥0 → Ω → ℝ} (hBa : StronglyAdapted ℱ B) :
    StronglyAdapted (completedPrefixFiltration ℱ P) (fun t ω => B t ω) :=
  stronglyAdapted_nullAugmentedFiltration (completionFiltration ℱ P) P.completion _
    (completionFiltration_stronglyAdapted ℱ P B hBa)

/-- The original Brownian law persists on the completed space. -/
theorem completedPrefixDriver_isBrownian {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B) :
    IsBrownianReal (fun t ω => B t ω) P.completion :=
  completion_isBrownianReal P B hB (fun t => ((hBa t).mono (ℱ.le t)).measurable)

/-- Brownian increments remain independent of the completed past. -/
theorem completedPrefixDriver_increment_indep {B : ℝ≥0 → Ω → ℝ}
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun (ω : NullMeasurableSpace Ω P) => B t ω-B s ω) inferInstance)
      (completedPrefixFiltration ℱ P s) P.completion :=
  indep_nullAugmentation_of_absolutelyContinuous Measure.AbsolutelyContinuous.rfl _ _
    (completionFiltration_increment_indep ℱ P B hind s t hst)

variable [IsProbabilityMeasure P]

open MatrixBougerol.CanonicalItoLeftSum MatrixBougerol.InitiallyKnownItoReversal in
/-- Completion preserves the actual continuous local integral. The two
versions are limits in the same outer measure of the same left sums. -/
theorem continuousLocalIto_completedPrefixFiltration_agreement
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P.completion, ∀ t,
      continuousLocalIto hB ℱ hBa hind K hKa hKc t ω =
        @continuousLocalIto (NullMeasurableSpace Ω P) inferInstance P.completion
          (completion_probability P) (fun s f => B s f) (completedPrefixDriver_isBrownian hB hBa)
          (completedPrefixFiltration ℱ P) (completedPrefixFiltration_adapted (P := P) hBa)
          (completedPrefixDriver_increment_indep hind) (fun s f => K s f)
          (completedPrefixFiltration_adapted (P := P) hKa) hKc t ω := by
  have : IsProbabilityMeasure P.completion := completion_probability P
  let J := continuousLocalIto hB ℱ hBa hind K hKa hKc
  let Bc (s : ℝ≥0) (ω : NullMeasurableSpace Ω P) := B s ω
  let Kc (s : ℝ≥0) (ω : NullMeasurableSpace Ω P) := K s ω
  let ℱc := completedPrefixFiltration ℱ P
  have hBc : IsBrownianReal Bc P.completion := completedPrefixDriver_isBrownian hB hBa
  have hBca : StronglyAdapted ℱc Bc := completedPrefixFiltration_adapted (P := P) hBa
  have hindc := completedPrefixDriver_increment_indep hind
  have hKca : StronglyAdapted ℱc Kc := completedPrefixFiltration_adapted (P := P) hKa
  have hKcc : ∀ᵐ ω ∂P.completion, Continuous (fun t => Kc t ω) := hKc
  let Jc := continuousLocalIto (P := P.completion) (B := Bc) hBc ℱc hBca hindc Kc hKca hKcc
  have hAt (t : ℝ≥0) : J t =ᵐ[P.completion] Jc t := by
    have hRaw : TendstoInMeasure P.completion (randomLeftSum Bc Kc t) atTop (J t) :=
      continuousLocalIto_leftSum_tendstoInMeasure hB ℱ hBa hind K hKa hKc t
    have hCompleted : TendstoInMeasure P.completion (randomLeftSum Bc Kc t) atTop (Jc t) :=
      continuousLocalIto_leftSum_tendstoInMeasure (P := P.completion) (B := Bc)
        hBc ℱc hBca hindc Kc hKca hKcc t
    exact tendstoInMeasure_ae_unique hRaw hCompleted
  let u := TopologicalSpace.denseSeq ℝ≥0
  have hu := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have hDense := ae_all_iff.mpr fun k => hAt (u k)
  have hJ : ∀ᵐ ω ∂P.completion, Continuous (fun t => J t ω) :=
    (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1
  have hJc : ∀ᵐ ω ∂P.completion, Continuous (fun t => Jc t ω) :=
    (continuousLocalIto_spec (P := P.completion) (B := Bc) hBc ℱc hBca hindc Kc hKca hKcc).2.1
  filter_upwards [hDense,hJ,hJc] with ω hd hj hjc t
  exact congrFun (hu.equalizer hj hjc (funext hd)) t

variable {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0,ℝ)} {r : Ω → ℝ≥0}

/-- Complete a reflected prefix without changing its path, coefficients,
wall data or Stieltjes regulators. -/
def ReflectedPrefixEquation.complete (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper r) :
    @ReflectedPrefixEquation (NullMeasurableSpace Ω P) inferInstance P.completion
      (completion_probability P) (fun t ω => B t ω) (completedPrefixDriver_isBrownian hB hBa)
      (completedPrefixFiltration ℱ P) (completedPrefixFiltration_adapted (P := P) hBa)
      (completedPrefixDriver_increment_indep hind) σ b lower upper r := by
  letI : IsProbabilityMeasure P.completion := completion_probability P
  exact {
    path := S.path
    noise := S.noise
    drift := S.drift
    lowerPush := S.lowerPush
    upperPush := S.upperPush
    adapted := completedPrefixFiltration_adapted (P := P) S.adapted
    continuous_path := S.continuous_path
    continuous_lower := S.continuous_lower
    continuous_upper := S.continuous_upper
    lower_zero := S.lower_zero
    upper_zero := S.upper_zero
    regulator_adapted := completedPrefixFiltration_adapted (P := P) S.regulator_adapted
    lower_bound := S.lower_bound
    upper_bound := S.upper_bound
    lower_contact := S.lower_contact
    upper_contact := S.upper_contact
    noise_adapted := completedPrefixFiltration_adapted (P := P) S.noise_adapted
    noise_continuous := S.noise_continuous
    drift_adapted := completedPrefixFiltration_adapted (P := P) S.drift_adapted
    drift_continuous := S.drift_continuous
    drift_integrable := S.drift_integrable
    noise_prefix := S.noise_prefix
    drift_prefix := S.drift_prefix
    integral_equation := by
      have hEq := continuousLocalIto_completedPrefixFiltration_agreement hB hBa hind
        S.noise S.noise_adapted S.noise_continuous
      filter_upwards [S.integral_equation,hEq] with ω hs he t ht
      exact (hs t ht).trans (he t) }

/-- Complete a ranked prefix while retaining its actual upper Brownian
drivers, path, and both genuine ranked-wall support conditions. -/
def SuppliedRankedReflectedPrefix.complete {ι κ : Type*} [LT κ]
    {D : ι → ℝ≥0 → Ω → ℝ} {hD : ∀ i, IsBrownianReal (D i) P}
    {hDa : ∀ i, StronglyAdapted ℱ (D i)}
    {hindD : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => D i t ω-D i s ω) inferInstance) (ℱ s) P}
    {w : InterlacingWallIndices ι κ} {X : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → κ → ℝ}
    (S : SuppliedRankedReflectedPrefix P D hD ℱ hDa hindD σ b w X Y r) :
    @SuppliedRankedReflectedPrefix (NullMeasurableSpace Ω P) ι κ _ inferInstance P.completion
      (completion_probability P) (fun i t ω => D i t ω)
      (fun i => completedPrefixDriver_isBrownian (hD i) (hDa i))
      (completedPrefixFiltration ℱ P) (fun i => completedPrefixFiltration_adapted (P := P) (hDa i))
      (fun i => completedPrefixDriver_increment_indep (hindD i)) σ b w X Y r := by
  letI : IsProbabilityMeasure P.completion := completion_probability P
  exact {
    lower := S.lower
    upper := S.upper
    equation := fun i => (S.equation i).complete
    path_eq := S.path_eq
    lower_rank := S.lower_rank
    upper_rank := S.upper_rank }

end Completion
end InterlacingDiffusions.Stochastic
