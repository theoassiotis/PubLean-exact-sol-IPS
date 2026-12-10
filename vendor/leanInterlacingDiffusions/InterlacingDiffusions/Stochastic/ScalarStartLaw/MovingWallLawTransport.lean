module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallPicardLaw
public import InterlacingDiffusions.Stochastic.ReflectedYWApproximationFamily
public import InterlacingDiffusions.Stochastic.PrefixCoefficientCongruence
public import InterlacingDiffusions.Stochastic.CompactInterlacingPrefixScalar
public import InterlacingDiffusions.Stochastic.CompactReflectedClock
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedDualClock
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedStages
public import InterlacingDiffusions.Analysis.ScalarDiffusionClock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PathLaw
public import LaguerreEvolution.Internal.ClosedExitStoppingApproximation
public import MatrixBougerol.PicardLawTransportBrownian
public import Mathlib.Probability.IdentDistribIndep

/-! Transport a reflected Picard step together with its actual moving
walls and Brownian driver. This is a local step toward law uniqueness
for solutions supplied on different filtered probability spaces. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection
open MatrixBougerol.JointInMeasureConvergence
open MatrixBougerol.CanonicalItoLawTransport MatrixBougerol.PicardLawTransportMaps

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open InterlacingDiffusions.Stochastic.ScalarWeakLaw (RealPath)
private abbrev DataObservations := ℝ≥0 ⊕ (ℝ≥0 ⊕ ℝ≥0)

private def readGlobalData (d : GlobalData) (j : DataObservations) : ℝ :=
  Sum.elim d.input (Sum.elim d.lower d.upper) j

private theorem readGlobalData_measurable : Measurable readGlobalData := by
  apply Measurable.of_eval
  rintro (t | t | t)
  · exact (ContinuousMap.measurable_eval t).comp (measurable_fst.comp measurable_subtype_coe)
  · exact (ContinuousMap.measurable_eval t).comp
      (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe))
  · exact (ContinuousMap.measurable_eval t).comp
      (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))

private theorem readGlobalData_comap :
    MeasurableSpace.comap readGlobalData inferInstance =
      (inferInstance : MeasurableSpace GlobalData) := by
  apply le_antisymm readGlobalData_measurable.comap_le
  let m₀ : MeasurableSpace GlobalData := inferInstance
  let m := MeasurableSpace.comap readGlobalData inferInstance
  have hEval : Measurable[m] readGlobalData := Measurable.of_comap_le le_rfl
  have hid : @Measurable GlobalData GlobalData m m₀ id := by
    let : MeasurableSpace GlobalData := m
    have hI : Measurable (fun d : GlobalData => d.val.1) := ContinuousMap.measurable_iff_eval.mpr
      fun t => (measurable_pi_apply ((.inl t) : DataObservations)).comp hEval
    have hL : Measurable (fun d : GlobalData => d.val.2.1) := ContinuousMap.measurable_iff_eval.mpr
      fun t => (measurable_pi_apply ((.inr (.inl t)) : DataObservations)).comp hEval
    have hU : Measurable (fun d : GlobalData => d.val.2.2) := ContinuousMap.measurable_iff_eval.mpr
      fun t => (measurable_pi_apply ((.inr (.inr t)) : DataObservations)).comp hEval
    change @Measurable GlobalData GlobalData m m₀ (fun d => ⟨d.val,d.property⟩)
    exact (hI.prodMk (hL.prodMk hU)).subtype_mk
  have hl := hid.comap_le
  rw [MeasurableSpace.comap_id] at hl
  exact hl

/-- The whole evaluation law of admissible reflection data determines the
law of the genuine continuous reflection input, including moving walls. -/
private theorem identDistrib_globalReflectionData_of_evaluations
    {Ω Ω' A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A]
    {P : Measure Ω} {Q : Measure Ω'} [P.IsComplete] [Q.IsComplete]
    {F : Ω → A} {G : Ω' → A} {D : Ω → GlobalData} {E : Ω' → GlobalData}
    (h : IdentDistrib (fun ω => (F ω,readGlobalData (D ω)))
      (fun ω => (G ω,readGlobalData (E ω))) P Q) :
    IdentDistrib (fun ω => (F ω,D ω)) (fun ω => (G ω,E ω)) P Q := by
  let extract := Prod.map (id : A → A) readGlobalData
  have hm : Measurable extract := measurable_id.prodMap readGlobalData_measurable
  have hComap : MeasurableSpace.comap extract inferInstance =
      (inferInstance : MeasurableSpace (A × GlobalData)) := by
    rw [Prod.instMeasurableSpace, MeasurableSpace.comap_prodMap,
      MeasurableSpace.comap_id, readGlobalData_comap]
    rfl
  have hD : Measurable (fun ω => (F ω,D ω)) := by
    apply Measurable.of_comap_le
    have he := congrArg (MeasurableSpace.comap (fun ω => (F ω,D ω))) hComap.symm
    rw [MeasurableSpace.comap_comp] at he
    exact he.trans_le h.aemeasurable_fst.nullMeasurable.measurable_of_complete.comap_le
  have hE : Measurable (fun ω => (G ω,E ω)) := by
    apply Measurable.of_comap_le
    have he := congrArg (MeasurableSpace.comap (fun ω => (G ω,E ω))) hComap.symm
    rw [MeasurableSpace.comap_comp] at he
    exact he.trans_le h.aemeasurable_snd.nullMeasurable.measurable_of_complete.comap_le
  refine ⟨hD.aemeasurable,hE.aemeasurable,?_⟩
  apply Measure.ext
  intro S hS
  have hS' : MeasurableSet[MeasurableSpace.comap extract inferInstance] S := hComap.symm ▸ hS
  obtain ⟨U,hU,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS'
  rw [Measure.map_apply hD (hm hU), Measure.map_apply hE (hm hU)]
  exact ((Measure.map_apply_of_aemeasurable h.aemeasurable_fst hU).symm.trans
    (congrArg (fun μ : Measure (A × (DataObservations → ℝ)) => μ U) h.map_eq)).trans
    (Measure.map_apply_of_aemeasurable h.aemeasurable_snd hU)

abbrev MovingWallHistory (κ : Type*) := (κ → ℝ) × (RealPath × (RealPath × RealPath))
private abbrev HistoryCoordinate (κ : Type*) := κ ⊕ DataObservations
private abbrev StepObservations (κ : Type*) := (Unit × ℝ≥0) ⊕ HistoryCoordinate κ

private def historyEval {κ : Type*} (p : MovingWallHistory κ) (j : HistoryCoordinate κ) : ℝ :=
  Sum.elim p.1 (Sum.elim p.2.1 (Sum.elim p.2.2.1 p.2.2.2)) j

private def moveInput {κ : Type*} (driver : ℝ≥0 → κ) (σ : ℝ → ℝ) (p : MovingWallHistory κ) :
    (Unit → ℝ≥0 → ℝ) × (Unit → ℝ≥0 → ℝ) × (HistoryCoordinate κ → ℝ) :=
  (fun _ t => p.1 (driver t),fun _ t => σ (p.2.2.2 t),historyEval p)

private theorem moveInput_measurable {κ : Type*} (driver : ℝ≥0 → κ)
    (σ : ℝ → ℝ) (hσ : Continuous σ) :
    Measurable (moveInput driver σ) := by
  have hX : Measurable (fun p : MovingWallHistory κ => p.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  refine (Measurable.of_eval fun _ => Measurable.of_eval fun t =>
    (measurable_pi_apply (driver t)).comp measurable_fst).prodMk
    ((Measurable.of_eval fun _ => Measurable.of_eval fun t =>
      hσ.measurable.comp ((measurable_pi_apply t).comp hX)).prodMk ?_)
  apply Measurable.of_eval
  rintro (t | t | t | t)
  · exact (measurable_pi_apply t).comp measurable_fst
  · exact (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  · exact (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  · exact (measurable_pi_apply t).comp hX

private def previous {κ : Type*} (f : StepObservations κ → ℝ) (t : ℝ≥0) : ℝ :=
  f (.inr (.inr (.inr (.inr t))))

private def readStep {κ : Type*} (b : ℝ → ℝ)
    (f : StepObservations κ → ℝ) : (κ → ℝ) × (DataObservations → ℝ) :=
  (fun t => f (.inr (.inl t)), Sum.elim
    (fun t => previous f 0 +
      adaptedTimePrimitive (fun s g => b (previous g s)) t f + f (.inl ((),t)))
    (Sum.elim (fun t => f (.inr (.inr (.inl t)))) (fun t => f (.inr (.inr (.inr (.inl t)))))))

private theorem readStep_measurable {κ : Type*} (b : ℝ → ℝ) (hb : Continuous b) :
    Measurable (readStep (κ := κ) b) := by
  refine (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk ?_
  apply Measurable.of_eval
  rintro (t | t | t)
  · apply Measurable.add _ (measurable_pi_apply _)
    apply (measurable_pi_apply _).add
    apply Measurable.limsup
    intro n
    apply Finset.measurable_fun_sum
    intro i hi
    exact (hb.measurable.comp (measurable_pi_apply _)).mul_const _
  · exact measurable_pi_apply _
  · exact measurable_pi_apply _

/-- A genuine Picard step preserves the joint law of driver and moving
walls with the new solution iterate. Adaptedness is on the original
filtrations on both sides. -/
theorem movingWallPicard_step_identDistrib
    {Ω Ω' κ : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [P.IsComplete] [Q.IsComplete] {B : ℝ≥0 → Ω → ℝ} {C : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hC : IsBrownianReal C Q) (𝒢 : Filtration ℝ≥0 mΩ')
    (hCa : StronglyAdapted 𝒢 C)
    (hinc : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => C t ω-C s ω) inferInstance) (𝒢 s) Q)
    (driver : ℝ≥0 → κ) (W : Ω → κ → ℝ) (W' : Ω' → κ → ℝ)
    (hW : ∀ ω t, W ω (driver t) = B t ω)
    (hW' : ∀ ω t, W' ω (driver t) = C t ω)
    (σ b : ℝ → ℝ) (hσ : Continuous σ) (hb : Continuous b)
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted 𝒢 Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
    (D : Ω → GlobalData) (E : Ω' → GlobalData)
    (hD : ∀ᵐ ω ∂P, ∀ t, (D ω).input t = X 0 ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω)) +
      continuousLocalIto hB ℱ hBa hind (fun t ω => σ (X t ω))
        (fun t => hσ.comp_stronglyMeasurable (hXa t)) (hXc.mono fun _ hc => hσ.comp hc) t ω)
    (hE : ∀ᵐ ω ∂Q, ∀ t, (E ω).input t = Y 0 ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω)) +
      continuousLocalIto hC 𝒢 hCa hinc (fun t ω => σ (Y t ω))
        (fun t => hσ.comp_stronglyMeasurable (hYa t)) (hYc.mono fun _ hc => hσ.comp hc) t ω)
    (hLaw : IdentDistrib
      (fun ω => (W ω,(fun t => (D ω).lower t),(fun t => (D ω).upper t),(fun t => X t ω)))
      (fun ω => (W' ω,(fun t => (E ω).lower t),(fun t => (E ω).upper t),(fun t => Y t ω))) P Q) :
    IdentDistrib
      (fun ω => (W ω,(fun t => (D ω).lower t),(fun t => (D ω).upper t),
        (fun t => additiveReflectedPath D t ω)))
      (fun ω => (W' ω,(fun t => (E ω).lower t),(fun t => (E ω).upper t),
        (fun t => additiveReflectedPath E t ω))) P Q := by
  let K := fun t ω => σ (X t ω)
  let L := fun t ω => σ (Y t ω)
  let aX : StronglyAdapted ℱ K := fun t => hσ.comp_stronglyMeasurable (hXa t)
  let aY : StronglyAdapted 𝒢 L := fun t => hσ.comp_stronglyMeasurable (hYa t)
  let cX := hXc.mono fun _ hc => hσ.comp hc
  let cY := hYc.mono fun _ hc => hσ.comp hc
  let RX (i : HistoryCoordinate κ) (ω : Ω) :=
    historyEval (W ω,(fun t => (D ω).lower t),(fun t => (D ω).upper t),(fun t => X t ω)) i
  let RY (i : HistoryCoordinate κ) (ω : Ω') :=
    historyEval (W' ω,(fun t => (E ω).lower t),(fun t => (E ω).upper t),(fun t => Y t ω)) i
  have hInput := hLaw.comp (moveInput_measurable driver σ hσ)
  have hWb : (fun ω _ t => W ω (driver t)) = (fun ω (_ : Unit) t => B t ω) := by
    funext ω i t
    exact hW ω t
  have hWc : (fun ω _ t => W' ω (driver t)) = (fun ω (_ : Unit) t => C t ω) := by
    funext ω i t
    exact hW' ω t
  have hInput' : IdentDistrib (fun ω => ((fun (_ : Unit) t => B t ω),(fun (_ : Unit) t => K t ω),fun i => RX i ω))
      (fun ω => ((fun (_ : Unit) t => C t ω),(fun (_ : Unit) t => L t ω),fun i => RY i ω)) P Q := by
    change IdentDistrib (fun ω => ((fun (_ : Unit) t => W ω (driver t)),(fun (_ : Unit) t => K t ω),fun i => RX i ω))
      (fun ω => ((fun (_ : Unit) t => W' ω (driver t)),(fun (_ : Unit) t => L t ω),fun i => RY i ω)) P Q at hInput
    have hLeft := congrArg (fun f => fun ω => (f ω,(fun (_ : Unit) t => K t ω),fun i => RX i ω)) hWb
    have hRight := congrArg (fun f => fun ω => (f ω,(fun (_ : Unit) t => L t ω),fun i => RY i ω)) hWc
    rw [hLeft,hRight] at hInput
    exact hInput
  have hi := continuousLocalIto_joint_path_identDistrib
    (fun _ : Unit => hB) ℱ (fun _ => hBa) (fun _ => hind)
    (fun _ : Unit => hC) 𝒢 (fun _ => hCa) (fun _ => hinc)
    (fun _ => K) (fun _ => aX) (fun _ => cX)
    (fun _ => L) (fun _ => aY) (fun _ => cY) RX RY
    hInput'
  have ho := hi.comp (readStep_measurable b hb)
  let XD := fun ω => (W ω,readGlobalData (D ω))
  let YE := fun ω => (W' ω,readGlobalData (E ω))
  have hoX : (fun ω => readStep b
      (fun z => itoObservation (fun _ : Unit => hB) ℱ (fun _ => hBa) (fun _ => hind)
        (fun _ => K) (fun _ => aX) (fun _ => cX) RX z ω)) =ᵐ[P] XD := by
    filter_upwards [hD,hXc] with ω hd hc
    refine Prod.ext rfl ?_
    funext i
    rcases i with t | t | t
    · change X 0 ω + adaptedTimePrimitive (fun s ω => b (X s ω)) t ω +
        continuousLocalIto hB ℱ hBa hind K aX cX t ω = (D ω).input t
      rw [adaptedTimePrimitive_eq_integral (fun s ω => b (X s ω)) ω (hb.comp hc),hd t]
    · rfl
    · rfl
  have hoY : (fun ω => readStep b
      (fun z => itoObservation (fun _ : Unit => hC) 𝒢 (fun _ => hCa) (fun _ => hinc)
        (fun _ => L) (fun _ => aY) (fun _ => cY) RY z ω)) =ᵐ[Q] YE := by
    filter_upwards [hE,hYc] with ω he hc
    refine Prod.ext rfl ?_
    funext i
    rcases i with t | t | t
    · change Y 0 ω + adaptedTimePrimitive (fun s ω => b (Y s ω)) t ω +
        continuousLocalIto hC 𝒢 hCa hinc L aY cY t ω = (E ω).input t
      rw [adaptedTimePrimitive_eq_integral (fun s ω => b (Y s ω)) ω (hb.comp hc),he t]
    · rfl
    · rfl
  have hRaw := (IdentDistrib.of_ae_eq ho.aemeasurable_fst hoX).symm.trans
    (ho.trans (IdentDistrib.of_ae_eq ho.aemeasurable_snd hoY))
  have hCont := identDistrib_globalReflectionData_of_evaluations hRaw
  let f := fun z : (κ → ℝ) × GlobalData => (z.1,(fun t => z.2.lower t),(fun t => z.2.upper t),
    (fun t => globalMap z.2 t))
  have hf : Measurable f := by
    refine measurable_fst.prodMk
      ((Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp ?_).prodMk
        ((Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp ?_).prodMk
          (Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp
            (measurable_globalMap.comp measurable_snd))))
    · exact measurable_fst.comp (measurable_snd.comp (measurable_subtype_coe.comp measurable_snd))
    · exact measurable_snd.comp (measurable_snd.comp (measurable_subtype_coe.comp measurable_snd))
  exact hCont.comp hf

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}

/-- The genuine moving-wall prefix and the convergent iterates producing it.
Every iterate carries the canonical input of the actual reflected map. -/
structure MovingWallPicardPrefix
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (hσ : Continuous σ) (l u : Ω → C(ℝ≥0,ℝ)) (T : ℝ≥0) (ξ : Ω → ℝ) where
  solution : ReflectedPrefixEquation P B hB ℱ hBa hind σ b
    l u (fun _ => T)
  initial : ∀ ω, solution.path 0 ω = ξ ω
  continuous_path : ∀ ω, Continuous (fun t => solution.path t ω)
  path_mem : ∀ ω t, solution.path t ω ∈ Icc (l ω (min t T)) (u ω (min t T))
  iterate : ℕ → ℝ≥0 → Ω → ℝ
  data : ℕ → Ω → GlobalData
  iterate_zero : iterate 0 = fun _ => ξ
  iterate_initial : ∀ n ω, iterate n 0 ω = ξ ω
  iterate_succ : ∀ n, iterate (n+1) = additiveReflectedPath (data n)
  iterate_adapted : ∀ n, StronglyAdapted ℱ (iterate n)
  iterate_continuous : ∀ n ω, Continuous (fun t => iterate n t ω)
  data_walls : ∀ n ω, (data n ω).lower = stoppedContinuous (l ω) T ∧
    (data n ω).upper = stoppedContinuous (u ω) T
  data_input : ∀ᵐ ω ∂P, ∀ n t, (data n ω).input t = iterate n 0 ω +
    (∫ r in Ioc (0 : ℝ) (t : ℝ), b (iterate n r.toNNReal ω)) +
    continuousLocalIto hB ℱ hBa hind (fun s ω => σ (iterate n s ω))
      (fun s => hσ.comp_stronglyMeasurable (iterate_adapted n s))
      (Eventually.of_forall fun ω => hσ.comp (iterate_continuous n ω)) t ω
  iterate_limit : ∀ᵐ ω ∂P, ∀ t ≤ T, Tendsto (fun n => iterate n t ω) atTop
    (𝓝 (solution.path t ω))

/-- The existing actual Picard construction with separated continuous barriers
provides the source witnesses and path convergence on any finite cap. -/
theorem exists_movingWallPicardPrefix
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (σ b : ℝ → ℝ) (Lσ Lb Cσ Cb : ℝ≥0)
    (hσ : LipschitzWith Lσ σ) (hb : LipschitzWith Lb b)
    (hσb : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ)) (hbb : ∀ z, ‖b z‖ ≤ (Cb : ℝ))
    (T : ℝ≥0) (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P)
    (l u : Ω → C(ℝ≥0,ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (hsep : ∀ ω t, t ≤ T → l ω t < u ω t)
    (hξl : ∀ ω, l ω 0 ≤ ξ ω) (hξu : ∀ ω, ξ ω ≤ u ω 0)
    (bound : Ω → ℝ) (hbound₂ : MemLp bound 2 P)
    (hbound : ∀ ω t, t ≤ T → ‖l ω t‖ + ‖u ω t‖ ≤ bound ω) :
    Nonempty (MovingWallPicardPrefix P B hB ℱ hBa hind σ b hσ.continuous l u T ξ) := by
  obtain ⟨D,J,hwall,hXa,hnet,hinit,_,_,hJc,_,heq,hraw,X,Dk,Jk,hX0,hXsucc,hXka,hXkc,hXk0,
    hwallk,hDkin,hJkc,hJkt,hLim⟩ :=
    exists_bounded_lipschitz_reflected_on_arbitrary_prefix_with_picard
      hB ℱ hBa hind hnull b σ Lb Lσ Cb Cσ hb hσ hbb hσb ξ hξa hξ2
      l u hl hu T hsep hξl hξu bound hbound₂ hbound
  have hrec : ∀ᵐ ω ∂P, ∀ t, t ≤ T → additiveReflectedPath D t ω - additiveReflectedPath D 0 ω -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath D r.toNNReal ω)) -
      (additiveReflectedLower D ω t - additiveReflectedUpper D ω t) = J t ω := by
    filter_upwards [heq] with ω h t ht
    rw [hinit ω]
    linarith only [h t ht]
  let S := reflectedPrefixEquationOfBoundedNoiseData (hB := hB) b σ hb.continuous hσ.continuous Cσ
    l u T D (fun _ _ => hσb _) hwall hXa hnet J hJc hrec hraw
  have hmem : ∀ ω t, S.path t ω ∈ Icc (l ω (min t T)) (u ω (min t T)) := by
    intro ω t
    have hL := (globalSolution (D ω)).lower_bound t
    have hU := (globalSolution (D ω)).upper_bound t
    change (D ω).lower t ≤ S.path t ω at hL
    change S.path t ω ≤ (D ω).upper t at hU
    exact ⟨by simpa only [(hwall ω).1,stoppedContinuous_apply] using hL,
      by simpa only [(hwall ω).2,stoppedContinuous_apply] using hU⟩
  have hJk (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, Jk n t ω =
      continuousLocalIto hB ℱ hBa hind (fun s ω => σ (X n s ω))
        (fun s => hσ.continuous.comp_stronglyMeasurable (hXka n s))
        (Eventually.of_forall fun ω => hσ.continuous.comp (hXkc n ω)) t ω := by
    let K := fun s ω => σ (X n s ω)
    have hKa : StronglyAdapted ℱ K := fun s => hσ.continuous.comp_stronglyMeasurable (hXka n s)
    have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
      Eventually.of_forall fun ω => hσ.continuous.comp (hXkc n ω)
    have hcan := (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1
    apply continuous_process_indistinguishable _ _ (hJkc n) hcan
    intro t
    have hc := continuousLocalIto_bounded_prefix_terminal_agreement (hB := hB)
      K hKa hKc Cσ (Eventually.of_forall fun _ _ => hσb _) (Jk n) (hJkc n) t
      (fun s _ => hJkt n s)
    exact hc.mono fun _ h => (h t le_rfl).symm
  refine ⟨⟨S,hinit,(fun ω => (globalMap (D ω)).continuous),hmem,X,Dk,hX0,hXk0,hXsucc,hXka,hXkc,
    hwallk,?_,hLim⟩⟩
  filter_upwards [hDkin,ae_all_iff.mpr hJk] with ω hd hj n t
  rw [hd n t,hj n t,hXk0 n ω]


variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {𝒢 : Filtration ℝ≥0 mΩ'} {C : ℝ≥0 → Ω' → ℝ}
  {hC : IsBrownianReal C Q} {hCa : StronglyAdapted 𝒢 C}
  {hinc : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => C t ω-C s ω) inferInstance) (𝒢 s) Q}
  {σ b : ℝ → ℝ} {hσ : Continuous σ} {T : ℝ≥0}
  {l u : Ω → C(ℝ≥0,ℝ)} {l' u' : Ω' → C(ℝ≥0,ℝ)}
  {ξ : Ω → ℝ} {η : Ω' → ℝ}

def movingWallHistory
    {S κ : Type*} (T : ℝ≥0) (W : S → κ → ℝ) (l u : S → C(ℝ≥0,ℝ))
    (X : ℝ≥0 → S → ℝ) (ω : S) : MovingWallHistory κ :=
  (W ω,(fun t => l ω (min t T)),(fun t => u ω (min t T)),fun t => X t ω)

private def historyCap {κ : Type*} (T : ℝ≥0) (p : MovingWallHistory κ) : HistoryCoordinate κ → ℝ :=
  historyEval (p.1,p.2.1,p.2.2.1,fun t => p.2.2.2 (min t T))

private theorem historyCap_measurable {κ : Type*} (T : ℝ≥0) : Measurable (historyCap (κ := κ) T) := by
  apply Measurable.of_eval
  rintro (t | t | t | t)
  · exact (measurable_pi_apply t).comp measurable_fst
  · exact (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  · exact (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  · exact (measurable_pi_apply (min t T)).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))

private def decodeHistory {κ : Type*} (f : HistoryCoordinate κ → ℝ) : MovingWallHistory κ :=
  ((fun t => f (.inl t)), (fun t => f (.inr (.inl t))),
    (fun t => f (.inr (.inr (.inl t)))), (fun t => f (.inr (.inr (.inr t)))))

private theorem decodeHistory_measurable {κ : Type*} : Measurable (decodeHistory (κ := κ)) :=
  (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
    ((Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
      ((Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
        (Measurable.of_eval fun _ => measurable_pi_apply _)))

/-- Through a finite cap, the law of the actual bounded moving-wall solution
is determined jointly with both stopped walls and the entire Brownian driver. -/
theorem movingWallPicardPrefix_joint_identDistrib
    [P.IsComplete] [Q.IsComplete] {κ : Type*} (hb : Continuous b)
    (driver : ℝ≥0 → κ) (W : Ω → κ → ℝ) (W' : Ω' → κ → ℝ)
    (hW : ∀ ω t, W ω (driver t) = B t ω)
    (hW' : ∀ ω t, W' ω (driver t) = C t ω)
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (hl' : Adapted 𝒢 (fun t ω => l' ω t)) (hu' : Adapted 𝒢 (fun t ω => u' ω t))
    (X : MovingWallPicardPrefix P B hB ℱ hBa hind σ b hσ l u T ξ)
    (Y : MovingWallPicardPrefix Q C hC 𝒢 hCa hinc σ b hσ l' u' T η)
    (hLaw : IdentDistrib
      (fun ω => (W ω,(fun t => l ω (min t T)),(fun t => u ω (min t T)),ξ ω))
      (fun ω => (W' ω,(fun t => l' ω (min t T)),(fun t => u' ω (min t T)),η ω))
      P Q) :
    IdentDistrib (movingWallHistory T W l u (fun t => X.solution.path (min t T)))
      (movingWallHistory T W' l' u' (fun t => Y.solution.path (min t T))) P Q := by
  have hStep (n : ℕ) : IdentDistrib (movingWallHistory T W l u (X.iterate n))
      (movingWallHistory T W' l' u' (Y.iterate n)) P Q := by
    induction n with
    | zero =>
      rw [X.iterate_zero,Y.iterate_zero]
      exact hLaw.comp (u := fun p : (κ → ℝ) × (RealPath × (RealPath × ℝ)) =>
        (p.1,p.2.1,p.2.2.1,fun _ : ℝ≥0 => p.2.2.2))
        (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            (Measurable.of_eval fun _ => measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    | succ n ih =>
      rw [X.iterate_succ,Y.iterate_succ]
      unfold movingWallHistory at ih ⊢
      have hXw (ω : Ω) := X.data_walls n ω
      have hYw (ω : Ω') := Y.data_walls n ω
      have hpre : IdentDistrib
          (fun ω => (W ω,(fun t => (X.data n ω).lower t),
            (fun t => (X.data n ω).upper t),(fun t => X.iterate n t ω)))
          (fun ω => (W' ω,(fun t => (Y.data n ω).lower t),
            (fun t => (Y.data n ω).upper t),(fun t => Y.iterate n t ω))) P Q := by
        simpa only [(hXw _).1,(hXw _).2,(hYw _).1,(hYw _).2,stoppedContinuous_apply] using ih
      simpa only [(hXw _).1,(hXw _).2,(hYw _).1,(hYw _).2,stoppedContinuous_apply]
        using movingWallPicard_step_identDistrib hB ℱ hBa hind hC 𝒢 hCa hinc driver W W' hW hW' σ b hσ hb
          (X.iterate n) (Y.iterate n) (X.iterate_adapted n) (Y.iterate_adapted n)
          (Eventually.of_forall (X.iterate_continuous n)) (Eventually.of_forall (Y.iterate_continuous n))
          (X.data n) (Y.data n) (X.data_input.mono fun _ h => h n)
          (Y.data_input.mono fun _ h => h n) hpre
  let A := fun n ω => historyCap T (movingWallHistory T W l u (X.iterate n) ω)
  let A' := fun n ω => historyCap T (movingWallHistory T W' l' u' (Y.iterate n) ω)
  let F := fun ω => historyCap T (movingWallHistory T W l u X.solution.path ω)
  let F' := fun ω => historyCap T (movingWallHistory T W' l' u' Y.solution.path ω)
  have hAB (n : ℕ) : IdentDistrib (A n) (A' n) P Q := (hStep n).comp (historyCap_measurable T)
  have hFm : Measurable F := by
    apply Measurable.of_eval
    rintro (t | t | t | t)
    · exact hLaw.aemeasurable_fst.fst.eval t |>.nullMeasurable.measurable_of_complete
    · exact (hl (min t T)).mono (ℱ.le _) le_rfl
    · exact (hu (min t T)).mono (ℱ.le _) le_rfl
    · exact ((X.solution.adapted (min t T)).mono (ℱ.le _)).measurable
  have hF'm : Measurable F' := by
    apply Measurable.of_eval
    rintro (t | t | t | t)
    · exact hLaw.aemeasurable_snd.fst.eval t |>.nullMeasurable.measurable_of_complete
    · exact (hl' (min t T)).mono (𝒢.le _) le_rfl
    · exact (hu' (min t T)).mono (𝒢.le _) le_rfl
    · exact ((Y.solution.adapted (min t T)).mono (𝒢.le _)).measurable
  have hF : IdentDistrib F F' P Q := by
    apply identDistrib_of_finite_restrictions _ _ hFm.aemeasurable hF'm.aemeasurable
    intro s
    have hs : Measurable (fun f : HistoryCoordinate κ → ℝ => s.restrict f) :=
      Measurable.of_eval fun i : s => measurable_pi_apply i.1
    have hseq (n : ℕ) := (hAB n).comp hs
    apply MatrixBougerol.IdentDistribInMeasureLimit.identDistrib_of_tendstoInMeasure
      (fun n ω => s.restrict (A n ω)) (fun n ω => s.restrict (A' n ω))
      (fun ω => s.restrict (F ω)) (fun ω => s.restrict (F' ω)) hseq
    · apply tendstoInMeasure_of_tendsto_ae (fun n => (hseq n).aemeasurable_fst.aestronglyMeasurable)
      filter_upwards [X.iterate_limit] with ω hω
      apply tendsto_pi_nhds.mpr
      rintro ⟨t | t | t | t,ht⟩
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact hω (min t T) (min_le_right _ _)
    · apply tendstoInMeasure_of_tendsto_ae (fun n => (hseq n).aemeasurable_snd.aestronglyMeasurable)
      filter_upwards [Y.iterate_limit] with ω hω
      apply tendsto_pi_nhds.mpr
      rintro ⟨t | t | t | t,ht⟩
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact hω (min t T) (min_le_right _ _)
  exact hF.comp decodeHistory_measurable


/-- The actual supplied reflected equation is the finite cap limit in measure
of bounded Lipschitz equations driven by the same Brownian motion and walls. -/
theorem movingWallPrefix_tendstoInMeasure_of_approximants
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u (fun _ => T))
    (hS₀ : S.path 0 =ᵐ[P] ξ)
    (R L Cσ : ℝ≥0) (hb : LipschitzOnWith L b (Icc (-(R : ℝ)) (R : ℝ)))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ Icc (-(R : ℝ)) (R : ℝ), ∀ y ∈ Icc (-(R : ℝ)) (R : ℝ),
      x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hwall : ∀ ω t, t ≤ T → ‖l ω t‖ + ‖u ω t‖ ≤ (R : ℝ))
    (σa : ℕ → ℝ → ℝ) (ha : ∀ n, Continuous (σa n))
    (haB : ∀ n x, ‖σa n x‖ ≤ (Cσ : ℝ))
    (ε : ℕ → ℝ≥0) (hε : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0))
    (happrox : ∀ n, ∀ x ∈ Icc (-(R : ℝ)) (R : ℝ), ‖σa n x - σ x‖ ≤ (ε n : ℝ))
    (A : ∀ n, MovingWallPicardPrefix P B hB ℱ hBa hind (σa n) b (ha n) l u T ξ)
    (t : ℝ≥0) (ht : t ≤ T) :
    TendstoInMeasure P (fun n => (A n).solution.path t) atTop (S.path t) := by
  let D := Icc (-(R : ℝ)) (R : ℝ)
  let U := S.toPrefixSolution
  let V := fun n => (A n).solution.toPrefixSolution
  have hUB : ∀ᵐ ω ∂P, ∀ s, s ≤ T → ‖U.path s ω‖ ≤ (R : ℝ) := by
    filter_upwards [U.lower_bound,U.upper_bound] with ω hl hu s hs
    exact (norm_le_sum_norms_of_between _ _ _ (hl s hs) (hu s hs)).trans (hwall ω s hs)
  have hVB (n : ℕ) : ∀ᵐ ω ∂P, ∀ s, s ≤ T → ‖(V n).path s ω‖ ≤ (R : ℝ) := by
    filter_upwards [(V n).lower_bound,(V n).upper_bound] with ω hl hu s hs
    exact (norm_le_sum_norms_of_between _ _ _ (hl s hs) (hu s hs)).trans (hwall ω s hs)
  have hUD : ∀ᵐ ω ∂P, ∀ s, s ≤ T → U.path s ω ∈ D :=
    hUB.mono fun _ h s hs => abs_le.mp (h s hs)
  have hVD (n : ℕ) : ∀ᵐ ω ∂P, ∀ s, s ≤ T → (V n).path s ω ∈ D :=
    (hVB n).mono fun _ h s hs => abs_le.mp (h s hs)
  have hN (n : ℕ) : ∀ᵐ ω ∂P, ∀ s, s ≤ T →
      ‖(V n).noise s ω - U.noise s ω‖ ≤ ((Cσ + (Cσ + ε 0) : ℝ≥0) : ℝ) := by
    filter_upwards [(V n).noise_prefix,U.noise_prefix,hUD] with ω hv hu hd s hs
    rw [hv s hs,hu s hs]
    have hbound : ‖σ (U.path s ω)‖ ≤ ((Cσ + ε 0 : ℝ≥0) : ℝ) := by
      have ha₀ := haB 0 (U.path s ω)
      have he₀ := happrox 0 (U.path s ω) (hd s hs)
      rw [norm_sub_rev] at he₀
      calc
        _ ≤ ‖σ (U.path s ω) - σa 0 (U.path s ω)‖ + ‖σa 0 (U.path s ω)‖ := by
          simpa only [sub_add_cancel] using
            norm_add_le (σ (U.path s ω) - σa 0 (U.path s ω)) (σa 0 (U.path s ω))
        _ ≤ _ := by exact_mod_cast (add_le_add he₀ ha₀).trans_eq (add_comm _ _)
    exact (norm_sub_le _ _).trans (by
      simpa only [NNReal.coe_add] using add_le_add (haB n ((V n).path s ω)) hbound)
  have hinit (n : ℕ) : (∫ ω, |(V n).path 0 ω - U.path 0 ω| ∂P) = 0 := by
    calc
      _ = ∫ _ω : Ω, (0 : ℝ) ∂P := by
        apply integral_congr_ae
        filter_upwards [(A n).solution.auxiliaryPath_zero,S.auxiliaryPath_zero,hS₀] with ω ha hs h0
        change |(A n).solution.auxiliaryPath 0 ω - S.auxiliaryPath 0 ω| = 0
        rw [ha,hs,(A n).initial,h0,sub_self,abs_zero]
      _ = 0 := integral_zero Ω ℝ
  have hL1 : Tendsto (fun n => ∫ ω, |(V n).path t ω - U.path t ω| ∂P) atTop (𝓝 0) := by
    let F := hρ.testFamilyOn σ D K hnoise
    apply tendsto_order.mpr
    refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
      (integral_nonneg fun _ => abs_nonneg _),?_⟩
    intro δ hδ
    obtain ⟨k,τ,hτ,hsmall⟩ := approximateYW_two_scale_small F L T δ hδ
    have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
    filter_upwards [hε.eventually (gt_mem_nhds hτ')] with n hn
    have hbound := approximate_reflected_prefix_l1_bound (V n) U F
      R R (Cσ + (Cσ + ε 0)) (hVB n) hUB (hN n) (hVD n) hUD
      (ε n) 0 (happrox n) (fun x _ => by simp) L hb k T t le_rfl ht
    rw [hinit n,zero_add] at hbound
    have hA : 0 ≤ (F.error k : ℝ) + (approximateYWCorrection F k (ε n) 0 : ℝ) * T := by positivity
    have hexp : Real.exp ((L : ℝ) * (t : ℝ)) ≤ Real.exp ((L : ℝ) * (T : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht L.coe_nonneg)
    have hn' : ε n ≤ τ := by exact_mod_cast hn.le
    exact hbound.trans_lt ((mul_le_mul_of_nonneg_left hexp hA).trans_lt (hsmall _ _ hn' bot_le))
  have hVUt : TendstoInMeasure P (fun n => (V n).path t) atTop (U.path t) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have he (n : ℕ) : eLpNorm ((V n).path t - U.path t) 1 P =
        ENNReal.ofReal (∫ ω, |(V n).path t ω - U.path t ω| ∂P) := by
      have hM : AEStronglyMeasurable ((V n).path t - U.path t) P :=
        (((V n).adapted t).mono (ℱ.le t)).aestronglyMeasurable.sub
          ((U.adapted t).mono (ℱ.le t)).aestronglyMeasurable
      have hi : Integrable ((V n).path t - U.path t) P := by
        apply (integrable_const ((R : ℝ) + R)).mono' hM
        filter_upwards [hVB n,hUB] with ω hv hu
        exact (norm_sub_le _ _).trans (add_le_add (hv t ht) (hu t ht))
      rw [eLpNorm_one_eq_lintegral_enorm hM, ← ofReal_integral_norm_eq_lintegral_enorm hi]
      rfl
    simpa only [he,ENNReal.ofReal_zero,Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL1
  exact hVUt.congr (fun n => (A n).solution.auxiliaryPath_prefix.mono fun _ h => h t ht)
    (S.auxiliaryPath_prefix.mono fun _ h => h t ht)


/-- Two supplied reflected equations on different bases have the same joint
finite-cap law with their moving walls and drivers under the general YW modulus.
The common approximating coefficients are constructed from compact continuity. -/
theorem movingWallPrefix_joint_identDistrib_of_modulus
    [P.IsComplete] [Q.IsComplete] {κ : Type*}
    (driver : ℝ≥0 → κ) (W : Ω → κ → ℝ) (W' : Ω' → κ → ℝ)
    (hW : ∀ ω t, W ω (driver t) = B t ω)
    (hW' : ∀ ω t, W' ω (driver t) = C t ω)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hnull' : ∀ N : Set Ω', MeasurableSet N → Q N=0 → MeasurableSet[𝒢 0] N)
    (R Lb Cb : ℝ≥0) (hbL : LipschitzWith Lb b) (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ))
    (hσc : ContinuousOn σ (Icc (-(R : ℝ)) (R : ℝ)))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ Icc (-(R : ℝ)) (R : ℝ), ∀ y ∈ Icc (-(R : ℝ)) (R : ℝ),
      x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (hl' : Adapted 𝒢 (fun t ω => l' ω t)) (hu' : Adapted 𝒢 (fun t ω => u' ω t))
    (hsep : ∀ ω t, t ≤ T → l ω t < u ω t)
    (hsep' : ∀ ω t, t ≤ T → l' ω t < u' ω t)
    (hwall : ∀ ω t, t ≤ T → ‖l ω t‖ + ‖u ω t‖ ≤ (R : ℝ))
    (hwall' : ∀ ω t, t ≤ T → ‖l' ω t‖ + ‖u' ω t‖ ≤ (R : ℝ))
    (hξa : StronglyMeasurable[ℱ 0] ξ) (hηa : StronglyMeasurable[𝒢 0] η)
    (hξl : ∀ ω, l ω 0 ≤ ξ ω) (hξu : ∀ ω, ξ ω ≤ u ω 0)
    (hηl : ∀ ω, l' ω 0 ≤ η ω) (hηu : ∀ ω, η ω ≤ u' ω 0)
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u (fun _ => T))
    (S' : ReflectedPrefixEquation Q C hC 𝒢 hCa hinc σ b l' u' (fun _ => T))
    (hS₀ : S.path 0 =ᵐ[P] ξ) (hS'₀ : S'.path 0 =ᵐ[Q] η)
    (hLaw : IdentDistrib
      (fun ω => (W ω,(fun t => l ω (min t T)),(fun t => u ω (min t T)),ξ ω))
      (fun ω => (W' ω,(fun t => l' ω (min t T)),(fun t => u' ω (min t T)),η ω))
      P Q) :
    IdentDistrib (movingWallHistory T W l u (fun t => S.path (min t T)))
      (movingWallHistory T W' l' u' (fun t => S'.path (min t T))) P Q := by
  obtain ⟨Cσ,σa,La,hLa,hσa,happ⟩ :=
    Analysis.exists_bounded_lipschitz_approximation_sequence_Icc
      σ (-(R : ℝ)) (R : ℝ) (by linarith [R.coe_nonneg]) hσc
  let ε : ℕ → ℝ≥0 := fun i => ⟨1 / (i + 1 : ℝ),by positivity⟩
  have hε : Tendsto (fun i => (ε i : ℝ)) atTop (𝓝 0) :=
    Analysis.coefficientApproximationScale_tendsto
  have hξ₂ := memLp_initial_of_deterministic_wall_bound (P := P) ℱ ξ hξa l u R hξl hξu
    (fun ω => hwall ω 0 bot_le)
  have hη₂ := memLp_initial_of_deterministic_wall_bound (P := Q) 𝒢 η hηa l' u' R hηl hηu
    (fun ω => hwall' ω 0 bot_le)
  let X := fun i => Classical.choice <| exists_movingWallPicardPrefix
    (hB := hB) (hBa := hBa) (hind := hind) hnull (σa i) b (La i) Lb Cσ Cb
    (hLa i) hbL (hσa i) hb T ξ hξa hξ₂ l u hl hu hsep hξl hξu
    (fun _ => (R : ℝ)) (memLp_const _) hwall
  let Y := fun i => Classical.choice <| exists_movingWallPicardPrefix
    (hB := hC) (hBa := hCa) (hind := hinc) hnull' (σa i) b (La i) Lb Cσ Cb
    (hLa i) hbL (hσa i) hb T η hηa hη₂ l' u' hl' hu' hsep' hηl hηu
    (fun _ => (R : ℝ)) (memLp_const _) hwall'
  have hX (t : ℝ≥0) (ht : t ≤ T) :
      TendstoInMeasure P (fun n => (X n).solution.path t) atTop (S.path t) :=
    movingWallPrefix_tendstoInMeasure_of_approximants S hS₀ R Lb Cσ hbL.lipschitzOnWith
      hρ K hnoise hwall σa (fun n => (hLa n).continuous) hσa ε hε happ X t ht
  have hY (t : ℝ≥0) (ht : t ≤ T) :
      TendstoInMeasure Q (fun n => (Y n).solution.path t) atTop (S'.path t) :=
    movingWallPrefix_tendstoInMeasure_of_approximants S' hS'₀ R Lb Cσ hbL.lipschitzOnWith
      hρ K hnoise hwall' σa (fun n => (hLa n).continuous) hσa ε hε happ Y t ht
  let F := fun n ω => historyCap T (movingWallHistory T W l u (X n).solution.path ω)
  let F' := fun n ω => historyCap T (movingWallHistory T W' l' u' (Y n).solution.path ω)
  let G := fun ω => historyCap T (movingWallHistory T W l u S.path ω)
  let G' := fun ω => historyCap T (movingWallHistory T W' l' u' S'.path ω)
  have hF (n : ℕ) : IdentDistrib (F n) (F' n) P Q := by
    have h := movingWallPicardPrefix_joint_identDistrib hbL.continuous driver W W' hW hW' hl hu hl' hu' (X n) (Y n) hLaw
    have hc := h.comp (historyCap_measurable T)
    unfold movingWallHistory at hc
    simpa only [F,F',Function.comp_def,historyCap,movingWallHistory,historyEval,min_assoc,min_self] using hc
  have hGm : Measurable G := by
    apply Measurable.of_eval
    rintro (t | t | t | t)
    · exact hLaw.aemeasurable_fst.fst.eval t |>.nullMeasurable.measurable_of_complete
    · exact (hl (min t T)).mono (ℱ.le _) le_rfl
    · exact (hu (min t T)).mono (ℱ.le _) le_rfl
    · exact ((S.adapted (min t T)).mono (ℱ.le _)).measurable
  have hG'm : Measurable G' := by
    apply Measurable.of_eval
    rintro (t | t | t | t)
    · exact hLaw.aemeasurable_snd.fst.eval t |>.nullMeasurable.measurable_of_complete
    · exact (hl' (min t T)).mono (𝒢.le _) le_rfl
    · exact (hu' (min t T)).mono (𝒢.le _) le_rfl
    · exact ((S'.adapted (min t T)).mono (𝒢.le _)).measurable
  have hG : IdentDistrib G G' P Q := by
    apply identDistrib_of_finite_restrictions _ _ hGm.aemeasurable hG'm.aemeasurable
    intro s
    have hs : Measurable (fun f : HistoryCoordinate κ → ℝ => s.restrict f) :=
      Measurable.of_eval fun i : s => measurable_pi_apply i.1
    have hseq (n : ℕ) := (hF n).comp hs
    apply MatrixBougerol.IdentDistribInMeasureLimit.identDistrib_of_tendstoInMeasure
      (fun n ω => s.restrict (F n ω)) (fun n ω => s.restrict (F' n ω))
      (fun ω => s.restrict (G ω)) (fun ω => s.restrict (G' ω)) hseq
    · apply finite_pi_tendstoInMeasure
      · intro i n
        exact ((hF n).aemeasurable_fst.eval i.1).aestronglyMeasurable
      · rintro ⟨t | t | t | t,ht⟩
        · exact tendstoInMeasure_of_tendsto_ae (fun _ => (hLaw.aemeasurable_fst.fst.eval t).aestronglyMeasurable)
            (Eventually.of_forall fun _ => tendsto_const_nhds)
        · exact tendstoInMeasure_of_tendsto_ae
            (fun _ => ((hl (min t T)).mono (ℱ.le _) le_rfl).aestronglyMeasurable)
            (Eventually.of_forall fun _ => tendsto_const_nhds)
        · exact tendstoInMeasure_of_tendsto_ae
            (fun _ => ((hu (min t T)).mono (ℱ.le _) le_rfl).aestronglyMeasurable)
            (Eventually.of_forall fun _ => tendsto_const_nhds)
        · exact hX (min t T) (min_le_right _ _)
    · apply finite_pi_tendstoInMeasure
      · intro i n
        exact ((hF n).aemeasurable_snd.eval i.1).aestronglyMeasurable
      · rintro ⟨t | t | t | t,ht⟩
        · exact tendstoInMeasure_of_tendsto_ae (fun _ => (hLaw.aemeasurable_snd.fst.eval t).aestronglyMeasurable)
            (Eventually.of_forall fun _ => tendsto_const_nhds)
        · exact tendstoInMeasure_of_tendsto_ae
            (fun _ => ((hl' (min t T)).mono (𝒢.le _) le_rfl).aestronglyMeasurable)
            (Eventually.of_forall fun _ => tendsto_const_nhds)
        · exact tendstoInMeasure_of_tendsto_ae
            (fun _ => ((hu' (min t T)).mono (𝒢.le _) le_rfl).aestronglyMeasurable)
            (Eventually.of_forall fun _ => tendsto_const_nhds)
        · exact hY (min t T) (min_le_right _ _)
  exact hG.comp decodeHistory_measurable


/-- Joint finite-cap law uniqueness for the original coefficients on a compact
interval. The wall paths, both driver histories and any other encoded observations
in the input laws are retained. The supplied reflected equations stay literal. -/
theorem movingWallPrefix_joint_identDistrib_on_Icc
    [P.IsComplete] [Q.IsComplete] {κ : Type*}
    (driver : ℝ≥0 → κ) (W : Ω → κ → ℝ) (W' : Ω' → κ → ℝ)
    (hW : ∀ ω t, W ω (driver t) = B t ω)
    (hW' : ∀ ω t, W' ω (driver t) = C t ω)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hnull' : ∀ N : Set Ω', MeasurableSet N → Q N=0 → MeasurableSet[𝒢 0] N)
    (a c : ℝ) (hac : a ≤ c) (Lb : ℝ≥0) (hbL : LipschitzOnWith Lb b (Icc a c))
    (hσc : ContinuousOn σ (Icc a c))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (hl' : Adapted 𝒢 (fun t ω => l' ω t)) (hu' : Adapted 𝒢 (fun t ω => u' ω t))
    (hsep : ∀ ω t, t ≤ T → l ω t < u ω t)
    (hsep' : ∀ ω t, t ≤ T → l' ω t < u' ω t)
    (hwall : ∀ ω t, t ≤ T → a ≤ l ω t ∧ u ω t ≤ c)
    (hwall' : ∀ ω t, t ≤ T → a ≤ l' ω t ∧ u' ω t ≤ c)
    (hξa : StronglyMeasurable[ℱ 0] ξ) (hηa : StronglyMeasurable[𝒢 0] η)
    (hξl : ∀ ω, l ω 0 ≤ ξ ω) (hξu : ∀ ω, ξ ω ≤ u ω 0)
    (hηl : ∀ ω, l' ω 0 ≤ η ω) (hηu : ∀ ω, η ω ≤ u' ω 0)
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u (fun _ => T))
    (S' : ReflectedPrefixEquation Q C hC 𝒢 hCa hinc σ b l' u' (fun _ => T))
    (hS₀ : S.path 0 =ᵐ[P] ξ) (hS'₀ : S'.path 0 =ᵐ[Q] η)
    (hLaw : IdentDistrib
      (fun ω => (W ω,(fun t => l ω (min t T)),(fun t => u ω (min t T)),ξ ω))
      (fun ω => (W' ω,(fun t => l' ω (min t T)),(fun t => u' ω (min t T)),η ω))
      P Q) :
    IdentDistrib (movingWallHistory T W l u (fun t => S.path (min t T)))
      (movingWallHistory T W' l' u' (fun t => S'.path (min t T))) P Q := by
  let R : ℝ≥0 := ⟨2 * (‖a‖ + ‖c‖),by positivity⟩
  have hR {l u : ℝ} (hl : a ≤ l) (hu : u ≤ c) (hlu : l ≤ u) : ‖l‖ + ‖u‖ ≤ (R : ℝ) := by
    have h₁ := norm_le_sum_norms_of_between l a c hl (hlu.trans hu)
    have h₂ := norm_le_sum_norms_of_between u a c (hl.trans hlu) hu
    change _ ≤ 2 * (‖a‖ + ‖c‖)
    linarith
  let be := Analysis.retractCoefficient b a c hac
  let σe := Analysis.retractCoefficient σ a c hac
  obtain ⟨Cb,hbeL,hbeD,hbeB⟩ := Analysis.bounded_lipschitz_drift_extension_Icc b a c hac Lb hbL
  have hσec : Continuous σe := (Analysis.retractCoefficient_uniformContinuous hac hσc).continuous
  have hnoisee : ∀ x ∈ Icc (-(R : ℝ)) (R : ℝ), ∀ y ∈ Icc (-(R : ℝ)) (R : ℝ),
      x ≠ y → (σe x - σe y) ^ 2 ≤ (K : ℝ) * ρ |x - y| := by
    intro x _ y _ hxy
    exact Analysis.yw_bound_retractCoefficient hac hρ K hnoise hxy
  have hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ T → S.path t ω ∈ Icc a c := by
    filter_upwards [S.lower_bound,S.upper_bound] with ω hL hU t ht
    exact ⟨(hwall ω t ht).1.trans (hL t ht),(hU t ht).trans (hwall ω t ht).2⟩
  have hS'D : ∀ᵐ ω ∂Q, ∀ t, t ≤ T → S'.path t ω ∈ Icc a c := by
    filter_upwards [S'.lower_bound,S'.upper_bound] with ω hL hU t ht
    exact ⟨(hwall' ω t ht).1.trans (hL t ht),(hU t ht).trans (hwall' ω t ht).2⟩
  let E := S.congrCoefficients σe be
    (hSD.mono fun _ h t ht => (Analysis.retractCoefficient_eq hac (h t ht)).symm)
    (hSD.mono fun _ h t ht => (hbeD _ (h t ht)).symm)
  let E' := S'.congrCoefficients σe be
    (hS'D.mono fun _ h t ht => (Analysis.retractCoefficient_eq hac (h t ht)).symm)
    (hS'D.mono fun _ h t ht => (hbeD _ (h t ht)).symm)
  exact movingWallPrefix_joint_identDistrib_of_modulus driver W W' hW hW' hnull hnull'
    R Lb Cb hbeL hbeB hσec.continuousOn hρ K hnoisee hl hu hl' hu' hsep hsep'
    (fun ω t ht => hR (hwall ω t ht).1 (hwall ω t ht).2 (hsep ω t ht).le)
    (fun ω t ht => hR (hwall' ω t ht).1 (hwall' ω t ht).2 (hsep' ω t ht).le)
    hξa hηa hξl hξu hηl hηu E E' hS₀ hS'₀ hLaw


/-- Joint law of supplied reflected coordinates stopped at a compact exit
clock read from the retained common inputs. The given solutions need satisfy
their equations only through the random clocks. -/
theorem movingWallStoppedPrefix_joint_identDistrib_on_Icc
    [P.IsComplete] [Q.IsComplete] {κ : Type*}
    (driver : ℝ≥0 → κ) (W : Ω → κ → ℝ) (W' : Ω' → κ → ℝ)
    (hW : ∀ ω t, W ω (driver t) = B t ω)
    (hW' : ∀ ω t, W' ω (driver t) = C t ω)
    (clock : (κ → ℝ) → ℝ≥0) (hclock : Measurable clock)
    (q : ℝ≥0 → Ω → ℝ) (q' : ℝ≥0 → Ω' → ℝ)
    (hqa : StronglyAdapted ℱ q) (hq'a : StronglyAdapted 𝒢 q')
    (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    (hq'c : ∀ᵐ ω ∂Q, Continuous (fun t => q' t ω))
    (hτ : ∀ᵐ ω ∂P, clock (W ω) = boundedClosedExitTime q T ω)
    (hτ' : ∀ᵐ ω ∂Q, clock (W' ω) = boundedClosedExitTime q' T ω)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hnull' : ∀ N : Set Ω', MeasurableSet N → Q N=0 → MeasurableSet[𝒢 0] N)
    (a c : ℝ) (hac : a ≤ c) (Lb : ℝ≥0) (hbL : LipschitzOnWith Lb b (Icc a c))
    (hσc : ContinuousOn σ (Icc a c))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (hl' : Adapted 𝒢 (fun t ω => l' ω t)) (hu' : Adapted 𝒢 (fun t ω => u' ω t))
    (hsep : ∀ ω t, t ≤ T → l ω t < u ω t)
    (hsep' : ∀ ω t, t ≤ T → l' ω t < u' ω t)
    (hwall : ∀ ω t, t ≤ T → a ≤ l ω t ∧ u ω t ≤ c)
    (hwall' : ∀ ω t, t ≤ T → a ≤ l' ω t ∧ u' ω t ≤ c)
    (hξa : StronglyMeasurable[ℱ 0] ξ) (hηa : StronglyMeasurable[𝒢 0] η)
    (hξl : ∀ ω, l ω 0 ≤ ξ ω) (hξu : ∀ ω, ξ ω ≤ u ω 0)
    (hηl : ∀ ω, l' ω 0 ≤ η ω) (hηu : ∀ ω, η ω ≤ u' ω 0)
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u (boundedClosedExitTime q T))
    (S' : ReflectedPrefixEquation Q C hC 𝒢 hCa hinc σ b l' u' (boundedClosedExitTime q' T))
    (hS₀ : S.path 0 =ᵐ[P] ξ) (hS'₀ : S'.path 0 =ᵐ[Q] η)
    (hLaw : IdentDistrib
      (fun ω => (W ω,(fun t => l ω (min t T)),(fun t => u ω (min t T)),ξ ω))
      (fun ω => (W' ω,(fun t => l' ω (min t T)),(fun t => u' ω (min t T)),η ω))
      P Q) :
    IdentDistrib (fun ω => (W ω,fun t => S.path (min t (boundedClosedExitTime q T ω)) ω))
      (fun ω => (W' ω,fun t => S'.path (min t (boundedClosedExitTime q' T ω)) ω)) P Q := by
  obtain ⟨_,E,_,_,_,_,hE0,hED⟩ := exists_compact_reflected_prefix_equation
    hB ℱ hBa hind hnull b σ a c hac Lb hbL hσc hρ K hnoise ξ hξa l u hl hu
    T hsep hξl hξu hwall
  obtain ⟨_,E',_,_,_,_,hE'0,hE'D⟩ := exists_compact_reflected_prefix_equation
    hC 𝒢 hCa hinc hnull' b σ a c hac Lb hbL hσc hρ K hnoise η hηa l' u' hl' hu'
    T hsep' hηl hηu hwall'
  have hBound (ω : Ω) := boundedClosedExitTime_le q T ω
  have hBound' (ω : Ω') := boundedClosedExitTime_le q' T ω
  let R := E.restrictPrefix (boundedClosedExitTime q T) (Eventually.of_forall hBound)
    l u (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  let R' := E'.restrictPrefix (boundedClosedExitTime q' T) (Eventually.of_forall hBound')
    l' u' (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  have hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → S.path t ω ∈ Icc a c := by
    filter_upwards [S.lower_bound,S.upper_bound] with ω hL hU t ht
    have hw := hwall ω t (ht.trans (hBound ω))
    exact ⟨hw.1.trans (hL t ht),(hU t ht).trans hw.2⟩
  have hS'D : ∀ᵐ ω ∂Q, ∀ t, t ≤ boundedClosedExitTime q' T ω → S'.path t ω ∈ Icc a c := by
    filter_upwards [S'.lower_bound,S'.upper_bound] with ω hL hU t ht
    have hw := hwall' ω t (ht.trans (hBound' ω))
    exact ⟨hw.1.trans (hL t ht),(hU t ht).trans hw.2⟩
  have hE₀ : E.path 0 =ᵐ[P] ξ := Eventually.of_forall hE0
  have hE'₀ : E'.path 0 =ᵐ[Q] η := Eventually.of_forall hE'0
  have hEq := S.pathwise_unique_of_cutoff_eq R q T rfl hqa hqc
    (hρ.testFamilyOn σ (Icc a c) K hnoise) hSD
    (Eventually.of_forall fun ω t _ => hED ω t) Lb hbL
    (hS₀.trans hE₀.symm)
  have hEq' := S'.pathwise_unique_of_cutoff_eq R' q' T rfl hq'a hq'c
    (hρ.testFamilyOn σ (Icc a c) K hnoise) hS'D
    (Eventually.of_forall fun ω t _ => hE'D ω t) Lb hbL
    (hS'₀.trans hE'₀.symm)
  have hDet := movingWallPrefix_joint_identDistrib_on_Icc driver W W' hW hW' hnull hnull'
    a c hac Lb hbL hσc hρ K hnoise hl hu hl' hu' hsep hsep' hwall hwall'
    hξa hηa hξl hξu hηl hηu E E' hE₀ hE'₀ hLaw
  let readStopped := fun p : MovingWallHistory κ =>
    (p.1,fun t => measurablePathEvaluation (min t (clock p.1),p.2.2.2))
  have hRead : Measurable readStopped := by
    refine measurable_fst.prodMk (Measurable.of_eval fun t => ?_)
    exact measurable_measurablePathEvaluation.comp
      ((measurable_const.min (hclock.comp measurable_fst)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hStopped := hDet.comp hRead
  have hLeft : (readStopped ∘ movingWallHistory T W l u (fun t => E.path (min t T))) =ᵐ[P]
      (fun ω => (W ω,fun t => S.path (min t (boundedClosedExitTime q T ω)) ω)) := by
    filter_upwards [hτ,E.continuous_path,hEq] with ω hτ hEc heq
    refine Prod.ext rfl (funext fun t => ?_)
    change measurablePathEvaluation (min t (clock (W ω)),fun r => E.path (min r T) ω) =
      S.path (min t (boundedClosedExitTime q T ω)) ω
    have hc : Continuous (fun r => E.path (min r T) ω) := hEc.comp (continuous_id.min continuous_const)
    rw [hτ,measurablePathEvaluation_eq _ hc,
      min_eq_left ((min_le_right t _).trans (hBound ω))]
    exact (heq _ (min_le_right t _)).symm
  have hRight : (readStopped ∘ movingWallHistory T W' l' u' (fun t => E'.path (min t T))) =ᵐ[Q]
      (fun ω => (W' ω,fun t => S'.path (min t (boundedClosedExitTime q' T ω)) ω)) := by
    filter_upwards [hτ',E'.continuous_path,hEq'] with ω hτ hEc heq
    refine Prod.ext rfl (funext fun t => ?_)
    change measurablePathEvaluation (min t (clock (W' ω)),fun r => E'.path (min r T) ω) =
      S'.path (min t (boundedClosedExitTime q' T ω)) ω
    have hc : Continuous (fun r => E'.path (min r T) ω) := hEc.comp (continuous_id.min continuous_const)
    rw [hτ,measurablePathEvaluation_eq _ hc,
      min_eq_left ((min_le_right t _).trans (hBound' ω))]
    exact (heq _ (min_le_right t _)).symm
  exact (IdentDistrib.of_ae_eq hStopped.aemeasurable_fst hLeft).symm.trans
    (hStopped.trans (IdentDistrib.of_ae_eq hStopped.aemeasurable_snd hRight))


/-- Join the actual reflected coordinates on a common compact random prefix.
The wall paths, initial levels and exit clock are read from the retained common
input law. The result keeps the full coordinate dependence across bases. -/
theorem movingWallStoppedVector_joint_identDistrib_on_Icc
    [P.IsComplete] [Q.IsComplete] {ι κ : Type*} [Fintype ι]
    {Bs : ι → ℝ≥0 → Ω → ℝ} {Cs : ι → ℝ≥0 → Ω' → ℝ}
    (hBs : ∀ i, IsBrownianReal (Bs i) P) (hBsa : ∀ i, StronglyAdapted ℱ (Bs i))
    (hBsi : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => Bs i t ω-Bs i s ω) inferInstance) (ℱ s) P)
    (hCs : ∀ i, IsBrownianReal (Cs i) Q) (hCsa : ∀ i, StronglyAdapted 𝒢 (Cs i))
    (hCsi : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => Cs i t ω-Cs i s ω) inferInstance) (𝒢 s) Q)
    (driver : ι → ℝ≥0 → κ) (W : Ω → κ → ℝ) (W' : Ω' → κ → ℝ)
    (hW : ∀ i ω t, W ω (driver i t) = Bs i t ω)
    (hW' : ∀ i ω t, W' ω (driver i t) = Cs i t ω)
    (clock : (κ → ℝ) → ℝ≥0) (hclock : Measurable clock)
    (q : ℝ≥0 → Ω → ℝ) (q' : ℝ≥0 → Ω' → ℝ)
    (hqa : StronglyAdapted ℱ q) (hq'a : StronglyAdapted 𝒢 q')
    (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    (hq'c : ∀ᵐ ω ∂Q, Continuous (fun t => q' t ω))
    (hτ : ∀ᵐ ω ∂P, clock (W ω) = boundedClosedExitTime q T ω)
    (hτ' : ∀ᵐ ω ∂Q, clock (W' ω) = boundedClosedExitTime q' T ω)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hnull' : ∀ N : Set Ω', MeasurableSet N → Q N=0 → MeasurableSet[𝒢 0] N)
    (a c : ℝ) (hac : a ≤ c) (Lb : ℝ≥0) (hbL : LipschitzOnWith Lb b (Icc a c))
    (hσc : ContinuousOn σ (Icc a c))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (l u : ι → Ω → C(ℝ≥0,ℝ)) (l' u' : ι → Ω' → C(ℝ≥0,ℝ))
    (ξ : ι → Ω → ℝ) (η : ι → Ω' → ℝ)
    (hl : ∀ i, Adapted ℱ (fun t ω => l i ω t)) (hu : ∀ i, Adapted ℱ (fun t ω => u i ω t))
    (hl' : ∀ i, Adapted 𝒢 (fun t ω => l' i ω t)) (hu' : ∀ i, Adapted 𝒢 (fun t ω => u' i ω t))
    (hsep : ∀ i ω t, t ≤ T → l i ω t < u i ω t)
    (hsep' : ∀ i ω t, t ≤ T → l' i ω t < u' i ω t)
    (hwall : ∀ i ω t, t ≤ T → a ≤ l i ω t ∧ u i ω t ≤ c)
    (hwall' : ∀ i ω t, t ≤ T → a ≤ l' i ω t ∧ u' i ω t ≤ c)
    (hξa : ∀ i, StronglyMeasurable[ℱ 0] (ξ i)) (hηa : ∀ i, StronglyMeasurable[𝒢 0] (η i))
    (hξl : ∀ i ω, l i ω 0 ≤ ξ i ω) (hξu : ∀ i ω, ξ i ω ≤ u i ω 0)
    (hηl : ∀ i ω, l' i ω 0 ≤ η i ω) (hηu : ∀ i ω, η i ω ≤ u' i ω 0)
    (S : ∀ i, ReflectedPrefixEquation P (Bs i) (hBs i) ℱ (hBsa i) (hBsi i) σ b
      (l i) (u i) (boundedClosedExitTime q T))
    (S' : ∀ i, ReflectedPrefixEquation Q (Cs i) (hCs i) 𝒢 (hCsa i) (hCsi i) σ b
      (l' i) (u' i) (boundedClosedExitTime q' T))
    (hS₀ : ∀ i, (S i).path 0 =ᵐ[P] ξ i) (hS'₀ : ∀ i, (S' i).path 0 =ᵐ[Q] η i)
    (input : ι → (κ → ℝ) → RealPath × (RealPath × ℝ)) (hinput : ∀ i, Measurable (input i))
    (hinputP : ∀ i, ∀ᵐ ω ∂P, input i (W ω) =
      ((fun t => l i ω (min t T)),(fun t => u i ω (min t T)),ξ i ω))
    (hinputQ : ∀ i, ∀ᵐ ω ∂Q, input i (W' ω) =
      ((fun t => l' i ω (min t T)),(fun t => u' i ω (min t T)),η i ω))
    (hLaw : IdentDistrib W W' P Q) :
    IdentDistrib
      (fun ω => (W ω,fun i t => (S i).path (min t (boundedClosedExitTime q T ω)) ω))
      (fun ω => (W' ω,fun i t => (S' i).path (min t (boundedClosedExitTime q' T ω)) ω)) P Q := by
  classical
  let X := fun i ω t => (S i).path (min t (boundedClosedExitTime q T ω)) ω
  let X' := fun i ω t => (S' i).path (min t (boundedClosedExitTime q' T ω)) ω
  let J := κ ⊕ (ι × ℝ≥0)
  let observe := fun (s : Finset ι) ω (j : J) =>
    Sum.elim (W ω) (fun p => if p.1 ∈ s then X p.1 ω p.2 else 0) j
  let observe' := fun (s : Finset ι) ω (j : J) =>
    Sum.elim (W' ω) (fun p => if p.1 ∈ s then X' p.1 ω p.2 else 0) j
  let raw := fun (f : J → ℝ) k => f (.inl k)
  have hraw : Measurable raw := Measurable.of_eval fun _ => measurable_pi_apply _
  have hObs (s : Finset ι) : IdentDistrib (observe s) (observe' s) P Q := by
    induction s using Finset.induction_on with
    | empty =>
      have h := hLaw.comp (u := fun w (j : J) => Sum.elim w (fun _ => 0) j) (by
        apply Measurable.of_eval
        rintro (j | j)
        · exact measurable_pi_apply _
        · exact measurable_const)
      simpa only [observe,observe',Function.comp_def,Finset.notMem_empty,ite_false] using h
    | insert i s his ih =>
      let addInput := fun w : J → ℝ => (w,input i (raw w))
      have hin := ih.comp (u := addInput) (measurable_id.prodMk ((hinput i).comp hraw))
      have hinP : (addInput ∘ observe s) =ᵐ[P]
          (fun ω => (observe s ω,(fun t => l i ω (min t T)),(fun t => u i ω (min t T)),ξ i ω)) := by
        filter_upwards [hinputP i] with ω hw
        exact Prod.ext rfl hw
      have hinQ : (addInput ∘ observe' s) =ᵐ[Q]
          (fun ω => (observe' s ω,(fun t => l' i ω (min t T)),(fun t => u' i ω (min t T)),η i ω)) := by
        filter_upwards [hinputQ i] with ω hw
        exact Prod.ext rfl hw
      have hin' := (IdentDistrib.of_ae_eq hin.aemeasurable_fst hinP).symm.trans
        (hin.trans (IdentDistrib.of_ae_eq hin.aemeasurable_snd hinQ))
      have h := movingWallStoppedPrefix_joint_identDistrib_on_Icc
        (B := Bs i) (C := Cs i) (hB := hBs i) (hBa := hBsa i) (hind := hBsi i)
        (hC := hCs i) (hCa := hCsa i) (hinc := hCsi i)
        (fun t => Sum.inl (driver i t)) (observe s) (observe' s) (hW i) (hW' i)
        (clock ∘ raw) (hclock.comp hraw) q q' hqa hq'a hqc hq'c hτ hτ' hnull hnull'
        a c hac Lb hbL hσc hρ K hnoise (hl i) (hu i) (hl' i) (hu' i)
        (hsep i) (hsep' i) (hwall i) (hwall' i) (hξa i) (hηa i) (hξl i) (hξu i)
        (hηl i) (hηu i) (S i) (S' i) (hS₀ i) (hS'₀ i) hin'
      let replace := fun (z : (J → ℝ) × RealPath) (j : J) =>
        match j with
        | .inl k => z.1 (.inl k)
        | .inr p => if p.1 = i then z.2 p.2 else z.1 (.inr p)
      have hreplace : Measurable replace := by
        apply Measurable.of_eval
        rintro (k | p)
        · exact (measurable_pi_apply _).comp measurable_fst
        · by_cases hp : p.1 = i
          · simpa [replace,hp,Function.comp_def] using (measurable_pi_apply p.2).comp
              (measurable_snd : Measurable (Prod.snd : (J → ℝ) × RealPath → RealPath))
          · simpa [replace,hp,Function.comp_def] using (measurable_pi_apply (Sum.inr p : J)).comp
              (measurable_fst : Measurable (Prod.fst : (J → ℝ) × RealPath → J → ℝ))
      have hh := h.comp hreplace
      change IdentDistrib (replace ∘ fun ω => (observe s ω,X i ω))
        (replace ∘ fun ω => (observe' s ω,X' i ω)) P Q at hh
      have hUpdate (F : κ → ℝ) (Z : ι → RealPath) :
          replace ((fun j : J => Sum.elim F (fun p => if p.1 ∈ s then Z p.1 p.2 else 0) j),Z i) =
          (fun j => Sum.elim F (fun p => if p.1 ∈ insert i s then Z p.1 p.2 else 0) j) := by
        funext j
        rcases j with k | ⟨k,t⟩
        · rfl
        · by_cases hk : k = i
          · subst k
            simp [replace]
          · simp [replace,hk]
      have hUpdateP : (replace ∘ fun ω => (observe s ω,X i ω)) = observe (insert i s) :=
        funext fun ω => hUpdate (W ω) (fun i => X i ω)
      have hUpdateQ : (replace ∘ fun ω => (observe' s ω,X' i ω)) = observe' (insert i s) :=
        funext fun ω => hUpdate (W' ω) (fun i => X' i ω)
      rw [hUpdateP,hUpdateQ] at hh
      exact hh
  let unpack := fun (w : J → ℝ) => (raw w,fun (i : ι) (t : ℝ≥0) => w (.inr (i,t)))
  have hm : Measurable unpack :=
    hraw.prodMk (Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _)
  simpa only [unpack,raw,observe,observe',Function.comp_def,Sum.elim_inl,Sum.elim_inr,
    Finset.mem_univ,ite_true,X,X'] using (hObs Finset.univ).comp hm


/-- The common input history comes from the known lower law and the actual
independent Brownian driver vectors. The whole lower history is retained. -/
theorem lowerBrownianHistory_joint_identDistrib
    {ι κ : Type*} [Fintype ι]
    {Bs : ι → ℝ≥0 → Ω → ℝ} {Cs : ι → ℝ≥0 → Ω' → ℝ}
    (hBs : ∀ i, IsPreBrownianReal (Bs i) P) (hCs : ∀ i, IsPreBrownianReal (Cs i) Q)
    (mB : ∀ i t, Measurable (Bs i t)) (mC : ∀ i t, Measurable (Cs i t))
    (hBi : iIndepFun (fun i ω t => Bs i t ω) P) (hCi : iIndepFun (fun i ω t => Cs i t ω) Q)
    (lower : Ω → κ → ℝ) (lower' : Ω' → κ → ℝ)
    (hLower : IdentDistrib lower lower' P Q)
    (hBX : IndepFun lower (fun ω i t => Bs i t ω) P)
    (hCY : IndepFun lower' (fun ω i t => Cs i t ω) Q) :
    IdentDistrib (fun ω => Sum.elim (lower ω) (fun p : ι × ℝ≥0 => Bs p.1 p.2 ω))
      (fun ω => Sum.elim (lower' ω) (fun p : ι × ℝ≥0 => Cs p.1 p.2 ω)) P Q := by
  have h := hLower.prodMk (MatrixBougerol.PicardLawTransportBrownian.brownian_family_identDistrib
    hBs hCs mB mC hBi hCi) hBX hCY
  apply h.comp (u := fun p : (κ → ℝ) × (ι → RealPath) =>
    Sum.elim p.1 (fun z : ι × ℝ≥0 => p.2 z.1 z.2))
  apply Measurable.of_eval
  rintro (k | ⟨i,t⟩)
  · exact (measurable_pi_apply k).comp measurable_fst
  · exact (measurable_pi_apply t).comp ((measurable_pi_apply i).comp measurable_snd)

private def sensorHistoryFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace RealPath) :=
  Filtration.const ℝ≥0 inferInstance le_rfl

/-- Measurable closed-exit readout on the product sigma-algebra of a scalar sensor. -/
def closedExitFromSensorHistory (T : ℝ≥0) (w : RealPath) : ℝ≥0 :=
  limsup (fun k => prefixGridExitTime (fun t (w : RealPath) => w t) T k w) atTop

theorem closedExitFromSensorHistory_measurable (T : ℝ≥0) :
    Measurable (closedExitFromSensorHistory T) := by
  apply Measurable.limsup
  intro k
  let sensor := fun t (w : RealPath) => w t
  have hs : StronglyAdapted sensorHistoryFiltration sensor :=
    fun t => (measurable_pi_apply t).stronglyMeasurable
  have h := (prefixGridExitTime_isStoppingTime sensorHistoryFiltration sensor hs T k).measurable_of_le
    (fun w => WithTop.coe_le_coe.mpr (prefixGridExitTime_le _ T k w))
  simpa only [WithTop.untopD_coe] using
    (h.untopD (0 : ℝ≥0)).mono (sensorHistoryFiltration.le T) le_rfl

theorem closedExitFromSensorHistory_eq (T : ℝ≥0) (w : RealPath) (hw : Continuous w) :
    closedExitFromSensorHistory T w =
      boundedClosedExitTime (fun t (w : RealPath) => w t) T w :=
  (prefixGridExitTime_tendsto (fun t (w : RealPath) => w t) T w hw).limsup_eq

/-- A wall evaluated at the retained compact clock is a measurable input
history, with literal equality on continuous paths. -/
def stoppedWallFromHistory (T : ℝ≥0) (z : RealPath × RealPath) : RealPath :=
  fun t => measurablePathEvaluation (min t (closedExitFromSensorHistory T z.1),z.2)

theorem stoppedWallFromHistory_measurable (T : ℝ≥0) :
    Measurable (stoppedWallFromHistory T) := by
  apply Measurable.of_eval
  intro t
  exact measurable_measurablePathEvaluation.comp
    ((measurable_const.min ((closedExitFromSensorHistory_measurable T).comp measurable_fst)).prodMk
        measurable_snd)

theorem stoppedWallFromHistory_eq (T t : ℝ≥0) (v w : RealPath)
    (hv : Continuous v) (hw : Continuous w) :
    stoppedWallFromHistory T (v,w) t =
      w (min t (boundedClosedExitTime (fun t (w : RealPath) => w t) T v)) := by
  unfold stoppedWallFromHistory
  rw [measurablePathEvaluation_eq _ hw,closedExitFromSensorHistory_eq T v hv]


private def compactKillRead {ι κ : Type*} [Fintype ι] [Nonempty ι]
    (sensor : (κ → ℝ) → RealPath) (T : ℝ≥0) (a c : ℝ)
    (p : (κ → ℝ) × (ℝ≥0 → ι → ℝ)) (t : ℝ≥0) : Unit ⊕ (ι → ℝ) :=
  if t < closedExitFromSensorHistory T (fun r => min (sensor p.1 r) (compactVectorSensor a c (p.2 r)))
  then Sum.inr (p.2 t) else Sum.inl ()

private theorem compactKillRead_measurable {ι κ : Type*} [Fintype ι] [Nonempty ι]
    (sensor : (κ → ℝ) → RealPath) (hs : Measurable sensor) (T : ℝ≥0) (a c : ℝ) :
    Measurable (compactKillRead (ι := ι) sensor T a c) := by
  have hv : Measurable (fun p : (κ → ℝ) × (ℝ≥0 → ι → ℝ) =>
      fun r => min (sensor p.1 r) (compactVectorSensor a c (p.2 r))) := by
    apply Measurable.of_eval
    intro r
    exact ((measurable_pi_apply r).comp (hs.comp measurable_fst)).min
      ((compactVectorSensor_continuous a c).measurable.comp ((measurable_pi_apply r).comp measurable_snd))
  apply Measurable.of_eval
  intro t
  exact Measurable.ite
    (measurableSet_lt measurable_const ((closedExitFromSensorHistory_measurable T).comp hv))
    (measurable_inr.comp ((measurable_pi_apply t).comp measurable_snd)) measurable_const

private theorem compactKillRead_eq
    {S ι κ : Type*} [Fintype ι] [Nonempty ι]
    (sensor : (κ → ℝ) → RealPath) (T : ℝ≥0) (a c : ℝ)
    (W : S → κ → ℝ) (X : ℝ≥0 → S → ι → ℝ) (q : ℝ≥0 → S → ℝ) (ω : S)
    (hSensor : ∀ t, sensor (W ω) t = q t ω) (hqc : Continuous (fun t => q t ω))
    (hXc : Continuous (fun t => X t ω)) :
    compactKillRead sensor T a c (W ω,fun t => X (min t (boundedClosedExitTime q T ω)) ω) =
      (fun t => if t < compactReflectedClock q T a c X ω then Sum.inr (X t ω) else Sum.inl ()) := by
  let V := fun t v => X (min t (boundedClosedExitTime q T v)) v
  let f := fun t v => min (q t v) (compactVectorSensor a c (X t v))
  let g := fun t v => min (q t v) (compactVectorSensor a c (V t v))
  have hV : Continuous (fun t => V t ω) := hXc.comp (continuous_id.min continuous_const)
  have hfc : Continuous (fun t => f t ω) := hqc.min ((compactVectorSensor_continuous a c).comp hXc)
  have hgc : Continuous (fun t => g t ω) := hqc.min ((compactVectorSensor_continuous a c).comp hV)
  have hWall := compactReflectedClock_le_wall q T a c X ω
  have hEq : boundedClosedExitTime f T ω = boundedClosedExitTime g T ω := by
    apply boundedClosedExitTime_eq_of_prefix f g T ω hfc hgc
    intro t ht
    have htw : t ≤ boundedClosedExitTime q T ω := ht.trans hWall
    simp only [f,g,V,min_eq_left htw]
  have hs : (fun r => min (sensor (W ω) r) (compactVectorSensor a c (V r ω))) = fun r => g r ω :=
    funext fun r => congrArg (fun x => min x (compactVectorSensor a c (V r ω))) (hSensor r)
  have hPull : closedExitFromSensorHistory T (fun r => g r ω) = boundedClosedExitTime g T ω := by
    rw [closedExitFromSensorHistory_eq T _ hgc]
    unfold boundedClosedExitTime
    rfl
  funext t
  change (if t < closedExitFromSensorHistory T (fun r =>
      min (sensor (W ω) r) (compactVectorSensor a c (V r ω))) then Sum.inr (V t ω) else Sum.inl ()) =
    if t < boundedClosedExitTime f T ω then Sum.inr (X t ω) else Sum.inl ()
  rw [hs,hPull,← hEq]
  by_cases ht : t < boundedClosedExitTime f T ω
  · have htw := ht.le.trans hWall
    simp [ht,V,min_eq_left htw]
  · simp [ht]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- Recover the actual upper-dependent compact killed law from the joint law
of the input history and the upper array stopped at the lower clock. -/
theorem compactKilledVector_identDistrib_of_lowerStoppedLaw
    {ι κ : Type*} [Fintype ι] [Nonempty ι]
    (sensor : (κ → ℝ) → RealPath) (hs : Measurable sensor) (T : ℝ≥0) (a c : ℝ)
    (W : Ω → κ → ℝ) (W' : Ω' → κ → ℝ)
    (q : ℝ≥0 → Ω → ℝ) (q' : ℝ≥0 → Ω' → ℝ)
    (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω' → ι → ℝ)
    (hSensor : ∀ᵐ ω ∂P, ∀ t, sensor (W ω) t = q t ω)
    (hSensor' : ∀ᵐ ω ∂Q, ∀ t, sensor (W' ω) t = q' t ω)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    (hq'c : ∀ᵐ ω ∂Q, Continuous (fun t => q' t ω))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
    (h : IdentDistrib (fun ω => (W ω,fun t => X (min t (boundedClosedExitTime q T ω)) ω))
      (fun ω => (W' ω,fun t => Y (min t (boundedClosedExitTime q' T ω)) ω)) P Q) :
    IdentDistrib
      (fun ω t => if t < compactReflectedClock q T a c X ω then Sum.inr (X t ω) else (Sum.inl () : Unit ⊕ (ι → ℝ)))
      (fun ω t => if t < compactReflectedClock q' T a c Y ω then Sum.inr (Y t ω) else Sum.inl ()) P Q := by
  have hh := h.comp (compactKillRead_measurable (ι := ι) sensor hs T a c)
  apply ((IdentDistrib.of_ae_eq hh.aemeasurable_fst ?_).symm.trans
    (hh.trans (IdentDistrib.of_ae_eq hh.aemeasurable_snd ?_)))
  · filter_upwards [hSensor,hqc,hXc] with ω hs hc hXc
    exact compactKillRead_eq sensor T a c W X q ω hs hc hXc
  · filter_upwards [hSensor',hq'c,hYc] with ω hs hc hYc
    exact compactKillRead_eq sensor T a c W' Y q' ω hs hc hYc


section LowerStageReadout

def lowerStageSensorFromCoordinates {n : ℕ} (a c : ℝ) (j : ℕ)
    (w : ℝ≥0 → Fin (n + 1) → ℝ) (t : ℝ≥0) : ℝ :=
  min (compactVectorSensor a c (w t))
    (RandomInitialWalls.gapSensor (RandomInitialWalls.gapParameter (fun v => v 0) j)
      (fun r (v : ℝ≥0 → Fin (n+1) → ℝ) => v r) t w)

private theorem lowerStageSensorFromCoordinates_measurable {n : ℕ} (a c : ℝ) (j : ℕ) :
    Measurable (lowerStageSensorFromCoordinates (n := n) a c j) := by
  let Ω₀ := ℝ≥0 → Fin (n+1) → ℝ
  let ℋ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀) :=
    Filtration.const ℝ≥0 inferInstance le_rfl
  have hδ := RandomInitialWalls.measurable_gapParameter
    (show Measurable (fun v : Ω₀ => v 0) from measurable_pi_apply 0) j
  have hY : StronglyAdapted ℋ (fun t (v : Ω₀) => v t) :=
    fun t => (measurable_pi_apply t).stronglyMeasurable
  have hg := RandomInitialWalls.gapSensor_adapted ℋ _ hδ _ hY
  apply Measurable.of_eval
  intro t
  exact ((compactVectorSensor_continuous a c).measurable.comp (measurable_pi_apply t)).min
    (((hg t).mono (ℋ.le t)).measurable)

/-- The lower chart clock and all frozen ranked wall coordinates are
measurable in the individually stopped lower paths. -/
def lowerStageReadout {n : ℕ} (a c : ℝ) (j : ℕ) (T : ℝ≥0)
    (w : ℝ≥0 → Fin (n + 1) → ℝ) : ℝ≥0 × (ℝ≥0 → Fin (n + 1) → ℝ) :=
  let τ := closedExitFromSensorHistory T (lowerStageSensorFromCoordinates a c j w)
  (τ,fun t i => measurablePathEvaluation (min t τ,fun r => w r i))

theorem lowerStageReadout_measurable {n : ℕ} (a c : ℝ) (j : ℕ) (T : ℝ≥0) :
    Measurable (lowerStageReadout (n := n) a c j T) := by
  have hτ := (closedExitFromSensorHistory_measurable T).comp
    (lowerStageSensorFromCoordinates_measurable (n := n) a c j)
  refine hτ.prodMk (Measurable.of_eval fun t => Measurable.of_eval fun i => ?_)
  exact measurable_measurablePathEvaluation.comp
    ((measurable_const.min hτ).prodMk (Measurable.of_eval fun r =>
      (measurable_pi_apply i).comp (measurable_pi_apply r)))

open RandomInitialDualClock in
/-- Literal clock and wall identification for the project's actual random
lower chart. No value of a coordinate after its individual stop is used. -/
theorem lowerStageReadout_eq_actual
    {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    {y : Ω → Fin (n+1) → ℝ}
    (F : ∀ (j : ℕ) (i : Fin (n+1)),
      RandomInitialInteriorPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
        (fun r => Real.sqrt (2*a r)) b (E.lower j) (E.upper j) (fun ω => y ω i)
        (scalarInteriorHorizon j))
    (j : ℕ) (ω : Ω) :
    lowerStageReadout (E.lower j) (E.upper j) j (scalarInteriorHorizon j)
      (fun t i => raw F j (min t (coordinateClock F j i ω)) ω i) =
      (stageClock F j ω,fun t => walls F j t ω) := by
  let H := scalarInteriorHorizon j
  let V : ℝ≥0 → Ω → Fin (n+1) → ℝ :=
    fun t v i => raw F j (min t (coordinateClock F j i v)) v i
  let g := fun t v => min (compactVectorSensor (E.lower j) (E.upper j) (V t v))
      (RandomInitialWalls.gapSensor (RandomInitialWalls.gapParameter y j) V t v)
  have hv : Continuous (fun t => V t ω) := continuous_pi fun i =>
    ((continuous_apply i).comp (raw_continuous F j ω)).comp (continuous_id.min continuous_const)
  have hg : Continuous (fun t => g t ω) :=
    ((compactVectorSensor_continuous _ _).comp hv).min
      (RandomInitialWalls.gapSensor_continuous _ _ hv)
  have hV0 : V 0 ω = y ω := by
    funext i
    change raw F j (min 0 (coordinateClock F j i ω)) ω i = y ω i
    rw [min_eq_left (show (0 : ℝ≥0) ≤ coordinateClock F j i ω from bot_le)]
    exact congrFun (raw_initial F j ω) i
  have hEq (t : ℝ≥0) (ht : t ≤ stageClock F j ω) : V t ω = raw F j t ω := by
    funext i
    exact congrArg (fun r => raw F j r ω i)
      (min_eq_left (ht.trans (stageClock_le_coordinate F j i ω)))
  have hClock : stageClock F j ω = boundedClosedExitTime g H ω := by
    apply boundedClosedExitTime_eq_of_prefix (stageSensor F j) g H ω
      (stageSensor_continuous F j ω) hg
    intro t ht
    simp only [g,stageSensor,physicalSensor,RandomInitialWalls.gapSensor,hEq t ht]
  have hSensor : lowerStageSensorFromCoordinates (E.lower j) (E.upper j) j (fun t => V t ω) =
      fun t => g t ω := by
    funext t
    simp only [lowerStageSensorFromCoordinates,g,RandomInitialWalls.gapSensor,
      RandomInitialWalls.gapParameter,hV0]
  have hn : closedExitFromSensorHistory H (fun t => g t ω) = boundedClosedExitTime g H ω := by
    rw [closedExitFromSensorHistory_eq H _ hg]
    unfold boundedClosedExitTime
    rfl
  have he : closedExitFromSensorHistory H
      (lowerStageSensorFromCoordinates (E.lower j) (E.upper j) j (fun t => V t ω)) =
      stageClock F j ω := by rw [hSensor,hn,← hClock]
  change lowerStageReadout (E.lower j) (E.upper j) j H (fun t => V t ω) = _
  unfold lowerStageReadout
  dsimp only
  rw [he]
  refine Prod.ext rfl (funext fun t => funext fun i => ?_)
  have hi : Continuous (fun r => V r ω i) := (continuous_apply i).comp hv
  change measurablePathEvaluation (min t (stageClock F j ω),fun r => V r ω i) = walls F j t ω i
  rw [measurablePathEvaluation_eq _ hi]
  exact congrFun (hEq _ (min_le_right _ _)) i


/-- The upper equation's three inputs read from a common lower chart.
The rank map selects the physical lower path or the padded constant wall. -/
def rankedStageInputFromLower {ι : Type*} {n : ℕ}
    (rank : InterlacingWallIndices ι (Fin (n+1))) (l u x : ℝ) (T : ℝ≥0) (i : ι)
    (w : ℝ≥0 → Fin (n+1) → ℝ) : RealPath × (RealPath × ℝ) :=
  ((fun t => (rank.lower i).elim l (fun j => w (min t T) j)),
    (fun t => (rank.upper i).elim u (fun j => w (min t T) j)),x)

theorem rankedStageInputFromLower_measurable {ι : Type*} {n : ℕ}
    (rank : InterlacingWallIndices ι (Fin (n+1))) (l u x : ℝ) (T : ℝ≥0) (i : ι) :
    Measurable (rankedStageInputFromLower rank l u x T i) := by
  have hm (v : Option (Fin (n+1))) (c : ℝ) :
      Measurable (fun (w : ℝ≥0 → Fin (n+1) → ℝ) t =>
        v.elim c (fun j => w (min t T) j)) := by
    apply Measurable.of_eval
    intro t
    cases v with
    | none => exact measurable_const
    | some j => exact (measurable_pi_apply j).comp (measurable_pi_apply (min t T))
  exact (hm (rank.lower i) l).prodMk ((hm (rank.upper i) u).prodMk measurable_const)

open RandomInitialTwoLevelCompactStage RandomInitialDualClock in
theorem rankedStageInputFromLower_eq_actual
    {ι : Type*} {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
    {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    {y : Ω → Fin (n+1) → ℝ}
    (F : ∀ (j : ℕ) (i : Fin (n+1)),
      RandomInitialInteriorPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
        (fun r => Real.sqrt (2*a r)) (fun r => deriv a r-b r)
        (E.lower j) (E.upper j) (fun ω => y ω i) (scalarInteriorHorizon j))
    (outer : ScalarInteriorExhaustion I c) (rank : InterlacingWallIndices ι (Fin (n+1)))
    (x : ι → I) (j : ℕ) (i : ι) (ω : Ω) :
    rankedStageInputFromLower rank (outer.lower j) (outer.upper j) (x i).val
      (scalarInteriorHorizon j) i
      (lowerStageReadout (E.lower j) (E.upper j) j (scalarInteriorHorizon j)
        (fun t k => raw F j (min t (coordinateClock F j k ω)) ω k)).2 =
      ((fun t => RandomInitialTwoLevelCompactStage.lower F rank outer j i ω
        (min t (scalarInteriorHorizon j))),
       (fun t => RandomInitialTwoLevelCompactStage.upper F rank outer j i ω
        (min t (scalarInteriorHorizon j))),(x i).val) := by
  rw [lowerStageReadout_eq_actual F j ω]
  refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) rfl)
  · cases h : rank.lower i <;> simp [rankedStageInputFromLower,RandomInitialTwoLevelCompactStage.lower,
      InterlacingWallIndices.wall,h,wallPath_apply]
  · cases h : rank.upper i <;> simp [rankedStageInputFromLower,RandomInitialTwoLevelCompactStage.upper,
      InterlacingWallIndices.wall,h,wallPath_apply]

end LowerStageReadout

end InterlacingDiffusions.Stochastic.ScalarStartLaw
