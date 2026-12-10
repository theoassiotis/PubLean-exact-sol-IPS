module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedWallJointRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallReflectedProductPaths
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactKilledKMCollision

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection
open InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u : ℝ} {T U : ℝ≥0}
  {Lσ Lb Cσ Cb : ℝ≥0}
  (hσ : LipschitzWith Lσ σ) (hb : LipschitzWith Lb b)
  (hσb : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ)) (hbb : ∀ z, ‖b z‖ ≤ (Cb : ℝ))
  (hlu : l < u)
  (Z : ∀ i (x : Icc l u), FixedWallPicardPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
    σ b hσ.continuous l u T (fun _ => x.1))

include hb hlu in
private theorem fixedWallJointCappedPath_map_product [P.IsComplete]
    (hPaths : iIndepFun (fun i ω t => B i t ω) P) (x : ι → Icc l u) :
    Measure.map (fixedWallJointCappedPath Z x) P =
      Measure.map (fun (w : ι → ℝ≥0 → ℝ) (p : ι × ℝ≥0) => w p.1 p.2)
        (Measure.pi (fun i => Measure.map (fun ω t => (Z i (x i)).solution.path (min t T) ω) P)) := by
  rw [← fixedWallPicardPrefixes_product_pathLaw (fun i => Z i (x i)) hb.continuous hlu hPaths]
  rw [Measure.map_map (Measurable.of_eval fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
    (Measurable.of_eval fun i => Measurable.of_eval fun t =>
      (((Z i (x i)).solution.adapted (min t T)).mono (ℱ.le _)).measurable)]
  rfl

include hb hσb hbb in
/-- The full literal capped reflected vector, conditional on every stopped
event, has the product of the restarted coordinate laws as its kernel. -/
theorem fixedWallJointCappedPath_stoppedFuture_law_eq_bind
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (X : ∀ i, FixedWallPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i) σ b l u U)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hHorizon : ∀ᵐ ω ∂P, r ω+T ≤ U) {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    Measure.map (fun ω (p : ι × ℝ≥0) => (X p.1).path (r ω+min p.2 T) ω) (P.restrict A) =
      (Measure.map (fun ω i => projIcc l u hlu.le ((X i).path (r ω) ω)) (P.restrict A)).bind
        (fun x => Measure.map (fixedWallJointCappedPath Z x) P) := by
  let : P.IsComplete := ⟨fun N hN => ℱ.le 0 N (hNull N hN)⟩
  let ℱr := stoppedShiftFiltration ℱ r hr
  let Br (i : ι) := fun t ω => brownianFuture (B i) r ω t
  let hBr (i : ι) := brownianFuture_isBrownianReal_of_stoppingTime (hB i) (hBa i) (hind i) hr
  let hBra (i : ι) := brownianFuture_stronglyAdapted_stoppedShiftFiltration
    (hBa i) (hB i).cont hNull hr
  let hindr (i : ι) (s t : ℝ≥0) (hst : s ≤ t) :=
    brownianFuture_increment_indep_stoppedShiftFiltration (hB i) (hBa i) (hind i) hr hst
  have hNullr (N : Set Ω) (_ : MeasurableSet N) (hNP : P N = 0) : MeasurableSet[ℱr 0] N :=
    le_stoppedShiftFiltration hr 0 _ (hNull _ hNP)
  let Zr (i : ι) (x : Icc l u) : FixedWallPicardPrefix P (Br i) (hBr i) ℱr (hBra i) (hindr i)
      σ b hσ.continuous l u T (fun _ => x.1) :=
    (exists_fixedWallPicardPrefix (hB := hBr i) (hBa := hBra i) (hind := hindr i)
      hNullr σ b Lσ Lb Cσ Cb hσ hb hσb hbb l u hlu T (fun _ => x.1)
      stronglyMeasurable_const (fun _ => x.property)).some
  have hCut : ∀ᵐ ω ∂P, r ω ≤ U := hHorizon.mono fun ω h => le_self_add.trans h
  have hCap : ∀ᵐ ω ∂P, T ≤ U-r ω := hHorizon.mono fun ω h =>
    (le_tsub_iff_left (le_self_add.trans h)).mpr (by simpa only [add_comm] using h)
  let Y (i : ι) : FixedWallPrefixEquation P (Br i) (hBr i) ℱr (hBra i) (hindr i) σ b l u T :=
    ((X i).stoppingShift hNull hr hCut).restrictPrefix (fun _ => T) hCap
      (fun _ => ContinuousMap.const _ l) (fun _ => ContinuousMap.const _ u)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  have hPast : Indep (MeasurableSpace.comap (fun ω i t => Br i t ω) inferInstance) (ℱr 0) P := by
    rw [show ℱr 0 = hr.measurableSpace from stoppedShiftFiltration_zero hr]
    have h := brownianVectorFuture_indep_of_stoppingTime hB hBa hPaths hVector hr
    apply indep_of_indep_of_le_left h
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun g : ℝ≥0 → ι → ℝ => fun i t => g t i) (by fun_prop) rfl
  have hPathsr : iIndepFun (fun i ω t => Br i t ω) P :=
    brownianVectorFuture_iIndepFun_paths hB hBa hPaths hVector hr
  have hAr : MeasurableSet[ℱr 0] A := (stoppedShiftFiltration_zero hr).symm ▸ hA
  have hLaw := fixedWallJointCappedPath_law_eq_bind Zr hlu.le hσ.lipschitzOnWith hb.lipschitzOnWith
    (fun z _ => hσb z) hlu hb.continuous Y hPast hAr
  have hAnchor (x : ι → Icc l u) :
      Measure.map (fixedWallJointCappedPath Zr x) P =
        Measure.map (fixedWallJointCappedPath Z x) P := by
    rw [fixedWallJointCappedPath_map_product hσ hb hlu Zr hPathsr,
      fixedWallJointCappedPath_map_product hσ hb hlu Z hPaths]
    congr 2
    funext i
    have hDriver := brownianFuture_identDistrib_of_stoppingTime (hB i) (hBa i) (hind i) hr
    let f := fun w : ℝ≥0 → ℝ => (w,(x i).1)
    have hf : Measurable f := measurable_id.prodMk measurable_const
    exact ((fixedWallPicardPrefix_joint_identDistrib hb.continuous hlu
      (Zr i (x i)) (Z i (x i)) (hDriver.comp hf)).comp measurable_snd).map_eq
  have hY0 : (fun ω i => (Y i).path 0 ω) = fun ω i => (X i).path (r ω) ω := by
    funext ω i
    change (X i).path (r ω+0) ω = _
    rw [add_zero]
  have hStart : (fun ω i => projIcc l u hlu.le ((Y i).path 0 ω)) =
      fun ω i => projIcc l u hlu.le ((X i).path (r ω) ω) := by
    exact congrArg (fun f ω i => projIcc l u hlu.le (f ω i)) hY0
  rw [hStart] at hLaw
  simpa only [Y, ReflectedPrefixEquation.restrictPrefix,
    ReflectedPrefixEquation.restrictPrefixOfContact, ReflectedPrefixEquation.stoppingShift_path,
    hAnchor] using hLaw

/-- The finite vector of genuine continuous reflected prefixes,
with each trajectory capped at the fixed elapsed horizon. -/
def fixedWallJointContinuousCappedPath (x : ι → Icc l u) (ω : Ω) (i : ι) :
    ContinuousMap ℝ≥0 ℝ := fixedWallPicardPrefixes_continuousPaths (fun j => Z j (x j)) i ω

omit [Fintype ι] in
theorem fixedWallJointContinuousCappedPath_measurable (x : ι → Icc l u) :
    Measurable (fixedWallJointContinuousCappedPath hσ Z x) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (((Z i (x i)).solution.adapted (min t T)).mono (ℱ.le _)).measurable

omit [Fintype ι] in
private theorem reflectedObservations_comap :
    MeasurableSpace.comap (jointPathObservations (ι := ι)) inferInstance =
      (inferInstance : MeasurableSpace (ι → ContinuousMap ℝ≥0 ℝ)) := by
  apply le_antisymm jointPathObservations_measurable.comap_le
  let m := MeasurableSpace.comap (jointPathObservations (ι := ι)) inferInstance
  have hObs : Measurable[m] (jointPathObservations (ι := ι)) := Measurable.of_comap_le le_rfl
  have hId : @Measurable (ι → ContinuousMap ℝ≥0 ℝ) (ι → ContinuousMap ℝ≥0 ℝ)
      m MeasurableSpace.pi id := by
    let : MeasurableSpace (ι → ContinuousMap ℝ≥0 ℝ) := m
    exact Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun t =>
      (measurable_pi_apply (i,t)).comp hObs
  simpa only [MeasurableSpace.comap_id] using hId.comap_le

include hb hσb hlu in
theorem measurable_fixedWallJointContinuousCappedPath_law :
    Measurable (fun x => Measure.map (fixedWallJointContinuousCappedPath hσ Z x) P) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hS' : MeasurableSet[MeasurableSpace.comap (jointPathObservations (ι := ι)) inferInstance] S := by
    rw [reflectedObservations_comap]
    exact hS
  obtain ⟨V,hV,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS'
  have he (x : ι → Icc l u) :
      Measure.map (fixedWallJointContinuousCappedPath hσ Z x) P (jointPathObservations ⁻¹' V) =
        Measure.map (fixedWallJointCappedPath Z x) P V := by
    rw [Measure.map_apply (fixedWallJointContinuousCappedPath_measurable hσ Z x)
      (jointPathObservations_measurable hV),
      Measure.map_apply (fixedWallJointCappedPath_measurable Z x) hV]
    rfl
  simp_rw [he]
  exact (Measure.measurable_coe hV).comp
    (measurable_fixedWallJointCappedPath_law Z hlu.le hσ.lipschitzOnWith hb.lipschitzOnWith
      (fun z _ => hσb z))

include hb hσb hbb in
/-- The joint restart on the Borel continuous-path space preserves the
actual reflected trajectories and the actual stopped coordinate vector. -/
theorem fixedWallJointContinuousCappedPath_stoppedFuture_law_eq_bind
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (x : ι → Icc l u)
    (X : ∀ i, FixedWallPicardPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
      σ b hσ.continuous l u U (fun _ => (x i).1))
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hHorizon : ∀ᵐ ω ∂P, r ω+T ≤ U) {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    Measure.map (fun ω i => (⟨fun t => (X i).solution.path (r ω+min t T) ω,
      ((X i).continuous_path ω).comp (continuous_const.add (continuous_id.min continuous_const))⟩ :
        ContinuousMap ℝ≥0 ℝ)) (P.restrict A) =
      (Measure.map (fun ω i => projIcc l u hlu.le ((X i).solution.path (r ω) ω)) (P.restrict A)).bind
        (fun y => Measure.map (fixedWallJointContinuousCappedPath hσ Z y) P) := by
  let Y (ω : Ω) (i : ι) : ContinuousMap ℝ≥0 ℝ := ⟨fun t => (X i).solution.path (r ω+min t T) ω,
    ((X i).continuous_path ω).comp (continuous_const.add (continuous_id.min continuous_const))⟩
  have hY : Measurable Y := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact measurable_scalar_observation (X i).solution.path
      (fun s => (((X i).solution.adapted s).mono (ℱ.le _)).measurable) (X i).continuous_path
      (fun ω => r ω+min t T) ((stopping_time_nnreal_measurable hr).add_const _)
  apply measure_map_jointPathObservations_injective
  have hK := measurable_fixedWallJointContinuousCappedPath_law hσ hb hσb hlu Z
  change Measure.map jointPathObservations (Measure.map Y (P.restrict A)) =
    Measure.map jointPathObservations ((Measure.map _ (P.restrict A)).bind _)
  rw [Measure.map_map jointPathObservations_measurable hY,
    Measure.map_bind hK.aemeasurable jointPathObservations_measurable.aemeasurable]
  have hMap (y : ι → Icc l u) := Measure.map_map (μ := P) jointPathObservations_measurable
    (fixedWallJointContinuousCappedPath_measurable hσ Z y)
  simp_rw [hMap]
  exact fixedWallJointCappedPath_stoppedFuture_law_eq_bind hσ hb hσb hbb hlu Z
    hNull hPaths hVector (fun i => (X i).solution) hr hHorizon hA

end InterlacingDiffusions.Stochastic.ScalarStartLaw
