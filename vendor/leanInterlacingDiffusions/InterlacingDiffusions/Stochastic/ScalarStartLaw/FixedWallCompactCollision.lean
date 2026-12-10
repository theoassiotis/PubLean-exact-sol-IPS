module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedWallJointStoppedLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CappedCollisionIdentity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallKilling
public import MatrixBougerol.PicardLawTransportBrownian

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin n → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u : ℝ} {H U : ℝ≥0}
  {Lσ Lb Cσ Cb : ℝ≥0}
  (hσ : LipschitzWith Lσ σ) (hb : LipschitzWith Lb b)
  (hσb : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ)) (hbb : ∀ z, ‖b z‖ ≤ (Cb : ℝ))
  (hlu : l < u)
  (Z : ∀ i (x : Icc l u), FixedWallPicardPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
    σ b hσ.continuous l u H (fun _ => x.1))

include hb hσb hbb in
/-- For actual independent reflected prefixes, kill at first collision or
first hit of the artificial end. The genuine reflecting endpoint is inside
the guard interval and remains live in this identity. -/
theorem integral_fixedWall_guardedCollisionKilledLaw_eq
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (x : Fin n → Icc l u) (hx : StrictMono (fun i => (x i).1))
    (X : ∀ i, FixedWallPicardPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
      σ b hσ.continuous l u U (fun _ => (x i).1))
    (μ : ℝ → Measure (ContinuousMap ℝ≥0 ℝ)) [∀ z, IsFiniteMeasure (μ z)]
    (hμ : ∀ (i : Fin n) (y : ℝ), Measure.map
      (fun ω => fixedWallPicardPrefixes_continuousPaths (fun _ : Unit => Z i (projIcc l u hlu.le y)) () ω) P =
        μ y)
    (isLower : Bool) (T : ℝ≥0) (hTH : T < H) (hU : T+H ≤ U)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hBnd : ∀ y, ‖f y‖ ≤ C) :
    (∫ y, f y ∂compactCollisionKilledLaw P (fun t ω i => (X i).solution.path t ω)
      (oneWallGuardLower isLower l) (oneWallGuardUpper isLower u) H T id) =
      ∫ y, chamberAlternatingExtension f y ∂Measure.pi (fun i =>
        compactObservationLaw (μ ((x i).1)) (oneWallGuardLower isLower l)
          (oneWallGuardUpper isLower u) H id T) := by
  let : P.IsComplete := ⟨fun N hN => ℱ.le 0 N (hNull N hN)⟩
  let V (t : ℝ≥0) (ω : Ω) (i : Fin n) := (X i).solution.path t ω
  have hVa : StronglyAdapted ℱ V := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval (fun i => ((X i).solution.adapted t).measurable)).stronglyMeasurable
  have hVc : ∀ ω, Continuous (fun t => V t ω) :=
    fun ω => continuous_pi (fun i => (X i).continuous_path ω)
  have hV0 (ω : Ω) : V 0 ω = fun i => (x i).1 := funext fun i => (X i).initial ω
  let J (y : Fin n → ℝ) (i : Fin n) := projIcc l u hlu.le (y i)
  have hJ : Measurable J := Measurable.of_eval fun i =>
    continuous_projIcc.measurable.comp (measurable_pi_apply i)
  let K : Kernel (Fin n → ℝ) (Fin n → ContinuousMap ℝ≥0 ℝ) :=
    ⟨fun y => Measure.map (fixedWallJointContinuousCappedPath hσ Z (J y)) P,
      (measurable_fixedWallJointContinuousCappedPath_law hσ hb hσb hlu Z).comp hJ⟩
  let : IsMarkovKernel K := ⟨fun y => by
    change IsProbabilityMeasure (Measure.map (fixedWallJointContinuousCappedPath hσ Z (J y)) P)
    exact (Measure.isProbabilityMeasure_map_iff (fixedWallJointContinuousCappedPath_measurable hσ Z (J y)).aemeasurable).2 inferInstance⟩
  have hK (y : Fin n → ℝ) : K y = Measure.pi (fun i => μ (y i)) := by
    change Measure.map (fun ω i => fixedWallPicardPrefixes_continuousPaths (fun j => Z j (J y j)) i ω) P = _
    rw [fixedWallPicardPrefixes_product_continuousReadoutLaw (fun i => Z i (J y i))
      hb.continuous hlu hPaths (fun _ w => w) (fun _ => measurable_id)]
    exact congrArg Measure.pi (funext fun i => hμ i (y i))
  have hRestart {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
      (hrT : ∀ ω, r ω ≤ T) {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
      Measure.map (continuousCappedVectorFuture V hVc r H) (P.restrict A) =
        (Measure.map (fun ω => V (r ω) ω) (P.restrict A)).bind K := by
    have hBound := ae_of_all P (fun ω => (add_le_add_left (hrT ω) H).trans hU)
    have h := fixedWallJointContinuousCappedPath_stoppedFuture_law_eq_bind hσ hb hσb hbb hlu Z
      hNull hPaths hVector x X hr hBound hA
    have hVm : ∀ t, Measurable (V t) := fun t => ((hVa t).mono (ℱ.le _)).measurable
    have hry : Measurable (fun ω => V (r ω) ω) := Measurable.of_eval (fun i =>
      measurable_scalar_observation (X i).solution.path
        (fun t => ((measurable_pi_apply i).comp (hVm t))) (X i).continuous_path r
        (stopping_time_nnreal_measurable hr))
    change Measure.map (continuousCappedVectorFuture V hVc r H) (P.restrict A) =
      (Measure.map (fun ω => V (r ω) ω) (P.restrict A)).bind
        (fun y => Measure.map (fixedWallJointContinuousCappedPath hσ Z (J y)) P)
    rw [← Measure.bind_map hJ.aemeasurable
      (measurable_fixedWallJointContinuousCappedPath_law hσ hb hσb hlu Z).aemeasurable,
      Measure.map_map hJ hry]
    exact h
  have hK0 : Measure.map (continuousCappedVectorFuture V hVc (fun _ => 0) H) P =
      K (fun i => (x i).1) := by
    have h := hRestart (isStoppingTime_const ℱ (0 : ℝ≥0)) (fun _ => zero_le)
      (A := univ) MeasurableSet.univ
    simpa only [Measure.restrict_univ,hV0,Measure.map_const,measure_univ,one_smul,
      Measure.dirac_bind (Kernel.measurable K)] using h
  exact integral_compactCollisionKilledLaw_eq_of_cappedFuture V hVa hVc (fun i => (x i).1)
    hx hV0 (oneWallGuardLower isLower l) (oneWallGuardUpper isLower u) H T H hTH hTH.le
    μ K hK hK0 (fun hA => hRestart (cappedCollisionTime_isStoppingTime ℱ V hVa hVc T)
      (cappedCollisionTime_le V T) hA)
    id measurable_id (strictMono_id.strictMonoOn _) f hf C hC hBnd

private theorem map_continuousScalarObservations_injective :
    Function.Injective (Measure.map (fun w : ContinuousMap ℝ≥0 ℝ => fun t => w t)) := by
  let obs := fun w : ContinuousMap ℝ≥0 ℝ => fun t => w t
  have hm : Measurable obs := Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  have he : MeasurableSpace.comap obs inferInstance =
      (inferInstance : MeasurableSpace (ContinuousMap ℝ≥0 ℝ)) := by
    apply le_antisymm hm.comap_le
    let m := MeasurableSpace.comap obs inferInstance
    have hObs : Measurable[m] obs := Measurable.of_comap_le le_rfl
    have hi : @Measurable _ _ m ContinuousMap.measurableSpace id := by
      let : MeasurableSpace (ContinuousMap ℝ≥0 ℝ) := m
      exact ContinuousMap.measurable_iff_eval.mpr fun t => (measurable_pi_apply t).comp hObs
    simpa only [MeasurableSpace.comap_id] using hi.comap_le
  intro μ ν h
  apply Measure.ext
  intro A hA
  have hA' : MeasurableSet[MeasurableSpace.comap obs inferInstance] A := he.symm ▸ hA
  obtain ⟨C,hC,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA'
  have heq := congrArg (fun q : Measure (ℝ≥0 → ℝ) => q C) h
  change (μ.map obs) C = (ν.map obs) C at heq
  simpa only [Measure.map_apply hm hC] using heq

include hb hlu in
/-- Actual compact reflected prefixes with equal starting values have
the same continuous path law on any of the coordinate Brownian drivers. -/
theorem fixedWallCappedScalarLaw_eq_coordinate [P.IsComplete] (i j : Fin n) (y : Icc l u) :
    Measure.map (fun ω => fixedWallPicardPrefixes_continuousPaths (fun _ : Unit => Z i y) () ω) P =
      Measure.map (fun ω => fixedWallPicardPrefixes_continuousPaths (fun _ : Unit => Z j y) () ω) P := by
  let A (k : Fin n) (ω : Ω) := fixedWallPicardPrefixes_continuousPaths (fun _ : Unit => Z k y) () ω
  have hA (k : Fin n) : Measurable (A k) :=
    ContinuousMap.measurable_iff_eval.mpr fun t => (((Z k y).solution.adapted (min t H)).mono (ℱ.le _)).measurable
  have hObs : Measurable (fun w : ContinuousMap ℝ≥0 ℝ => fun t => w t) :=
    Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  have hDriver := MatrixBougerol.PicardLawTransportBrownian.brownian_path_identDistrib
    (hB i).toIsPreBrownianReal (hB j).toIsPreBrownianReal
    (fun t => (((hBa i) t).mono (ℱ.le t)).measurable)
    (fun t => (((hBa j) t).mono (ℱ.le t)).measurable)
  let lift (w : ℝ≥0 → ℝ) := (w,y.1)
  have hlift : Measurable lift := measurable_id.prodMk measurable_const
  have hLaw := ((fixedWallPicardPrefix_joint_identDistrib hb.continuous hlu
    (Z i y) (Z j y) (hDriver.comp hlift)).comp measurable_snd).map_eq
  apply map_continuousScalarObservations_injective
  change Measure.map _ (Measure.map (A i) P) = Measure.map _ (Measure.map (A j) P)
  rw [Measure.map_map hObs (hA i), Measure.map_map hObs (hA j)]
  exact hLaw

include Z hlu hb hσb hbb in
/-- The alternating test identity against the actual compact one-wall
scalar marginals. The guard retains the reflecting endpoint. -/
theorem integral_fixedWall_guardedCollisionKilledLaw_eq_actualScalarRows
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (x : Fin n → Icc l u) (hx : StrictMono (fun i => (x i).1))
    (X : ∀ i, FixedWallPicardPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
      σ b hσ.continuous l u U (fun _ => (x i).1))
    (anchor : Fin n) (isLower : Bool) {σ₀ b₀ : ℝ → ℝ}
    (F : ∀ i (y : Icc l u), CompactScalarOneWallSolution P (B i) (hB i) ℱ (hBa i) (hind i)
      σ₀ b₀ isLower l u (fun _ => y.1))
    (hσ₀ : LipschitzOnWith Lσ σ₀ (Icc l u)) (hb₀ : LipschitzOnWith Lb b₀ (Icc l u))
    (hσeq : ∀ y ∈ Icc l u, σ y = σ₀ y) (hbeq : ∀ y ∈ Icc l u, b y = b₀ y)
    (T : ℝ≥0) (hTH : T < H) (hU : T+H ≤ U)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hBnd : ∀ y, ‖f y‖ ≤ C) :
    (∫ y, f y ∂compactCollisionKilledLaw P (fun t ω i => (X i).solution.path t ω)
      (oneWallGuardLower isLower l) (oneWallGuardUpper isLower u) H T id) =
      ∫ y, chamberAlternatingExtension f y ∂Measure.pi (fun i =>
        compactScalarOneWallKernel (F i) (x i) T) := by
  let : P.IsComplete := ⟨fun N hN => ℱ.le 0 N (hNull N hN)⟩
  let W (i : Fin n) (y : Icc l u) (ω : Ω) :=
    fixedWallPicardPrefixes_continuousPaths (fun _ : Unit => Z i y) () ω
  let μ (y : ℝ) := Measure.map (W anchor (projIcc l u hlu.le y)) P
  let : ∀ y, IsFiniteMeasure (μ y) := fun y => inferInstanceAs (IsFiniteMeasure (Measure.map _ P))
  have hμ (i : Fin n) (y : ℝ) : Measure.map (W i (projIcc l u hlu.le y)) P = μ y :=
    fixedWallCappedScalarLaw_eq_coordinate hσ hb hlu Z i anchor (projIcc l u hlu.le y)
  rw [integral_fixedWall_guardedCollisionKilledLaw_eq hσ hb hσb hbb hlu Z hNull hPaths hVector
    x hx X μ hμ isLower T hTH hU f hf C hC hBnd]
  congr 2
  funext i
  rw [← hμ i, projIcc_of_mem hlu.le (x i).property, compactObservationLaw]
  have hW : Measurable (W i (x i)) :=
    ContinuousMap.measurable_iff_eval.mpr fun t =>
      (((Z i (x i)).solution.adapted (min t H)).mono (ℱ.le _)).measurable
  have hS : MeasurableSet {w : ContinuousMap ℝ≥0 ℝ | T < compactContinuousPathExit
      (oneWallGuardLower isLower l) (oneWallGuardUpper isLower u) H w} :=
    measurableSet_lt measurable_const (measurable_compactContinuousPathExit _ _ _)
  simp only [id_eq]
  rw [Measure.restrict_map hW hS,
    Measure.map_map (ContinuousMap.measurable_eval T) hW,
    compactScalarOneWallKernel_eq_guarded_capped (F i) (Z i) hlu.le Lσ Lb hσ₀ hb₀ hσeq hbeq _ _ hTH]
  congr 2
  ext ω
  exact iff_of_eq (congrArg (T < ·) (compactContinuousPathExit_eq
    (fun t => (Z i (x i)).solution.path (min t H))
    (fun ω => ((Z i (x i)).continuous_path ω).comp (continuous_id.min continuous_const))
    (oneWallGuardLower isLower l) (oneWallGuardUpper isLower u) H ω))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
