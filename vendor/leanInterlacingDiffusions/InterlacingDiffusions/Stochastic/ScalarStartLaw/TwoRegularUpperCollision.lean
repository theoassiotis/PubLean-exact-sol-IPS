module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedWallCompactCollision
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorSurvival

/-! The stopped alternating identity for independent reflected paths
with both fixed walls. On a guard strictly outside both physical walls
the auxiliary exit condition holds on every path. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The actual terminal observation of the independent upper paths
killed at their first closed collision. -/
def reflectedCollisionKilledLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.map (X T) (P.restrict (collisionEvent X T)ᶜ)

instance isFiniteMeasure_reflectedCollisionKilledLaw {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (P : Measure Ω) [IsFiniteMeasure P] (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) :
    IsFiniteMeasure (reflectedCollisionKilledLaw P X T) := by
  unfold reflectedCollisionKilledLaw
  infer_instance

/-- The closed collision event depends only on the observation prefix. -/
theorem ae_collisionEvent_congr_prefix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X Y : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0)
    (h : ∀ᵐ ω ∂P, ∀ s ≤ T, X s ω = Y s ω) :
    collisionEvent X T =ᵐ[P] collisionEvent Y T := by
  filter_upwards [h] with ω hp
  apply propext
  constructor <;> rintro ⟨s,hs,hc⟩
  · exact ⟨s,hs,hp s hs ▸ hc⟩
  · exact ⟨s,hs,(hp s hs).symm ▸ hc⟩

/-- Agreement on the observation prefix identifies the killed law,
including the event of a collision exactly at observation. -/
theorem reflectedCollisionKilledLaw_congr_prefix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X Y : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0)
    (h : ∀ᵐ ω ∂P, ∀ s ≤ T, X s ω = Y s ω) :
    reflectedCollisionKilledLaw P X T = reflectedCollisionKilledLaw P Y T := by
  unfold reflectedCollisionKilledLaw
  have hEvent : (collisionEvent X T)ᶜ =ᵐ[P] (collisionEvent Y T)ᶜ :=
    (ae_collisionEvent_congr_prefix P X Y T h).mono fun _ hw => congrArg Not hw
  rw [Measure.restrict_congr_set hEvent]
  exact Measure.map_congr (ae_restrict_of_ae (h.mono fun _ hw => hw T le_rfl))

/-- A guard that contains every path through the observation horizon has
the full strict survival event before the time cap. -/
theorem compactVectorSurvival_eq_univ_of_forall_mem {Ω : Type*} {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXc : ∀ ω, Continuous (fun s => X s ω))
    {l u : ℝ} {H T : ℝ≥0} (hTH : T < H)
    (hMem : ∀ ω s, s ≤ T → ∀ i, X s ω i ∈ Ioo l u) :
    compactVectorSurvival X l u H (fun _ => T) = univ := by
  apply eq_univ_of_forall
  intro ω i
  exact (scalarInteriorExit_survives_iff _ l u hTH ω
    ((continuous_apply i).comp (hXc ω))).mpr (fun s hs => hMem ω s hs i)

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
    σ b hσ.continuous l u H (fun _ => x.val))

include hlu hb hσb hbb in
/-- The literal stopped alternating action on the reflected prefixes,
with strict ordering at time zero and both physical walls retained. -/
theorem integral_fixedWallCollisionKilledLaw_eq_actualScalarRows
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (x : Fin n → Icc l u) (hx : StrictMono (fun i => (x i).val))
    (X : ∀ i, FixedWallPicardPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
      σ b hσ.continuous l u U (fun _ => (x i).val))
    (anchor : Fin n) (T : ℝ≥0) (hTH : T < H) (hU : T+H ≤ U)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hBnd : ∀ y, ‖f y‖ ≤ C) :
    (∫ y, f y ∂reflectedCollisionKilledLaw P (fun t ω i => (X i).solution.path t ω) T) =
      ∫ y, chamberAlternatingExtension f y ∂Measure.pi (fun i =>
        Measure.map ((Z i (x i)).solution.path T) P) := by
  let : P.IsComplete := ⟨fun N hN => ℱ.le 0 N (hNull N hN)⟩
  let V (t : ℝ≥0) (ω : Ω) (i : Fin n) := (X i).solution.path t ω
  have hVa : StronglyAdapted ℱ V := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval (fun i => ((X i).solution.adapted t).measurable)).stronglyMeasurable
  have hVc (ω : Ω) : Continuous (fun t => V t ω) :=
    continuous_pi (fun i => (X i).continuous_path ω)
  have hV0 (ω : Ω) : V 0 ω = fun i => (x i).val := funext fun i => (X i).initial ω
  let J (y : Fin n → ℝ) (i : Fin n) := projIcc l u hlu.le (y i)
  have hJ : Measurable J := Measurable.of_eval fun i =>
    continuous_projIcc.measurable.comp (measurable_pi_apply i)
  let W (i : Fin n) (y : Icc l u) (ω : Ω) :=
    fixedWallPicardPrefixes_continuousPaths (fun _ : Unit => Z i y) () ω
  let μ (y : ℝ) := Measure.map (W anchor (projIcc l u hlu.le y)) P
  let : ∀ y, IsFiniteMeasure (μ y) := fun y => inferInstanceAs (IsFiniteMeasure (Measure.map _ P))
  have hμ (i : Fin n) (y : ℝ) : Measure.map (W i (projIcc l u hlu.le y)) P = μ y :=
    fixedWallCappedScalarLaw_eq_coordinate hσ hb hlu Z i anchor (projIcc l u hlu.le y)
  let K : Kernel (Fin n → ℝ) (Fin n → ContinuousMap ℝ≥0 ℝ) :=
    ⟨fun y => Measure.map (fixedWallJointContinuousCappedPath hσ Z (J y)) P,
      (measurable_fixedWallJointContinuousCappedPath_law hσ hb hσb hlu Z).comp hJ⟩
  let : IsMarkovKernel K := ⟨fun y => by
    change IsProbabilityMeasure (Measure.map (fixedWallJointContinuousCappedPath hσ Z (J y)) P)
    exact (Measure.isProbabilityMeasure_map_iff
      (fixedWallJointContinuousCappedPath_measurable hσ Z (J y)).aemeasurable).2 inferInstance⟩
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
    have hVm (s : ℝ≥0) : Measurable (V s) := ((hVa s).mono (ℱ.le _)).measurable
    have hry : Measurable (fun ω => V (r ω) ω) := Measurable.of_eval (fun i =>
      measurable_scalar_observation (X i).solution.path
        (fun s => ((measurable_pi_apply i).comp (hVm s))) (X i).continuous_path r
        (stopping_time_nnreal_measurable hr))
    change Measure.map (continuousCappedVectorFuture V hVc r H) (P.restrict A) =
      (Measure.map (fun ω => V (r ω) ω) (P.restrict A)).bind
        (fun y => Measure.map (fixedWallJointContinuousCappedPath hσ Z (J y)) P)
    rw [← Measure.bind_map hJ.aemeasurable
      (measurable_fixedWallJointContinuousCappedPath_law hσ hb hσb hlu Z).aemeasurable,
      Measure.map_map hJ hry]
    exact h
  have hK0 : Measure.map (continuousCappedVectorFuture V hVc (fun _ => 0) H) P =
      K (fun i => (x i).val) := by
    have h := hRestart (isStoppingTime_const ℱ (0 : ℝ≥0)) (fun _ => zero_le)
      (A := univ) MeasurableSet.univ
    simpa only [Measure.restrict_univ,hV0,Measure.map_const,measure_univ,one_smul,
      Measure.dirac_bind (Kernel.measurable K)] using h
  let gL := l - 1
  let gU := u + 1
  have hGuard : Icc l u ⊆ Ioo gL gU := fun y hy =>
    ⟨by dsimp [gL]; linarith [hy.1],by dsimp [gU]; linarith [hy.2]⟩
  have hAll : compactVectorSurvival V gL gU H (fun _ => T) = univ := by
    exact compactVectorSurvival_eq_univ_of_forall_mem V hVc hTH
      (fun ω s _ i => hGuard ((X i).path_mem ω s))
  have hLaw : compactCollisionKilledLaw P V gL gU H T id = reflectedCollisionKilledLaw P V T := by
    simp only [compactCollisionKilledLaw, reflectedCollisionKilledLaw, hAll, inter_univ, id_eq]
  have hScalar (i : Fin n) :
      compactObservationLaw (μ ((x i).val)) gL gU H id T =
        Measure.map ((Z i (x i)).solution.path T) P := by
    unfold compactObservationLaw
    rw [← hμ i, projIcc_of_mem hlu.le (x i).property]
    have hW : Measurable (W i (x i)) :=
      ContinuousMap.measurable_iff_eval.mpr fun s =>
        (((Z i (x i)).solution.adapted (min s H)).mono (ℱ.le _)).measurable
    have hS : MeasurableSet {w : ContinuousMap ℝ≥0 ℝ | T < compactContinuousPathExit gL gU H w} :=
      measurableSet_lt measurable_const (measurable_compactContinuousPathExit _ _ _)
    rw [Measure.restrict_map hW hS]
    have hS' : W i (x i) ⁻¹' {w : ContinuousMap ℝ≥0 ℝ |
        T < compactContinuousPathExit gL gU H w} = univ := by
      apply eq_univ_of_forall
      intro ω
      let Y (s : ℝ≥0) (ω : Ω) := (Z i (x i)).solution.path (min s H) ω
      have hY (ω : Ω) : Continuous (fun s => Y s ω) :=
        ((Z i (x i)).continuous_path ω).comp (continuous_id.min continuous_const)
      change T < compactContinuousPathExit gL gU H ⟨fun s => Y s ω,hY ω⟩
      rw [compactContinuousPathExit_eq Y hY]
      exact (scalarInteriorExit_survives_iff Y gL gU hTH ω (hY ω)).mpr
        (fun s _ => hGuard ((Z i (x i)).path_mem ω (min s H)))
    simp only [hS',Measure.restrict_univ,id_eq]
    rw [Measure.map_map (ContinuousMap.measurable_eval T) hW]
    change Measure.map ((Z i (x i)).solution.path (min T H)) P = _
    rw [min_eq_left hTH.le]
  rw [← hLaw]
  have h := integral_compactCollisionKilledLaw_eq_of_cappedFuture V hVa hVc
    (fun i => (x i).val) hx hV0 gL gU H T H hTH hTH.le μ K hK hK0
    (fun hA => hRestart (cappedCollisionTime_isStoppingTime ℱ V hVa hVc T)
      (cappedCollisionTime_le V T) hA) id measurable_id (strictMono_id.strictMonoOn _) f hf C hC hBnd
  simpa only [hScalar] using h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
