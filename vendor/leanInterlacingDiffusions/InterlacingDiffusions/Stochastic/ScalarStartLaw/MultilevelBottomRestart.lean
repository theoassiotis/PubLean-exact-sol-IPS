module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomCompact
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactRestartLaw

/-! Actual compact scalar restart at a deterministic time for a random
start. The lower row uses the original compact killed transition. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.CanonicalItoTimeShift
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ}

namespace RandomInitialScalarSolution

variable {σ : ℝ → ℝ} {hσc : Continuous σ} {ξ : Ω → ℝ}

/-- The same path on the shifted Brownian basis, with its actual random
state as the new initial value. -/
def shifted (Z : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc ξ) (s : ℝ≥0) :
    RandomInitialScalarSolution P (shiftedBrownian B s) (shiftedBrownian_isBrownian hB s)
      (shiftedFiltration ℱ s) (shiftedBrownian_adapted ℱ B hBa s)
      (shiftedBrownian_increment_indep ℱ B hind s) σ hσc (Z.path s) where
  path t := Z.path (s+t)
  adapted t := Z.adapted (s+t)
  continuous_path ω := (Z.continuous_path ω).comp (continuous_const.add continuous_id)
  initial ω := congrArg (fun t => Z.path t ω) (add_zero s)
  equation := by
    let K := fun t ω => σ (Z.path t ω)
    have hKa : StronglyAdapted ℱ K := fun t => hσc.comp_stronglyMeasurable (Z.adapted t)
    have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
      Eventually.of_forall fun ω => hσc.comp (Z.continuous_path ω)
    have hs := continuousLocalIto_timeShift hB ℱ hBa hind K hKa hKc s
    filter_upwards [Z.equation,hs] with ω hZ hShift t
    rw [hZ (s+t), hZ s]
    change ξ ω + continuousLocalIto hB ℱ hBa hind K hKa hKc (s+t) ω =
      ξ ω + continuousLocalIto hB ℱ hBa hind K hKa hKc s ω +
        continuousLocalIto (shiftedBrownian_isBrownian hB s) (shiftedFiltration ℱ s)
          (shiftedBrownian_adapted ℱ B hBa s) (shiftedBrownian_increment_indep ℱ B hind s)
          (shiftedIntegrand K s) (shiftedIntegrand_adapted ℱ K hKa s)
          (shiftedIntegrand_continuous K hKc s) t ω
    rw [← hShift t]
    ring

/-- Earlier-event restart of the whole actual bounded Lipschitz solution,
with the deterministic-start family on the original Brownian basis. -/
theorem future_pathLaw_eq_bind {L C : ℝ≥0} (hσ : LipschitzWith L σ)
    (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (X : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσ.continuous ξ)
    (Z : ∀ x, GlobalScalarSolution P B hB ℱ hBa hind σ hσ.continuous x)
    (s : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    Measure.map (fun ω t => X.path (s+t) ω) (P.restrict A) =
      (Measure.map (X.path s) (P.restrict A)).bind
        (fun y => Measure.map (fun ω t => (Z y).path t ω) P) := by
  let ℱs := shiftedFiltration ℱ s
  let Bs := shiftedBrownian B s
  have h₀ : ℱs 0 = ℱ s := by simp [ℱs,shiftedFiltration]
  let hBs := shiftedBrownian_isBrownian hB s
  let hBsa := shiftedBrownian_adapted ℱ B hBa s
  let hinds := shiftedBrownian_increment_indep ℱ B hind s
  have hnulls (N) (hN : MeasurableSet N) (hNP : P N = 0) : MeasurableSet[ℱs 0] N := by
    rw [h₀]
    exact ℱ.mono bot_le _ (hnull N hN hNP)
  let Y (y : ℝ) : GlobalScalarSolution P Bs hBs ℱs hBsa hinds σ hσ.continuous y :=
    (exists_global_scalar_bounded hBs ℱs hBsa hinds hnulls σ L C hσ hσb y).some
  have hInd : Indep (MeasurableSpace.comap (fun ω t => Bs t ω) inferInstance) (ℱs 0) P := by
    rw [h₀]
    exact brownianFuture_indep_const hBa hind s
  have hAs : MeasurableSet[ℱs 0] A := h₀.symm ▸ hA
  have hLaw := randomInitialScalarSolution_pathLaw_eq_bind_of_initial hσ hσb Y
    (X.shifted s) hInd hAs
  have hZ (y : ℝ) : Measure.map (fun ω t => (Y y).path t ω) P =
      Measure.map (fun ω t => (Z y).path t ω) P :=
    (global_scalar_path_identDistrib hBs hB ℱs ℱ hBsa hBa hinds hind σ L C hσ hσb y (Y y) (Z y)).map_eq
  simpa only [shifted,hZ] using hLaw

end RandomInitialScalarSolution

/-- A random-start prefix whose surviving transition is the actual
compact kernel, on every event at the earlier deterministic time. -/
structure RandomInitialCompactRestart (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (l u : ℝ) (T : ℝ≥0) (ξ : Ω → ℝ)
    (F : CompactScalarKernelFamily a b l u T hB ℱ hBa hind) where
  stage : RandomInitialInteriorPrefix P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u ξ T
  restart : ∀ s t, s+t < T → ∀ D : Set Ω, MeasurableSet[ℱ s] D →
    Measure.map (stage.path (s+t)) (P.restrict (D ∩ {ω |
      s+t < scalarInteriorExit stage.path l u T ω})) =
    (Measure.map (stage.path s) (P.restrict (D ∩ {ω |
      s < scalarInteriorExit stage.path l u T ω}))).bind
      (fun y => extendStartKernel measurableSet_Ioo F.kernel (y,t))

/-- The scale construction gives a random-start compact stage with its
actual earlier-event restart identity. -/
theorem exists_randomInitialCompactRestart
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {A l u C c : ℝ} (hAl : A < l) (hlu : l < u) (huC : u < C) (hI : Icc A C ⊆ I)
    (hc : c ∈ I) {T : ℝ≥0} (hT : 0 < T) (ξ : Ω → ℝ)
    (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ : ∀ ω, ξ ω ∈ Ioo l u)
    (F : CompactScalarKernelFamily a b l u T hB ℱ hBa hind) :
    Nonempty (RandomInitialCompactRestart P ℱ hB hBa hind a b l u T ξ F) := by
  let p := scalarScalePrimitive a b c 1
  have hξ' (ω : Ω) : ξ ω ∈ Icc A C :=
    ⟨hAl.le.trans (hξ ω).1.le, (hξ ω).2.le.trans huC.le⟩
  have hAC := hAl.trans (hlu.trans huC)
  obtain ⟨M⟩ := exists_regular_scale_model R A C c hAC hI hc
  have hp : ContinuousOn p (Icc A C) :=
    (R.scalePrimitive_contDiffOn hc 1).continuousOn.mono hI
  have hm : StronglyMeasurable[ℱ 0] (p ∘ ξ) := by
    let : MeasurableSpace Ω := ℱ 0
    exact ((continuousOn_iff_continuous_domRestrict.mp hp).measurable.comp
      (hξa.measurable.subtype_mk (h := hξ'))).stronglyMeasurable
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  have hM : MemLp (p ∘ ξ) 2 P :=
    MemLp.of_bound (hm.mono (ℱ.le 0)).aestronglyMeasurable D
      (Eventually.of_forall fun ω => hD _ (hξ' ω))
  obtain ⟨X⟩ := exists_randomInitialScalarSolution_bounded (hB := hB) (hBa := hBa)
    (hind := hind) hnull M.L M.D M.lip M.bound (p ∘ ξ) hm hM
  obtain ⟨S,hS,hSClock⟩ := regularScaleModel_randomInitial_toPrefix R M hc hAl hlu huC hI hT hξ X
  let Z (z : ℝ) :=
    (exists_global_scalar_bounded hB ℱ hBa hind hnull M.noise M.L M.D M.lip M.bound z).some
  have hModel (y : Ioo l u) := M.toStoppedAtAnchor R A l y.val u C c hc
    hAl y.property.1 y.property.2 huC hI T hT (Z (p y.val))
  choose U hU _ q hq using hModel
  have hIn : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hI
  have hKernel (y : Ioo l u) (t : ℝ≥0) :
      F.kernel (y,t) = (U y).killedLaw t := by
    rw [F.kernel_apply]
    exact le_antisymm
      (killedLaw_mono_of_nested R le_rfl y.property.2 y.property.1 le_rfl hIn hT hT le_rfl
        (F.stopped y) (U y) (F.cap y) (q y) (F.bounded y) (hq y) t)
      (killedLaw_mono_of_nested R le_rfl y.property.2 y.property.1 le_rfl hIn hT hT le_rfl
        (U y) (F.stopped y) (q y) (F.cap y) (hq y) (F.bounded y) t)
  refine ⟨⟨S,?_⟩⟩
  intro s t hst D hD
  let E := D ∩ {ω | s < scalarInteriorExit S.path l u T ω}
  have hE : MeasurableSet[ℱ s] E := hD.inter (by
    simpa only [compl_ofPred,not_le,WithTop.coe_lt_coe] using (S.exit_isStoppingTime s).compl)
  have hEm : MeasurableSet E := ℱ.le s _ hE
  let η := X.path s
  let W := fun r ω => X.path (s+r) ω
  have hZ (z : ℝ) (r : ℝ≥0) : Measurable ((Z z).path r) :=
    (((Z z).adapted r).mono (ℱ.le r)).measurable
  have hW (r : ℝ≥0) : Measurable (W r) :=
    ((X.adapted (s+r)).mono (ℱ.le (s+r))).measurable
  have hη : Measurable η := ((X.adapted s).mono (ℱ.le s)).measurable
  have hK := measurable_globalScalarSolution_pathLaw M.lip Z
  let H (z : ℝ) := Measure.map (M.inverse ∘ (Z z).path t) (P.restrict {ω |
    t < scalarInteriorExit (fun r => M.inverse ∘ (Z z).path r) l u T ω})
  have hMapped : Measurable (fun z => Measure.map (fun ω r => M.inverse ((Z z).path r ω)) P) := by
    let m : RealPath → RealPath := fun w r => M.inverse (w r)
    have hm : Measurable m := Measurable.of_eval
      (fun r => M.smooth.continuous.measurable.comp (measurable_pi_apply r))
    simp_rw [show ∀ z, Measure.map (fun ω r => M.inverse ((Z z).path r ω)) P =
        Measure.map m (Measure.map (fun ω r => (Z z).path r ω) P) from
      fun z => (Measure.map_map hm (Measurable.of_eval (hZ z))).symm]
    exact (Measure.measurable_map m hm).comp hK
  have hHm : Measurable H := (measurable_compact_killed_law_of_pathLaw _
    (fun z r => M.smooth.continuous.measurable.comp (hZ z r))
    (fun z => Eventually.of_forall fun ω => M.smooth.continuous.comp ((Z z).continuous_path ω))
    hMapped l u T).comp (measurable_id.prodMk measurable_const)
  let K (y : ℝ) := extendStartKernel measurableSet_Ioo F.kernel (y,t)
  have hKm : Measurable K :=
    (extendStartKernel measurableSet_Ioo F.kernel).measurable.comp (measurable_id.prodMk measurable_const)
  have hLaw := X.future_pathLaw_eq_bind M.lip M.bound hnull Z s hE
  have hShift := map_compact_survivors_eq_bind_of_pathLaw
    (fun z => (Z z).path) hZ (fun z => (Z z).continuous_path) hK W hW
    (fun ω => (X.continuous_path ω).comp (continuous_const.add continuous_id))
    η hLaw M.inverse M.smooth.continuous l u T t
  have hEvent : E ∩ {ω | t < scalarInteriorExit (fun r => M.inverse ∘ W r) l u T ω} =
      D ∩ {ω | s+t < scalarInteriorExit S.path l u T ω} := by
    ext ω
    have he := scalarInteriorExit_survives_timeShift_iff S.path l u T s t ω (S.continuous_path ω)
    have hR : t < T-s := lt_tsub_iff_left.mpr hst
    have ht : t < T := (le_add_of_nonneg_left s.coe_nonneg).trans_lt hst
    have hC := scalarInteriorExit_survival_eq_of_lt_caps (fun r => S.path (s+r))
      l u ht hR ω ((S.continuous_path ω).comp (continuous_const.add continuous_id))
    have hEq : (fun r => M.inverse ∘ W r) = (fun r => S.path (s+r)) := by
      rw [hS]
      rfl
    change (ω ∈ D ∧ s < scalarInteriorExit S.path l u T ω) ∧
      t < scalarInteriorExit (fun r => M.inverse ∘ W r) l u T ω ↔
      ω ∈ D ∧ s+t < scalarInteriorExit S.path l u T ω
    rw [hEq,hC,he]
    tauto
  rw [hEvent] at hShift
  have hObs (r : ℝ≥0) : S.path r = M.inverse ∘ X.path r := by rw [hS]; rfl
  rw [hObs (s+t), hObs s]
  change _ = (Measure.map (M.inverse ∘ η) (P.restrict E)).bind K
  refine hShift.trans ?_
  rw [← Measure.map_map M.smooth.continuous.measurable hη,
    Measure.bind_map M.smooth.continuous.measurable.aemeasurable hKm.aemeasurable]
  change (Measure.map η (P.restrict E)).bind H =
    (Measure.map η (P.restrict E)).bind (K ∘ M.inverse)
  rw [Measure.bind_map hη.aemeasurable hHm.aemeasurable,
    Measure.bind_map hη.aemeasurable (hKm.comp M.smooth.continuous.measurable).aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards [ae_restrict_mem hEm] with ω hω
  have hStrict : s < scalarInteriorExit S.path l u T ω := hω.2
  let y := S.path s ω
  have hy : y ∈ Ioo l u := by
    have hs := boundedClosedExitTime_before (scalarInteriorSensor S.path l u) T ω s hStrict
    change 0 < min (y-l) (u-y) at hs
    exact ⟨sub_pos.mp (lt_min_iff.mp hs).1, sub_pos.mp (lt_min_iff.mp hs).2⟩
  have h1 : (0 : ℝ) < 1 := by norm_num
  have hmp := R.scalePrimitive_strictMonoOn hc h1
  have hηI : η ω ∈ Icc (p A) (p C) := by
    have hs : s < scalarInteriorExit X.path (p l) (p u) T ω := (hSClock ω).symm ▸ hStrict
    have hi := boundedClosedExitTime_before (scalarInteriorSensor X.path (p l) (p u)) T ω s hs
    change 0 < min (η ω-p l) (p u-η ω) at hi
    exact ⟨(hmp (hI ⟨le_rfl,hAC.le⟩) (hIn (left_mem_Icc.mpr hlu.le)) hAl).le.trans
      (sub_pos.mp (lt_min_iff.mp hi).1).le,
      (sub_pos.mp (lt_min_iff.mp hi).2).le.trans
        (hmp (hIn (right_mem_Icc.mpr hlu.le)) (hI ⟨hAC.le,le_rfl⟩) huC).le⟩
  have hηImage : η ω ∈ p '' I := by
    have hi : Icc (p A) (p C) ⊆ p '' I := by
      rw [← R.scalePrimitive_image_segment hc h1 hAC.le hI]
      exact image_mono hI
    exact hi hηI
  have hyEq : M.inverse (η ω) = y := (congrFun (hObs s) ω).symm
  have hpy : p y = η ω := by
    rw [← hyEq,(M.inverse_eq _ hηI).self_of_nhds]
    exact ScalarDiffusionRegularOn.scale_scaleInverse hηImage
  let z : Ioo l u := ⟨y,hy⟩
  change H (η ω) = K (M.inverse (η ω))
  rw [hyEq,← hpy]
  change H (p z.val) = extendStartKernel measurableSet_Ioo F.kernel (z.val,t)
  rw [extendStartKernel_apply_of_mem _ _ _ z.property,hKernel z t]
  dsimp only [H,ScalarStoppedPrefixSDE.killedLaw]
  rw [hU z]
  rfl

end InterlacingDiffusions.Stochastic.ScalarStartLaw
