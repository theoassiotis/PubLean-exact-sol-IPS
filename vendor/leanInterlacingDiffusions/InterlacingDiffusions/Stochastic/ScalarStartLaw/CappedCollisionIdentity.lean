module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactKilledKMIdentity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorSurvival

@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Multiplying a future law by the past parameter's point mass keeps
the actual observed value of that parameter in each future integral. -/
private theorem integral_bind_elapsed_parameter {H D E : Type*}
    [MeasurableSpace H] [MeasurableSpace D] [MeasurableSpace E]
    (μ : Measure (H × D)) [IsFiniteMeasure μ]
    (K : Kernel D E) [IsMarkovKernel K]
    (G : H × E → ℝ) (hG : Measurable G) (C : ℝ) (hB : ∀ p, ‖G p‖ ≤ C) :
    (∫ p, G p ∂μ.bind ((Kernel.id : Kernel H H) ∥ₖ K)) =
      ∫ a, (∫ e, G (a.1,e) ∂K a.2) ∂μ := by
  let J := (Kernel.id : Kernel H H) ∥ₖ K
  let F : (H × D) × (H × E) → ℝ := G ∘ Prod.snd
  have hFin : IsFiniteMeasure (μ ⊗ₘ J) := inferInstance
  have hInt : Integrable F (μ ⊗ₘ J) :=
    (integrable_const C).mono' (hG.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ (fun a => hB a.2))
  change (∫ p, G p ∂J ∘ₘ μ) = _
  rw [← Measure.snd_compProd μ J]
  change (∫ p, G p ∂Measure.map Prod.snd (μ ⊗ₘ J)) = _
  rw [integral_map measurable_snd.aemeasurable hG.aestronglyMeasurable]
  change (∫ p, F p ∂μ ⊗ₘ J) = _
  rw [Measure.integral_compProd hInt]
  apply integral_congr_ae
  filter_upwards [] with a
  change (∫ p, G p ∂J a) = _
  rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.dirac_prod,
    integral_map measurable_prodMk_left.aemeasurable hG.aestronglyMeasurable]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ}

def continuousCappedVectorFuture (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (r : Ω → ℝ≥0) (H : ℝ≥0)
    (ω : Ω) (i : Fin n) : ContinuousMap ℝ≥0 ℝ :=
  ⟨fun t => X (r ω+min t H) ω i,
    (continuous_apply i).comp ((hX ω).comp (continuous_const.add (continuous_id.min continuous_const)))⟩

theorem measurable_continuousCappedVectorFuture (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (hXm : ∀ t, Measurable (X t))
    (r : Ω → ℝ≥0) (hr : Measurable r) (H : ℝ≥0) :
    Measurable (continuousCappedVectorFuture X hX r H) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact measurable_scalar_observation (fun s ω => X s ω i)
    (fun s => (measurable_pi_apply i).comp (hXm s))
    (fun ω => (continuous_apply i).comp (hX ω)) _ (hr.add_const _)

theorem continuousCappedVectorFuture_survives_iff (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (r : Ω → ℝ≥0) (H : ℝ≥0)
    (l u : ℝ) (V : ℝ≥0) (ω : Ω) (i : Fin n) {s : ℝ≥0} (hH : s ≤ H) (hV : s < V) :
    s < compactContinuousPathExit l u V (continuousCappedVectorFuture X hX r H ω i) ↔
      s < scalarInteriorExit (fun t ω' => X (r ω+t) ω' i) l u V ω := by
  let W (t : ℝ≥0) (_ : Ω) := continuousCappedVectorFuture X hX r H ω i t
  have hW : ∀ ω', Continuous (fun t => W t ω') := fun _ => (continuousCappedVectorFuture X hX r H ω i).continuous
  rw [show compactContinuousPathExit l u V (continuousCappedVectorFuture X hX r H ω i) =
    scalarInteriorExit W l u V ω from compactContinuousPathExit_eq W hW l u V ω]
  rw [scalarInteriorExit_survives_iff W l u hV ω (hW ω),
    scalarInteriorExit_survives_iff _ l u hV ω
      ((continuous_apply i).comp ((hX ω).comp (continuous_const.add continuous_id)))]
  apply forall_congr'
  intro t
  refine forall_congr' (fun ht => ?_)
  change X (r ω+min t H) ω i ∈ Ioo l u ↔ X (r ω+t) ω i ∈ Ioo l u
  rw [min_eq_left (ht.trans hH)]

/-- The stopped future law cancels the signed collision part, with a compact
survival gate and literal remaining time on every path. -/
theorem integral_compact_collision_alternating_eq_zero_of_cappedFuture
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hX : ∀ ω, Continuous (fun v => X v ω))
    (l u : ℝ) (V T H : ℝ≥0) (hTV : T < V) (hTH : T ≤ H)
    (μ : ℝ → Measure (ContinuousMap ℝ≥0 ℝ)) [∀ z, IsFiniteMeasure (μ z)]
    (K : Kernel (Fin n → ℝ) (Fin n → ContinuousMap ℝ≥0 ℝ)) [IsMarkovKernel K]
    (hK : ∀ z, K z = Measure.pi (fun i => μ (z i)))
    (hLaw : let r := cappedCollisionTime X T
      let hr := cappedCollisionTime_isStoppingTime ℱ X hXa hX T
      ∀ {D : Set Ω}, MeasurableSet[hr.measurableSpace] D →
        Measure.map (continuousCappedVectorFuture X hX r H) (P.restrict D) =
          (Measure.map (fun ω => X (r ω) ω) (P.restrict D)).bind K)
    (g : ℝ → ℝ) (hg : Measurable g)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ y, ‖f y‖ ≤ C) :
    (∫ ω in collisionEvent X T ∩ compactVectorSurvival X l u V (fun _ => T),
      chamberAlternatingExtension f (fun i => g (X T ω i)) ∂P) = 0 := by
  let r := cappedCollisionTime X T
  let hr := cappedCollisionTime_isStoppingTime ℱ X hXa hX T
  let S := compactVectorSurvival X l u V r
  let D := collisionEvent X T ∩ S
  let v := fun ω => T-r ω
  let y := fun ω => X (r ω) ω
  let W := continuousCappedVectorFuture X hX r H
  let F := chamberAlternatingExtension f
  let G := compactJointSurvivalTest l u V g F
  have hG : Measurable G :=
    measurable_compactJointSurvivalTest l u V g hg F (measurable_chamberAlternatingExtension hf)
  have hb : ∀ q, ‖G q‖ ≤ (n.factorial : ℝ)*C :=
    norm_compactJointSurvivalTest_le l u V g F (mul_nonneg (by positivity) hC)
      (norm_chamberAlternatingExtension_le f C hC hB)
  have hXm (t : ℝ≥0) : Measurable (X t) := ((hXa t).mono (ℱ.le t)).measurable
  have hrm : Measurable r := stopping_time_nnreal_measurable hr
  have hyn : Measurable[hr.measurableSpace] y := by
    convert measurable_stoppedValue (hXa.isStronglyProgressive_of_continuous hX) hr using 1
    funext ω
    simp only [y, r, stoppedValue, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hym : Measurable y := hyn.mono hr.measurableSpace_le le_rfl
  have hv : Measurable[hr.measurableSpace] v := by
    let : MeasurableSpace Ω := hr.measurableSpace
    have h : Measurable r := by
      simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using
        hr.measurable.untopA
    exact measurable_const.sub h
  have hW := measurable_continuousCappedVectorFuture X hX hXm r hrm H
  have hCeq : collisionEvent X T = {ω | collisionSensor (y ω) ≤ 0} := by
    ext ω
    rw [mem_ofPred_eq, collisionSensor_nonpos_iff]
    exact ⟨not_injective_at_cappedCollisionTime X T ω (hX ω),
      fun h => ⟨r ω, cappedCollisionTime_le X T ω, h⟩⟩
  have hD : MeasurableSet[hr.measurableSpace] D := by
    have hS := measurableSet_compactVectorSurvival_stopped X hXa hX l u V hr
    have hC : MeasurableSet[hr.measurableSpace] (collisionEvent X T) := by
      rw [hCeq]
      exact (continuous_collisionSensor.measurable.comp hyn) measurableSet_Iic
    exact hC.inter hS
  have hDm : MeasurableSet D := hr.measurableSpace_le _ hD
  have hvW : Measurable (fun ω => (v ω,W ω)) := (hv.mono hr.measurableSpace_le le_rfl).prodMk hW
  have heval := map_parameter_future_eq_bind hr.measurableSpace_le hv hym hW K hLaw hD
  have hNext : (∫ ω in D, G (v ω,W ω) ∂P) = 0 := by
    rw [← integral_map hvW.aemeasurable hG.aestronglyMeasurable, heval,
      integral_bind_elapsed_parameter _ K G hG _ hb]
    have hObsAE : ∀ᵐ a ∂Measure.map (fun ω => (v ω,y ω)) (P.restrict D),
        collisionSensor a.2 ≤ 0 := by
      apply (ae_map_iff ((hv.mono hr.measurableSpace_le le_rfl).prodMk hym).aemeasurable
        ((continuous_collisionSensor.measurable.comp measurable_snd) measurableSet_Iic)).mpr
      filter_upwards [ae_restrict_mem hDm] with ω hω
      change ω ∈ {ω | collisionSensor (y ω) ≤ 0}
      exact hCeq ▸ hω.1
    have hZero : (fun a : ℝ≥0 × (Fin n → ℝ) => ∫ w, G (a.1,w) ∂K a.2) =ᵐ[
        Measure.map (fun ω => (v ω,y ω)) (P.restrict D)] fun _ => 0 := by
      filter_upwards [hObsAE] with a ha
      rw [hK]
      exact integral_compactJointSurvival_alternating_eq_zero μ l u V g hg a.1 f hf a.2
        ((collisionSensor_nonpos_iff _).mp ha)
    rw [integral_congr_ae hZero, integral_zero]
  let U : Set Ω := (fun ω => (v ω,W ω)) ⁻¹' compactJointSurvival l u V
  have hU : MeasurableSet U := hvW (measurableSet_compactJointSurvival l u V)
  have hUD : U ∩ D = collisionEvent X T ∩ compactVectorSurvival X l u V (fun _ => T) := by
    ext ω
    have hsplit (i : Fin n) := compact_survival_split_at (fun t ω => X t ω i) l u
      (cappedCollisionTime_le X T ω) hTV ω ((continuous_apply i).comp (hX ω))
    change (_ ∧ (ω ∈ collisionEvent X T ∧ _)) ↔ (ω ∈ collisionEvent X T ∧ _)
    have hUω : ω ∈ U ↔ ∀ i, v ω <
        scalarInteriorExit (fun t ω' => X (r ω+t) ω' i) l u V ω := by
      change (∀ i, v ω < compactContinuousPathExit l u V (W ω i)) ↔ _
      exact forall_congr' fun i =>
        continuousCappedVectorFuture_survives_iff X hX r H l u V ω i
          (tsub_le_self.trans hTH) (tsub_le_self.trans_lt hTV)
    constructor
    · rintro ⟨hu,hc,hs⟩
      exact ⟨hc, fun i => (hsplit i).mpr ⟨hs i, (hUω.mp hu) i⟩⟩
    · rintro ⟨hc,hs⟩
      exact ⟨hUω.mpr (fun i => ((hsplit i).mp (hs i)).2), hc,
        fun i => ((hsplit i).mp (hs i)).1⟩
  have hGobs (ω : Ω) : G (v ω,W ω) = U.indicator (fun ω =>
      F (fun i => g (X T ω i))) ω := by
    have hT : r ω+v ω = T := add_tsub_cancel_of_le (cappedCollisionTime_le X T ω)
    by_cases hω : ω ∈ U
    · rw [Set.indicator_of_mem hω]
      unfold G compactJointSurvivalTest
      rw [Set.indicator_of_mem (show (v ω,W ω) ∈ compactJointSurvival l u V from hω)]
      have hvH : v ω ≤ H := tsub_le_self.trans hTH
      simp only [W, continuousCappedVectorFuture, ContinuousMap.coe_mk, min_eq_left hvH, hT]
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_of_notMem (show (v ω,W ω) ∉ compactJointSurvival l u V from hω) _
  simpa only [hGobs, integral_indicator hU, Measure.restrict_restrict hU, hUD] using hNext

/-- The actual ordered killed law is the alternating action of the
coordinatewise killed marginals. This is a signed equality for every
bounded measurable terminal test. -/
theorem integral_compactCollisionKilledLaw_eq_of_cappedFuture
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hX : ∀ ω, Continuous (fun v => X v ω)) (ξ : Fin n → ℝ) (hξ : StrictMono ξ)
    (h0 : ∀ ω, X 0 ω = ξ) (l u : ℝ) (V T H : ℝ≥0) (hTV : T < V) (hTH : T ≤ H)
    (μ : ℝ → Measure (ContinuousMap ℝ≥0 ℝ)) [∀ z, IsFiniteMeasure (μ z)]
    (K : Kernel (Fin n → ℝ) (Fin n → ContinuousMap ℝ≥0 ℝ)) [IsMarkovKernel K]
    (hK : ∀ z, K z = Measure.pi (fun i => μ (z i)))
    (hK0 : Measure.map (continuousCappedVectorFuture X hX (fun _ => 0) H) P = K ξ)
    (hLaw : let r := cappedCollisionTime X T
      let hr := cappedCollisionTime_isStoppingTime ℱ X hXa hX T
      ∀ {D : Set Ω}, MeasurableSet[hr.measurableSpace] D →
        Measure.map (continuousCappedVectorFuture X hX r H) (P.restrict D) =
          (Measure.map (fun ω => X (r ω) ω) (P.restrict D)).bind K)
    (g : ℝ → ℝ) (hg : Measurable g) (hgm : StrictMonoOn g (Ioo l u))
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ y, ‖f y‖ ≤ C) :
    (∫ y, f y ∂compactCollisionKilledLaw P X l u V T g) =
      ∫ y, chamberAlternatingExtension f y ∂Measure.pi
        (fun i => compactObservationLaw (μ (ξ i)) l u V g T) := by
  let S := compactVectorSurvival X l u V (fun _ => T)
  let D := collisionEvent X T
  let W := continuousCappedVectorFuture X hX (fun _ => 0) H
  let Y := fun ω i => g (X T ω i)
  let F := chamberAlternatingExtension f
  let G := compactJointSurvivalTest l u V g F
  have hXm (t : ℝ≥0) : Measurable (X t) := ((hXa t).mono (ℱ.le t)).measurable
  have hW := measurable_continuousCappedVectorFuture X hX hXm (fun _ => 0) measurable_const H
  have hY : Measurable Y := Measurable.of_eval (fun i => hg.comp ((measurable_pi_apply i).comp (hXm T)))
  have hF := measurable_chamberAlternatingExtension hf
  have hs : MeasurableSet S := by
    have hr : IsStoppingTime ℱ (fun _ : Ω => (T : WithTop ℝ≥0)) := isStoppingTime_const ℱ T
    exact hr.measurableSpace_le _ (measurableSet_compactVectorSurvival_stopped X hXa hX l u V hr)
  have hd : MeasurableSet D := ℱ.le T _ (measurableSet_collisionEvent ℱ X hXa hX T)
  have heq (ω : Ω) : G (T,W ω) = S.indicator (F ∘ Y) ω := by
    have he : (T,W ω) ∈ compactJointSurvival l u V ↔ ω ∈ S := by
      change (∀ i, T < compactContinuousPathExit l u V (W ω i)) ↔
        ∀ i, T < scalarInteriorExit (fun t ω => X t ω i) l u V ω
      exact forall_congr' fun i => by
        simpa only [zero_add] using
          continuousCappedVectorFuture_survives_iff X hX (fun _ => 0) H l u V ω i hTH hTV
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω]
      unfold G compactJointSurvivalTest
      rw [indicator_of_mem (he.mpr hω)]
      simp only [W, continuousCappedVectorFuture, ContinuousMap.coe_mk, zero_add, min_eq_left hTH, Function.comp_apply, Y]
    · rw [indicator_of_notMem hω]
      exact indicator_of_notMem (fun h => hω (he.mp h)) _
  have hAll : (∫ ω in S, F (Y ω) ∂P) =
      ∫ y, F y ∂Measure.pi (fun i => compactObservationLaw (μ (ξ i)) l u V g T) := by
    change (∫ ω in S, (F ∘ Y) ω ∂P) = _
    rw [← integral_indicator hs]
    simp_rw [← heq]
    have hGT : Measurable (fun w => G (T,w)) :=
      (measurable_compactJointSurvivalTest l u V g hg F hF).comp measurable_prodMk_left
    rw [← integral_map hW.aemeasurable hGT.aestronglyMeasurable, hK0, hK]
    exact integral_compactJointSurvivalTest_eq_pi _ l u V g hg T F hF
  have hZero : (∫ ω in D ∩ S, F (Y ω) ∂P) = 0 :=
    integral_compact_collision_alternating_eq_zero_of_cappedFuture X hXa hX l u V T H hTV hTH μ K hK hLaw
      g hg f hf C hC hB
  have hInt : Integrable (F ∘ Y) (P.restrict S) :=
    (integrable_const ((n.factorial : ℝ)*C)).mono' (hF.comp hY).aestronglyMeasurable
      (ae_of_all _ (fun ω => norm_chamberAlternatingExtension_le f C hC hB (Y ω)))
  have hSplit := integral_add_compl hd hInt
  rw [Measure.restrict_restrict hd, Measure.restrict_restrict hd.compl] at hSplit
  change (∫ ω in D ∩ S, F (Y ω) ∂P) +
    (∫ ω in Dᶜ ∩ S, F (Y ω) ∂P) = (∫ ω in S, F (Y ω) ∂P) at hSplit
  rw [hZero, zero_add] at hSplit
  change (∫ y, f y ∂Measure.map Y (P.restrict (Dᶜ ∩ S))) = _
  rw [integral_map hY.aemeasurable hf.aestronglyMeasurable, ← hAll, ← hSplit]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (hd.compl.inter hs)] with ω hω
  have hOrder : StrictMono (X T ω) :=
    strictMono_of_no_collision (fun t => X t ω) (hX ω) ((h0 ω).symm ▸ hξ) T
      (fun t ht => by by_contra hn; exact hω.1 ⟨t, ht, hn⟩)
  have hInside (i : Fin n) : X T ω i ∈ Ioo l u := by
    have hi := boundedClosedExitTime_before
      (scalarInteriorSensor (fun t ω => X t ω i) l u) V ω T (hω.2 i)
    change 0 < min (X T ω i-l) (u-X T ω i) at hi
    exact ⟨sub_pos.mp (lt_min_iff.mp hi).1, sub_pos.mp (lt_min_iff.mp hi).2⟩
  have hYmono : StrictMono (Y ω) := fun i j hij => hgm (hInside i) (hInside j) (hOrder hij)
  exact (chamberAlternatingExtension_eq f hYmono).symm

/-- An actual compact collision-killed law with L¹ scalar rows has the
Karlin–McGregor signed determinant density, which is nonnegative almost
everywhere on the strict terminal chamber. -/
theorem compactCollisionKilledLaw_eq_determinant_of_cappedFuture
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hX : ∀ ω, Continuous (fun v => X v ω)) (ξ : Fin n → ℝ) (hξ : StrictMono ξ)
    (h0 : ∀ ω, X 0 ω = ξ) (l u : ℝ) (V T H : ℝ≥0) (hTV : T < V) (hTH : T ≤ H)
    (μ : ℝ → Measure (ContinuousMap ℝ≥0 ℝ)) [∀ z, IsFiniteMeasure (μ z)]
    (K : Kernel (Fin n → ℝ) (Fin n → ContinuousMap ℝ≥0 ℝ)) [IsMarkovKernel K]
    (hK : ∀ z, K z = Measure.pi (fun i => μ (z i)))
    (hK0 : Measure.map (continuousCappedVectorFuture X hX (fun _ => 0) H) P = K ξ)
    (hLaw : let r := cappedCollisionTime X T
      let hr := cappedCollisionTime_isStoppingTime ℱ X hXa hX T
      ∀ {D : Set Ω}, MeasurableSet[hr.measurableSpace] D →
        Measure.map (continuousCappedVectorFuture X hX r H) (P.restrict D) =
          (Measure.map (fun ω => X (r ω) ω) (P.restrict D)).bind K)
    (g : ℝ → ℝ) (hg : Measurable g) (hgm : StrictMonoOn g (Ioo l u))
    (m : Measure ℝ) [SigmaFinite m] (p : ℝ → ℝ → ℝ)
    (hp : ∀ i, Measurable (p (g (ξ i)))) (hpos : ∀ i y, 0 ≤ p (g (ξ i)) y)
    (hpi : ∀ i, Integrable (p (g (ξ i))) m)
    (hd : ∀ i, compactObservationLaw (μ (ξ i)) l u V g T =
      m.withDensity (fun y => ENNReal.ofReal (p (g (ξ i)) y))) :
    (0 ≤ᵐ[(Measure.pi (fun _ : Fin n => m)).restrict (strictChamber n)]
      determinantKernel p (g ∘ ξ)) ∧
    compactCollisionKilledLaw P X l u V T g =
      ((Measure.pi (fun _ : Fin n => m)).restrict (strictChamber n)).withDensity
        (fun y => ENNReal.ofReal (determinantKernel p (g ∘ ξ) y)) := by
  let ν := compactCollisionKilledLaw P X l u V T g
  let M := (Measure.pi (fun _ : Fin n => m)).restrict (strictChamber n)
  let k := determinantKernel p (g ∘ ξ)
  have hk : Integrable k M := (integrable_determinantKernel_of_scalar m p (g ∘ ξ) hpi).integrableOn
  have hTest (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
      (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C) :
      (∫ y, f y ∂ν) = ∫ y, k y * f y ∂M := by
    obtain ⟨C,hC,hB⟩ := hb
    rw [integral_compactCollisionKilledLaw_eq_of_cappedFuture X hXa hX ξ hξ h0 l u V T H hTV hTH μ K hK hK0 hLaw
      g hg hgm f hf C hC hB]
    exact integral_alternating_of_killed_scalar_rows m p (g ∘ ξ) _ hp hpos hpi hd f hf C hC hB
  exact ⟨ae_nonneg_of_bounded_test_integrals ν M k hk hTest,
    measure_eq_withDensity_of_bounded_test_integrals ν M k hk hTest⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
