module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactCollisionWindow

/-! On earlier filtration events, the restarted fixed-wall paths have
the actual two-wall upper Karlin–McGregor killed transition. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (V : ∀ i, ScalarTwoRegularSiegmundFamily P (B i) (hB i) ℱ (hBa i) (hind i) E)

local notation "Pair" => (Fin (n+1) → ℝ)
local notation "Chart" => (Fin (n+1) → Icc l u)
local notation "Paths" => (Fin (n+1) → ContinuousMap ℝ≥0 ℝ)
local notation "Upper" => interiorStrictChamber (Icc l u) (n+1)

/-- On any strictly surviving prefix the actual independent upper paths
are continuous and remain in the strict chamber with both physical walls. -/
theorem ae_twoRegularUpperSurvival_continuous_strict (hlu : l < u) (x : Upper) (T : ℝ≥0) :
    let z (i : Fin (n+1)) : Icc l u := ⟨x.val i,x.property.2 i⟩
    let X := twoRegularUpperPath V z
    ∀ᵐ ω ∂P, ω ∉ collisionEvent X T →
      Continuous (fun s => X s ω) ∧ ∀ s ≤ T, X s ω ∈ Upper := by
  intro z X
  filter_upwards [ae_twoRegularUpperPath_continuous_mem V z hlu] with ω hω hLive
  have hStart : X 0 ω = x.val := twoRegularUpperPath_initial V z ω
  refine ⟨hω.1,?_⟩
  intro s hs
  exact ⟨strictMono_of_no_collision (fun r => X r ω) hω.1 (hStart.symm ▸ x.property.1) s
    (fun r hr => not_not.mp (fun hh => hLive ⟨r,hr.trans hs,hh⟩)),hω.2 s⟩

/-- The actual reflected vector restarts on all earlier events with a
Borel future collision readout, retaining the physical reflecting walls. -/
theorem exists_twoRegularUpperCollisionKernel
    (hlu : l < u) (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (s t : ℝ≥0) :
    let X := twoRegularUpperPath V
    let live (x : Chart) (r : ℝ≥0) := (collisionEvent (X x) r)ᶜ
    ∃ K : Kernel Chart Pair,
      (∀ y, K y = twoRegularUpperCollisionKilledLaw V y t) ∧
      ∀ (x : Chart) (A : Set Ω), MeasurableSet[ℱ s] A →
        Measure.map (X x (s+t)) (P.restrict (A ∩ live x (s+t))) =
          (Measure.map (fun ω i => projIcc l u hlu.le (X x s ω i))
            (P.restrict (A ∩ live x s))).bind K := by
  intro X live
  let σ (r : ℝ) := Real.sqrt (2*a r)
  obtain ⟨Ls,hs,hbc⟩ := ScalarTwoRegularSiegmundFamily.noise_and_drift_lipschitz hlu L hb E
  obtain ⟨Cs,hse,_,hsB⟩ := bounded_lipschitz_drift_extension_Icc σ l u hlu.le Ls hs
  obtain ⟨Cb,hbe,_,hbB⟩ := bounded_lipschitz_drift_extension_Icc b l u hlu.le L hbc
  let H := s+t+1
  let U := s+H
  have hH : s+t < H := lt_add_of_pos_right _ zero_lt_one
  have htH : t < H := (le_add_self : t ≤ s+t).trans_lt hH
  have hsH : s < H := (le_self_add : s ≤ s+t).trans_lt hH
  have hU : s+t ≤ U := add_le_add_right htH.le s
  choose Z hZ using fun i => (V i).exists_picardAgreement hlu hNull L Ls Cs Cb hse hbe hsB hbB H
  choose Z' hZ' using fun i => (V i).exists_picardAgreement hlu hNull L Ls Cs Cb hse hbe hsB hbB U
  let gl := l-1
  let gu := u+1
  have hGuard : Icc l u ⊆ Ioo gl gu :=
    fun y hy => ⟨by dsimp [gl]; linarith [hy.1],by dsimp [gu]; linarith [hy.2]⟩
  let Kpath : Kernel Chart Paths :=
    ⟨fun y => Measure.map (fixedWallJointContinuousCappedPath hse Z y) P,
      measurable_fixedWallJointContinuousCappedPath_law hse hbe hsB hlu Z⟩
  let K := compactCollisionReadoutKernel Kpath gl gu H t
  have hRead (y : Chart) : K y = twoRegularUpperCollisionKilledLaw V y t := by
    let Y (r : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (Z i (y i)).solution.path r ω
    have hYc (ω : Ω) : Continuous (fun r => Y r ω) :=
      continuous_pi fun i => (Z i (y i)).continuous_path ω
    let W := continuousCappedVectorFuture Y hYc (fun _ => 0) H
    have hW : Measurable W := measurable_continuousCappedVectorFuture Y hYc
      (fun r => Measurable.of_eval fun i => (((Z i (y i)).solution.adapted r).mono (ℱ.le r)).measurable)
      (fun _ => 0) measurable_const H
    have hWP : Kpath y = Measure.map W P := by
      change (Measure.map _ P) = Measure.map W P
      congr 1
      funext ω i
      ext r
      change Y (min r H) ω i = Y (0+min r H) ω i
      rw [zero_add]
    have hAll := compactVectorSurvival_eq_univ_of_forall_mem Y hYc htH
      (fun ω r _ i => hGuard ((Z i (y i)).path_mem ω r))
    have hEvt : W ⁻¹' compactCollisionPathSurvival gl gu H t = (collisionEvent Y t)ᶜ := by
      ext ω
      have he := compactCollisionPathSurvival_capped_zero Y hYc gl gu htH ω
      simpa only [W,mem_preimage,hAll,inter_univ] using he
    have hObs : (fun ω i => W ω i t) = Y t := by
      funext ω i
      change Y (0+min t H) ω i = _
      rw [min_eq_left htH.le,zero_add]
    have hCmp : ∀ᵐ ω ∂P, ∀ r ≤ t, Y r ω = X y r ω := by
      filter_upwards [ae_all_iff.mpr (fun i => hZ i (y i))] with ω hω r hr
      exact funext fun i => hω i r (hr.trans htH.le)
    rw [compactCollisionReadoutKernel_apply,hWP,
      Measure.restrict_map hW (measurableSet_compactCollisionPathSurvival gl gu H t),
      Measure.map_map (measurable_compactPath_evaluation t) hW,hEvt]
    change Measure.map (fun ω i => W ω i t) (P.restrict (collisionEvent Y t)ᶜ) = _
    rw [hObs]
    exact reflectedCollisionKilledLaw_congr_prefix P Y (X y) t hCmp
  refine ⟨K,hRead,?_⟩
  intro x A hA
  let Y (r : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (Z' i (x i)).solution.path r ω
  let liveY (r : ℝ≥0) := (collisionEvent Y r)ᶜ
  have hYc (ω : Ω) : Continuous (fun r => Y r ω) :=
    continuous_pi fun i => (Z' i (x i)).continuous_path ω
  have hYa : StronglyAdapted ℱ Y := by
    intro r
    let : MeasurableSpace Ω := ℱ r
    exact (Measurable.of_eval fun i => ((Z' i (x i)).solution.adapted r).measurable).stronglyMeasurable
  let W := continuousCappedVectorFuture Y hYc (fun _ => s) H
  let D := A ∩ liveY s
  have hτ := isStoppingTime_const ℱ s
  have hD : MeasurableSet[hτ.measurableSpace] D :=
    (IsStoppingTime.measurableSpace_const ℱ s).symm ▸
      hA.inter (measurableSet_collisionEvent ℱ Y hYa hYc s).compl
  have hW : Measurable W :=
    measurable_continuousCappedVectorFuture Y hYc
      (fun r => ((hYa r).mono (ℱ.le r)).measurable) (fun _ => s) measurable_const H
  have hLaw : Measure.map W (P.restrict D) =
      (Measure.map (fun ω i => projIcc l u hlu.le (Y s ω i)) (P.restrict D)).bind Kpath :=
    fixedWallJointContinuousCappedPath_stoppedFuture_law_eq_bind hse hbe hsB hbB hlu Z
      hNull hPaths hVector x (fun i => Z' i (x i)) hτ (ae_of_all _ fun _ => le_rfl) hD
  have hStep := map_compactCollision_readout_of_pathLaw Kpath gl gu H t W hW _ hLaw
  have hAll (r : ℝ≥0) (hr : r < H) :=
    compactVectorSurvival_eq_univ_of_forall_mem Y hYc hr
      (fun ω w _ i => hGuard ((Z' i (x i)).path_mem ω w))
  have hSplit : D ∩ W ⁻¹' compactCollisionPathSurvival gl gu H t = A ∩ liveY (s+t) := by
    ext ω
    have h := compactCollisionSurvival_split Y hYc gl gu H s t hH ω
    simp only [hAll s hsH,hAll (s+t) hH,inter_univ] at h
    change ((ω ∈ A ∧ ω ∈ liveY s) ∧ W ω ∈ compactCollisionPathSurvival gl gu H t) ↔
      (ω ∈ A ∧ ω ∈ liveY (s+t))
    exact and_assoc.trans (and_congr_right fun _ => h.symm)
  have hCmp : ∀ᵐ ω ∂P, ∀ r ≤ s+t, Y r ω = X x r ω := by
    filter_upwards [ae_all_iff.mpr (fun i => hZ' i (x i))] with ω hω r hr
    exact funext fun i => hω i r (hr.trans hU)
  have hSets (r : ℝ≥0) (hr : r ≤ s+t) : A ∩ liveY r =ᵐ[P] A ∩ live x r := by
    have he := ae_collisionEvent_congr_prefix P Y (X x) r
      (hCmp.mono fun _ h w hw => h w (hw.trans hr))
    exact he.mono fun _ h => propext (and_congr_right fun _ => not_congr (iff_of_eq h))
  have hEval : (fun ω i => W ω i t) =ᵐ[P.restrict (A ∩ live x (s+t))] X x (s+t) :=
    ae_restrict_of_ae (hCmp.mono fun ω hω => by
      change Y (s+min t H) ω = _
      rw [min_eq_left htH.le,hω (s+t) le_rfl])
  have hInit :
      (fun ω i => projIcc l u hlu.le (Y s ω i)) =ᵐ[P.restrict (A ∩ live x s)]
        (fun ω i => projIcc l u hlu.le (X x s ω i)) :=
    ae_restrict_of_ae (hCmp.mono fun _ hω =>
      congrArg (fun y i => projIcc l u hlu.le (y i)) (hω s le_self_add))
  rw [hSplit,Measure.restrict_congr_set (hSets (s+t) le_rfl),
    show D = A ∩ liveY s from rfl,Measure.restrict_congr_set (hSets s le_self_add),
    Measure.map_congr hEval,Measure.map_congr hInit] at hStep
  exact hStep

end InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} {mΞ : MeasurableSpace Ξ}
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {ℱ : Filtration ℝ≥0 mΩ} {𝒢 : Filtration ℝ≥0 mΞ}
  {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {A : ℝ≥0 → Ξ → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hA : IsBrownianReal A Q} {hAa : StronglyAdapted 𝒢 A}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {hindA : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A t ω-A s ω) inferInstance) (𝒢 s) Q}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily Q A hA 𝒢 hAa hindA E)
  (V : ∀ i, ScalarTwoRegularSiegmundFamily P (B i) (hB i) ℱ (hBa i) (hind i) E)
  (hlu : l < u) (hNullA : ∀ N : Set Ξ, Q N = 0 → MeasurableSet[𝒢 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "Pair" => (Fin (n+1) → ℝ)
local notation "Upper" => interiorStrictChamber (Icc l u) (n+1)
local notation "Kₐ" => F.actualTwoRegularUpperAmbientKernel (m := n+1) hlu hNullA L hb R

open Classical in
/-- The exact two-wall upper determinant is the conditional
collision-killed law on each earlier filtration event. -/
theorem twoRegularUpperCollisionKilledLaw_eq_bind
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (x : Upper) (s : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) (S : Set Ω) (hS : MeasurableSet[ℱ s] S) :
    let z (i : Fin (n+1)) : Icc l u := ⟨x.val i,x.property.2 i⟩
    let X := twoRegularUpperPath V z
    let live (r : ℝ≥0) := (collisionEvent X r)ᶜ
    Measure.map (X (s+t)) (P.restrict (S ∩ live (s+t))) =
      (Measure.map (X s) (P.restrict (S ∩ live s))).bind
        ((Upper).piecewise (Kₐ t) (fun _ => 0)) := by
  classical
  intro z X live
  obtain ⟨K,hK,hRestart⟩ := exists_twoRegularUpperCollisionKernel V hlu L hb hNull hPaths hVector s t
  let J (y : Pair) (i : Fin (n+1)) := projIcc l u hlu.le (y i)
  have hJ : Measurable J := Measurable.of_eval fun i =>
    continuous_projIcc.measurable.comp (measurable_pi_apply i)
  have hXm (r : ℝ≥0) : Measurable (X r) := Measurable.of_eval fun i =>
    ((((V i).reflected (z i)).path_adapted r).mono (ℱ.le r)).measurable
  let μ := Measure.map (X s) (P.restrict (S ∩ live s))
  have hStep : Measure.map (X (s+t)) (P.restrict (S ∩ live (s+t))) =
      (Measure.map (J ∘ X s) (P.restrict (S ∩ live s))).bind K :=
    hRestart z S hS
  rw [← Measure.map_map hJ (hXm s),Measure.bind_map hJ.aemeasurable K.measurable.aemeasurable]
    at hStep
  rw [hStep]
  have hUpper : MeasurableSet Upper := measurableSet_twoRegularUpperState
  have hMem : ∀ᵐ y ∂μ, y ∈ Upper := by
    apply (ae_map_iff (hXm s).aemeasurable hUpper).mpr
    apply (ae_restrict_iff ((hXm s) hUpper)).mpr
    filter_upwards [ae_twoRegularUpperSurvival_continuous_strict V hlu x s] with ω hω hLive
    exact (hω hLive.2).2 s le_rfl
  apply Measure.bind_congr_right
  filter_upwards [hMem] with y hy
  let y' : Upper := ⟨y,hy⟩
  have hProj : J y = fun i => ⟨y i,hy.2 i⟩ := funext fun i => projIcc_of_mem hlu.le (hy.2 i)
  rw [piecewise_eq_of_mem _ _ _ hy]
  change K (J y) = Kₐ t y
  rw [hProj,hK]
  exact ((F.map_actualTwoRegularUpperKernel_eq_ambient hlu hNullA L hb R ht y').symm.trans
    (F.map_actualTwoRegularUpperKernel_eq_collisionKilledLaw hlu hNullA L hb R
      hNull hPaths hVector V ht y')).symm

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
