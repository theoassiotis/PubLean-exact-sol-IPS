module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelScalarOneWallLifetimeKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeLimit

/-! The actual maximal one-wall source restarts through its original
lifetime under (R) and (BC+). -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

include R D hNull in
theorem oneWallLifetimeChart_randomInitial_restart_of_regular
    (C : OneWallLifetimeCharts a b E hB ℱ hBa hind) (n : ℕ)
    {ξ : Ω → ℝ} (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξ : ∀ ω, ξ ω ∈ Icc (E.lower n) (E.upper n))
    (S : CompactScalarOneWallSolution P B hB ℱ hBa hind
      (fun z => Real.sqrt (2*a z)) b isLower (E.lower n) (E.upper n) ξ)
    (s t : ℝ≥0) (hCap : s+t < scalarInteriorHorizon n)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    let X (r : ℝ≥0) (ω : Ω) := S.path ω r
    let κ := scalarOneWallClock E n X
    Measure.map (X (s+t)) (P.restrict (A ∩ {ω | s+t < κ ω})) =
      (Measure.map (X s) (P.restrict (A ∩ {ω | s < κ ω}))).bind
        (fun y => oneWallLifetimeChartLaw C n (y,t)) := by
  let l := E.lower n
  let u := E.upper n
  let X (r : ℝ≥0) (ω : Ω) := S.path ω r
  let H := scalarInteriorHorizon n
  let κ := compactScalarOneWallExit isLower l u X H
  let τ := compactScalarOneWallLifetime isLower l u X
  let hlu := E.lower_lt_upper n
  let d := A ∩ {ω | s < κ ω}
  let Cn := (E.exists_twoRegularExtension_of_bcPlus R D n).some
  have hProp := compactScalarOneWall_original_properties (hNull := hNull) Cn hlu (C n)
  have hLaw := hProp.2 hξa hξ S s t hA
  change Measure.map (X (s+t)) (P.restrict (A ∩ {ω | ((s+t : ℝ≥0) : WithTop ℝ≥0) < τ ω})) =
    (Measure.map (projIcc l u hlu.le ∘ X s)
      (P.restrict (A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}))).bind
      (fun y => compactScalarOneWallKernel (C n) y t) at hLaw
  have hSets (q : ℝ≥0) (hq : q ≤ s+t) :
      {ω | (q : WithTop ℝ≥0) < τ ω} = {ω | q < κ ω} :=
    Set.ext fun ω => (compactScalarOneWallExit_lt_iff_lifetime isLower l u X H q ω
      (hq.trans_lt hCap)).symm
  rw [hSets (s+t) le_rfl,hSets s le_self_add] at hLaw
  change Measure.map (X (s+t)) (P.restrict (A ∩ {ω | s+t < κ ω})) =
    (Measure.map (X s) (P.restrict d)).bind (fun y => oneWallLifetimeChartLaw C n (y,t))
  refine hLaw.trans ?_
  have hη : Measurable (X s) := ((S.adapted s).mono (ℱ.le s)).measurable
  have hK : Measurable (fun y => compactScalarOneWallKernel (C n) y t) :=
    hProp.1.comp (measurable_id.prodMk measurable_const)
  have hC : Measurable (fun y => oneWallLifetimeChartLaw C n (y,t)) :=
    (measurable_oneWallLifetimeChartLaw_of_regular R D hNull C n).comp
      (measurable_id.prodMk measurable_const)
  have hProj : Measurable (projIcc l u hlu.le) := continuous_projIcc.measurable
  rw [← Measure.map_map hProj hη,Measure.bind_map hProj.aemeasurable hK.aemeasurable]
  have hKp : Measurable (fun y => compactScalarOneWallKernel (C n) (projIcc l u hlu.le y) t) :=
    hK.comp hProj
  rw [Measure.bind_map hη.aemeasurable hKp.aemeasurable,
    Measure.bind_map hη.aemeasurable hC.aemeasurable]
  apply Measure.bind_congr_right
  have hκ : Measurable κ := stopping_time_nnreal_measurable
    (compactScalarOneWallExit_isStoppingTime S.adapted (fun ω => (S.path ω).continuous) isLower l u H)
  have hd : MeasurableSet d := (ℱ.le s _ hA).inter (measurableSet_lt measurable_const hκ)
  filter_upwards [ae_restrict_of_ae S.wall_bound,ae_restrict_mem hd] with ω hw hω
  have hmem : X s ω ∈ Icc l u := compactScalarOneWallExit_prefix_mem isLower l u
    (S.path ω).continuous (by rw [show X 0 ω = ξ ω from S.initial ω]; exact hξ ω) hw hω.2.le
  have ht : t < H := (le_add_self : t ≤ s+t).trans_lt hCap
  rw [oneWallLifetimeChartLaw_eq_of_mem C n (X s ω,t) hmem ht,
    projIcc_of_mem hlu.le hmem]

include R D hNull in
theorem oneWallLifetimeChart_restart_of_regular
    (C : OneWallLifetimeCharts a b E hB ℱ hBa hind)
    (n : ℕ) (x : ℝ) (s t : ℝ≥0) (hCap : s+t < scalarInteriorHorizon n)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    let X := oneWallLifetimeChartPath C n x
    let κ := oneWallLifetimeChartClock C n x
    Measure.map (X (s+t)) (P.restrict (A ∩ {ω | s+t < κ ω})) =
      (Measure.map (X s) (P.restrict (A ∩ {ω | s < κ ω}))).bind
        (fun y => oneWallLifetimeChartLaw C n (y,t)) := by
  dsimp only
  by_cases hx : x ∈ Icc (E.lower n) (E.upper n)
  · have hPath : oneWallLifetimeChartPath C n x = fun r ω => (C n ⟨x,hx⟩).path ω r := by
      funext r ω
      simp only [oneWallLifetimeChartPath,dite_eq_left hx]
    have hClock : oneWallLifetimeChartClock C n x = scalarOneWallClock E n
        (fun r ω => (C n ⟨x,hx⟩).path ω r) := by
      funext ω
      simp only [oneWallLifetimeChartClock,dite_eq_left hx]
    rw [hPath,hClock]
    exact oneWallLifetimeChart_randomInitial_restart_of_regular R D hNull C n
      stronglyMeasurable_const (fun _ => hx) (C n ⟨x,hx⟩) s t hCap hA
  · have he (q : ℝ≥0) : {ω | q < oneWallLifetimeChartClock C n x ω} = ∅ := by
      ext ω
      simp only [oneWallLifetimeChartClock,dite_eq_right hx,mem_ofPred_eq,not_lt_zero,mem_empty_iff_false]
    simp only [he,inter_empty,Measure.restrict_empty,Measure.map_zero,Measure.bind_zero_left]

namespace OneWallLifetimeKernelFamily

variable (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)

include R D hNull in
set_option maxHeartbeats 1300000 in
/-- Exact killed restart from the actual fixed-start maximal process on
each earlier event. -/
theorem restart_of_regular
    (x : ↑(insert wall I : Set ℝ)) (s t : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[ℱ s] A) :
    let X := F.actual x
    Measure.map (X.path (s+t)) (P.restrict (A ∩ {ω | ((s+t : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω})) =
      (Measure.map (X.path s) (P.restrict (A ∩ {ω | (s : WithTop ℝ≥0) < X.lifetime ω}))).bind
        (fun y => F.realStartKernel_of_regular R D hNull (y,t)) := by
  let X := F.actual x
  let κ (n : ℕ) := oneWallLifetimeChartClock F.charts n x.val
  let Z (n : ℕ) := oneWallLifetimeChartPath F.charts n x.val
  let V (q : ℝ≥0) (n : ℕ) := (A ∩ {ω : Ω | s+t < scalarInteriorHorizon n}) ∩ {ω | q < κ n ω}
  let W (q : ℝ≥0) := A ∩ {ω | (q : WithTop ℝ≥0) < X.lifetime ω}
  have hA' : MeasurableSet A := ℱ.le s _ hA
  have hClock (n : ℕ) : Measurable (κ n) := stopping_time_nnreal_measurable
    (oneWallLifetimeChartClock_isStoppingTime F.charts n x.val)
  have hVm (q : ℝ≥0) (n : ℕ) : MeasurableSet (V q n) :=
    (hA'.inter (by by_cases h : s+t < scalarInteriorHorizon n <;> simp [h])).inter
      (measurableSet_lt measurable_const (hClock n))
  have hWm (q : ℝ≥0) : MeasurableSet (W q) :=
    hA'.inter (measurableSet_lt measurable_const X.lifetime_isStoppingTime.measurable')
  have hRec := oneWallLifetimeChart_recovers_source_of_regular R D F.charts X
  have hCon : ∀ᵐ ω ∂P, ∀ n m : ℕ, n ≤ m → κ n ω ≤ κ m ω := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro m
    by_cases hnm : n ≤ m
    · exact (oneWallLifetimeChart_consistent_of_regular R D F.charts x.val hnm).mono
        fun _ h _ => h.1
    · exact Eventually.of_forall fun _ h => (hnm h).elim
  have hEvent (q : ℝ≥0) : ∀ᵐ ω ∂P,
      (ω ∈ W q ↔ ∃ n, ω ∈ V q n) ∧ Monotone (fun n => ω ∈ V q n) := by
    filter_upwards [hRec,hCon] with ω he hc
    simp only [W,V,mem_inter_iff,mem_ofPred_eq]
    have hAlive : (q : WithTop ℝ≥0) < X.lifetime ω ↔ ∃ n, q < κ n ω := by
      rw [← he.1,lt_iSup_iff]
      simp only [WithTop.coe_lt_coe]
      rfl
    constructor
    · constructor
      · rintro ⟨ha,hq⟩
        obtain ⟨n,hn⟩ := hAlive.mp hq
        obtain ⟨m,hm⟩ := scalarInteriorHorizon_covers (s+t)
        exact ⟨max n m,⟨ha,hm.trans_le (scalarInteriorHorizon_monotone (le_max_right n m))⟩,
          hn.trans_le (hc n (max n m) (le_max_left n m))⟩
      · rintro ⟨n,⟨ha,_⟩,hn⟩
        exact ⟨ha,hAlive.mpr ⟨n,hn⟩⟩
    · rintro n m hnm ⟨⟨ha,ht⟩,hn⟩
      exact ⟨⟨ha,ht.trans_le (scalarInteriorHorizon_monotone hnm)⟩,hn.trans_le (hc n m hnm)⟩
  have hObs (q : ℝ≥0) : Measurable (X.path q) := ((X.path_adapted q).mono (ℱ.le q)).measurable
  let Kc (n : ℕ) (y : ℝ) := oneWallLifetimeChartLaw F.charts n (y,t)
  let Kl (y : ℝ) := F.realStartKernel_of_regular R D hNull (y,t)
  have hKm (n : ℕ) : Measurable (Kc n) :=
    (measurable_oneWallLifetimeChartLaw_of_regular R D hNull F.charts n).comp
      (measurable_id.prodMk measurable_const)
  have hKlm : Measurable Kl := (F.realStartKernel_of_regular R D hNull).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hKCon : Monotone Kc := fun _ _ h y =>
    oneWallLifetimeChartLaw_monotone_of_regular R D F.charts h (y,t)
  have hKlim (y : ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
      Kl y S = ⨆ n, Kc n y S :=
    F.realStartKernel_of_regular_apply_eq_iSup_chart R D hNull (y,t) hS
  have hPiece (n : ℕ) :
      Measure.map (X.path (s+t)) (P.restrict (V (s+t) n)) =
        (Measure.map (X.path s) (P.restrict (V s n))).bind (Kc n) := by
    by_cases hCap : s+t < scalarInteriorHorizon n
    · have hStage := oneWallLifetimeChart_restart_of_regular R D hNull F.charts n x.val s t hCap hA
      change Measure.map (Z n (s+t)) (P.restrict (A ∩ {ω | s+t < κ n ω})) =
        (Measure.map (Z n s) (P.restrict (A ∩ {ω | s < κ n ω}))).bind (Kc n) at hStage
      have hSet (q : ℝ≥0) : V q n = A ∩ {ω | q < κ n ω} := by simp [V,hCap]
      have he (q : ℝ≥0) : Z n q =ᵐ[P.restrict (V q n)] X.path q :=
        (ae_restrict_iff' (hVm q n)).mpr (by
          filter_upwards [hRec] with ω h hω
          exact h.2 n q hω.2.le)
      rw [← hSet,← hSet] at hStage
      rw [Measure.map_congr (he (s+t)),Measure.map_congr (he s)] at hStage
      exact hStage
    · simp [V,hCap]
  exact map_restrict_eq_bind_of_killed_exhaustion P (X.path s) (X.path (s+t)) (hObs s) (hObs _)
    (V s) (V (s+t)) (W s) (W (s+t)) (hVm s) (hVm _) (hWm s) (hWm _)
    (hEvent s) (hEvent _) Kc Kl hKm hKlm hKCon hKlim hPiece

end OneWallLifetimeKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
