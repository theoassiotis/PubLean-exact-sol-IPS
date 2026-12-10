module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperCompactRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeLimit

/-! Eventwise conditional law of the actual one-wall upper vector,
with both collision and all genuine component lifetimes retained. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000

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
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall}
  (V : ∀ i, OneWallLifetimeKernelFamily a b W (hB i) ℱ (hBa i) (hind i))

local notation "Pair" => (Fin (n+1) → ℝ)
local notation "Upper" => interiorStrictChamber (insert wall I) (n+1)

private theorem oneWallChartCollisionKilledLaw_eq_zero_of_outside
    (y : Fin (n+1) → ↑(insert wall I : Set ℝ)) (j : ℕ) (T : ℝ≥0)
    (hOut : ¬∀ i, (y i).val ∈ Icc (W.lower j) (W.upper j)) :
    oneWallChartCollisionKilledLaw V y j T = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hOut
  have he : oneWallChartSurvival V y j T = ∅ := by
    ext ω
    refine iff_false_intro (fun h => ?_)
    have hn := h.2 i
    rw [oneWallLifetimeChartClock,dite_eq_right hi] at hn
    exact not_lt_zero hn
  simp [oneWallChartCollisionKilledLaw,he]

private theorem ae_oneWallChartVectorPath_mem_of_alive
    (x : Upper) (j : ℕ) (hx : ∀ i, x.val i ∈ Icc (W.lower j) (W.upper j))
    (s : ℝ≥0) :
    let z (i : Fin (n+1)) : ↑(insert wall I : Set ℝ) := ⟨x.val i,x.property.2 i⟩
    ∀ᵐ ω ∂P, ω ∈ oneWallChartSurvival V z j s → ∀ r ≤ s,
      oneWallChartVectorPath V z j r ω ∈ Upper ∧
        ∀ i, oneWallChartVectorPath V z j r ω i ∈ Icc (W.lower j) (W.upper j) := by
  intro z
  let y (i : Fin (n+1)) : Icc (W.lower j) (W.upper j) := ⟨x.val i,hx i⟩
  let X (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := ((V i).charts j (y i)).path ω t
  have hX : oneWallChartVectorPath V z j = X := oneWallChartVectorPath_eq_of_mem V z j hx
  have hGate := oneWallChartSurvival_eq_capped V z j hx s
  rw [hX,hGate]
  filter_upwards [ae_all_iff.mpr fun i => ((V i).charts j (y i)).wall_bound] with ω hb hAlive r hr
  have hIn (i : Fin (n+1)) : X r ω i ∈ Icc (W.lower j) (W.upper j) :=
    compactScalarOneWallExit_prefix_mem isLower (W.lower j) (W.upper j)
      (((V i).charts j (y i)).path ω).continuous
      (by
        change ((V i).charts j (y i)).path ω 0 ∈ Icc (W.lower j) (W.upper j)
        rw [((V i).charts j (y i)).initial]
        exact hx i)
      (hb i) (hr.trans (hAlive.2 i).le)
  have hAt0 : X 0 ω = x.val := funext fun i => ((V i).charts j (y i)).initial ω
  have hStrict := strictMono_of_no_collision (fun r => X r ω)
    (continuous_pi fun i => (((V i).charts j (y i)).path ω).continuous)
    (hAt0.symm ▸ x.property.1) r
    (fun v hv => by
      by_contra h
      exact hAlive.1 ⟨v,hv.trans hr,h⟩)
  exact ⟨⟨hStrict,fun i => W.chart_subset_state j (hIn i)⟩,hIn⟩

variable (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I)
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

include R D hb hρ hNoise in
/-- Actual upper surviving horizons are continuous and strictly ordered
at every time, in the half-closed state including its reflecting wall. -/
theorem ae_oneWallUpperSurvival_continuous_strict (x : Upper) (T : ℝ≥0) :
    let z (i : Fin (n+1)) : ↑(insert wall I : Set ℝ) := ⟨x.val i,x.property.2 i⟩
    let X := oneWallUpperVectorPath V z
    ∀ᵐ ω ∂P, ω ∈ oneWallUpperSurvival V z T →
      Continuous (fun t => X (min t T) ω) ∧ ∀ s ≤ T, X s ω ∈ Upper := by
  intro z X
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_mem_oneWallCharts z R D T)
  have hRec := ae_oneWallUpperSurvival_eq_iUnion_chart V z R D L hb hρ hNoise N T
  have hCharts := ae_all_iff.mpr fun j =>
    ae_oneWallChartVectorPath_mem_of_alive V x (N+j) (hN _ (Nat.le_add_right N j)).1 T
  filter_upwards [hRec,hCharts] with ω h hc hl
  obtain ⟨j,hj⟩ := h.1.mp hl
  have hPath (s : ℝ≥0) (hs : s ≤ T) :
      oneWallChartVectorPath V z (N+j) s ω = X s ω := h.2.2 j s hs hj
  have hEq : (fun t => X (min t T) ω) =
      fun t => oneWallChartVectorPath V z (N+j) (min t T) ω :=
    funext fun t => (hPath _ (min_le_right _ _)).symm
  refine ⟨?_,fun s hs => hPath s hs ▸ (hc j hj s hs).1⟩
  rw [hEq]
  exact (continuous_pi fun i =>
    oneWallLifetimeChartPath_continuous (V i).charts (N+j) (z i).val ω).comp
      (continuous_id.min continuous_const)

include V R D hb hρ hNoise in
private theorem exists_oneWallChartUpperRestart (j : ℕ)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (s t : ℝ≥0) (hCap : s+t < scalarInteriorHorizon j) :
    ∃ K : Pair → Measure Pair, Measurable K ∧ (∀ y ∉ Upper, K y = 0) ∧
      (∀ y : Upper, K y.val =
        oneWallChartCollisionKilledLaw V (fun i => ⟨y.val i,y.property.2 i⟩) j t) ∧
      ∀ (x : Upper) (hx : ∀ i, x.val i ∈ Icc (W.lower j) (W.upper j))
        (A : Set Ω), MeasurableSet[ℱ s] A →
        let z (i : Fin (n+1)) : ↑(insert wall I : Set ℝ) := ⟨x.val i,x.property.2 i⟩
        Measure.map (oneWallChartVectorPath V z j (s+t))
          (P.restrict (A ∩ oneWallChartSurvival V z j (s+t))) =
          (Measure.map (oneWallChartVectorPath V z j s)
            (P.restrict (A ∩ oneWallChartSurvival V z j s))).bind K := by
  classical
  let l := W.lower j
  let u := W.upper j
  let H := scalarInteriorHorizon j
  have hlu : l < u := W.lower_lt_upper j
  have hWall : (if isLower then l else u) = wall := W.physical_wall j
  have D' : ScalarRegularEndpointLimits a b I (if isLower then l else u) := hWall.symm ▸ D
  have hDom : Icc l u \ {if isLower then l else u} ⊆ I := hWall.symm ▸ W.chart_subset j
  obtain ⟨Ls,hσ⟩ := D'.exists_lipschitzOn_sqrt_two_compact R isLower hlu hDom
  have hb' := (D'.compact_coefficients R isLower hlu hDom L hb hρ hNoise).1
  obtain ⟨K,hRows,hRestart⟩ := exists_oneWallCappedCollisionKernel hNull hPaths hVector hlu Ls L hσ hb'
    (fun i => (V i).charts j) H s t hCap
  let J (y : Pair) (i : Fin (n+1)) := projIcc l u hlu.le (y i)
  have hJ : Measurable J :=
    Measurable.of_eval fun i => continuous_projIcc.measurable.comp (measurable_pi_apply i)
  let S := Upper ∩ {y : Pair | ∀ i, y i ∈ Icc l u}
  have hS : MeasurableSet S :=
    (OneWallLifetimeKernelFamily.measurableSet_oneWallUpperState R.isOpen.measurableSet).inter
      (measurableSet_scalarInteriorProduct measurableSet_Icc (n+1))
  let κ : Pair → Measure Pair := S.piecewise (K ∘ J) (fun _ => 0)
  have hκ : Measurable κ := (K.measurable.comp hJ).piecewise hS measurable_const
  refine ⟨κ,hκ,?_,?_,?_⟩
  · intro y hy
    exact piecewise_eq_of_notMem _ _ _ (fun hh => hy hh.1)
  · intro y
    let x (i : Fin (n+1)) : ↑(insert wall I : Set ℝ) := ⟨y.val i,y.property.2 i⟩
    by_cases hy : ∀ i, y.val i ∈ Icc l u
    · have hJy : J y.val = fun i => ⟨y.val i,hy i⟩ :=
        funext fun i => projIcc_of_mem hlu.le (hy i)
      change S.piecewise _ _ y.val = _
      rw [piecewise_eq_of_mem _ _ _ (show y.val ∈ S from ⟨y.property,hy⟩)]
      change K (J y.val) = _
      rw [hJy,hRows,oneWallChartCollisionKilledLaw_eq_capped V x j hy t]
    · change S.piecewise _ _ y.val = _
      rw [piecewise_eq_of_notMem _ _ _ (show y.val ∉ S from fun h => hy h.2),
        oneWallChartCollisionKilledLaw_eq_zero_of_outside V x j t hy]
  · intro x hx A hA z
    let Y := oneWallChartVectorPath V z j
    let E := A ∩ oneWallChartSurvival V z j s
    have hStep :
        Measure.map (Y (s+t)) (P.restrict (A ∩ oneWallChartSurvival V z j (s+t))) =
          (Measure.map (J ∘ Y s) (P.restrict E)).bind K := by
      dsimp only [Y,E,J,Function.comp_apply]
      rw [oneWallChartSurvival_eq_capped V z j hx (s+t),
        oneWallChartSurvival_eq_capped V z j hx s,oneWallChartVectorPath_eq_of_mem V z j hx]
      exact hRestart (fun i => ⟨x.val i,hx i⟩) A hA
    have hYm : Measurable (Y s) := Measurable.of_eval fun i =>
      (((oneWallLifetimeChartPath_adapted (V i).charts j (x.val i)) s).mono (ℱ.le s)).measurable
    change Measure.map (Y (s+t)) (P.restrict (A ∩ oneWallChartSurvival V z j (s+t))) =
      (Measure.map (Y s) (P.restrict E)).bind κ
    rw [← Measure.map_map hJ hYm,Measure.bind_map hJ.aemeasurable K.measurable.aemeasurable] at hStep
    rw [hStep]
    apply Measure.bind_congr_right
    have hE : MeasurableSet E :=
      (ℱ.le s _ hA).inter (measurableSet_oneWallChartSurvival V z j s)
    have hMem : ∀ᵐ y ∂Measure.map (Y s) (P.restrict E), y ∈ S := by
      apply (ae_map_iff hYm.aemeasurable hS).mpr
      apply (ae_restrict_iff' hE).mpr
      filter_upwards [ae_oneWallChartVectorPath_mem_of_alive V x j hx s] with ω h hω
      exact h hω.2 s le_rfl
    filter_upwards [hMem] with y hy
    change (K ∘ J) y = S.piecewise (K ∘ J) (fun _ => 0) y
    rw [piecewise_eq_of_mem _ _ _ hy]

include R D hb hρ hNoise in
/-- Restart with any measurable representative of the actual killed rows.
The compact-stage exhaustion keeps both coordinate lifetimes and collision. -/
theorem oneWallUpperCollisionKilledLaw_eq_bind_of_rows
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (x : Upper) (s t : ℝ≥0) (S : Set Ω) (hS : MeasurableSet[ℱ s] S)
    (Kl : Pair → Measure Pair) (hKl : Measurable Kl) (hKlZero : ∀ y ∉ Upper, Kl y = 0)
    (hKlRow : ∀ y : Upper,
      Kl y.val = oneWallUpperCollisionKilledLaw V (fun i => ⟨y.val i,y.property.2 i⟩) t) :
    let z (i : Fin (n+1)) : ↑(insert wall I : Set ℝ) := ⟨x.val i,x.property.2 i⟩
    let X := oneWallUpperVectorPath V z
    let live := oneWallUpperSurvival V z
    Measure.map (X (s+t)) (P.restrict (S ∩ live (s+t))) =
      (Measure.map (X s) (P.restrict (S ∩ live s))).bind Kl := by
  classical
  intro z X live
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_mem_oneWallCharts z R D (s+t))
  have hChart (j : ℕ) := hN (N+j) (Nat.le_add_right N j)
  have hSteps (j : ℕ) := exists_oneWallChartUpperRestart V R D L hb hρ hNoise (N+j)
    hNull hPaths hVector s t (hChart j).2
  choose Kc hKcm hKc0 hKc hBind using hSteps
  have hMono : Monotone Kc := by
    intro i j hij y
    by_cases hy : y ∈ Upper
    · let y' : Upper := ⟨y,hy⟩
      have hM := (oneWallUpperCollisionKilledLaw_eq_iSup_chart V (fun i => ⟨y i,hy.2 i⟩)
        R D L hb hρ hNoise N t).1
      rw [show Kc i y = _ from hKc i y',show Kc j y = _ from hKc j y']
      exact hM hij
    · rw [hKc0 i y hy,hKc0 j y hy]
  have hLim (y : Pair) (U : Set Pair) (hU : MeasurableSet U) : Kl y U = ⨆ j, Kc j y U := by
    by_cases hy : y ∈ Upper
    · let y' : Upper := ⟨y,hy⟩
      rw [show Kl y = _ from hKlRow y',
        (oneWallUpperCollisionKilledLaw_eq_iSup_chart V (fun i => ⟨y i,hy.2 i⟩)
          R D L hb hρ hNoise N t).2 U hU]
      exact iSup_congr (fun j => congrArg (fun m : Measure Pair => m U) (hKc j y').symm)
    · simp [hKlZero y hy,hKc0 _ y hy]

  let events (r : ℝ≥0) (j : ℕ) := S ∩ oneWallChartSurvival V z (N+j) r
  let lim (r : ℝ≥0) := ⋃ j, events r j
  have hEvents (r : ℝ≥0) (j : ℕ) : MeasurableSet (events r j) :=
    (ℱ.le s _ hS).inter (measurableSet_oneWallChartSurvival V z (N+j) r)
  have hLimMeas (r : ℝ≥0) : MeasurableSet (lim r) := MeasurableSet.iUnion (hEvents r)
  have hRec (r : ℝ≥0) := ae_oneWallUpperSurvival_eq_iUnion_chart V z R D L hb hρ hNoise N r
  have hCovered (r : ℝ≥0) : S ∩ live r =ᵐ[P] lim r := by
    filter_upwards [hRec r] with ω h
    apply propext
    change (ω ∈ S ∧ ω ∈ oneWallUpperSurvival V z r) ↔ ω ∈ lim r
    simp only [lim,events,mem_inter_iff,mem_iUnion,h.1]
    exact exists_and_left.symm
  have hExh (r : ℝ≥0) : ∀ᵐ ω ∂P,
      (ω ∈ lim r ↔ ∃ j, ω ∈ events r j) ∧ Monotone (fun j => ω ∈ events r j) := by
    filter_upwards [hRec r] with ω h
    exact ⟨mem_iUnion,fun _ _ hj hω => ⟨hω.1,h.2.1 hj hω.2⟩⟩
  have hXm (r : ℝ≥0) : Measurable (X r) := Measurable.of_eval fun i =>
    ((((V i).actual (z i)).path_adapted r).mono (ℱ.le r)).measurable
  have hMaps (r : ℝ≥0) (j : ℕ) :
      Measure.map (oneWallChartVectorPath V z (N+j) r) (P.restrict (events r j)) =
        Measure.map (X r) (P.restrict (events r j)) :=
    Measure.map_congr ((ae_restrict_iff' (hEvents r j)).mpr
      ((hRec r).mono fun _ h hmem => h.2.2 j r le_rfl hmem.2))
  have hStep (j : ℕ) : Measure.map (X (s+t)) (P.restrict (events (s+t) j)) =
      (Measure.map (X s) (P.restrict (events s j))).bind (Kc j) := by
    have hb' := hBind j x (hChart j).1 S hS
    change Measure.map (oneWallChartVectorPath V z (N+j) (s+t)) (P.restrict (events (s+t) j)) =
      (Measure.map (oneWallChartVectorPath V z (N+j) s) (P.restrict (events s j))).bind (Kc j) at hb'
    rw [hMaps (s+t) j,hMaps s j] at hb'
    exact hb'
  rw [Measure.restrict_congr_set (hCovered (s+t)),Measure.restrict_congr_set (hCovered s)]
  exact map_restrict_eq_bind_of_killed_exhaustion P (X s) (X (s+t)) (hXm s) (hXm (s+t))
    (events s) (events (s+t)) (lim s) (lim (s+t)) (hEvents s) (hEvents (s+t))
    (hLimMeas s) (hLimMeas (s+t)) (hExh s) (hExh (s+t)) Kc Kl hKcm hKl hMono hLim hStep

namespace OneWallLifetimeKernelFamily

variable {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {A : ℝ≥0 → Ξ → ℝ} {hA : IsBrownianReal A Q} {𝒢 : Filtration ℝ≥0 mΞ}
  {hAa : StronglyAdapted 𝒢 A}
  {hindA : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A t ω-A s ω) inferInstance) (𝒢 s) Q}
  {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b W hA 𝒢 hAa hindA)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hA 𝒢 hAa hindA)
  (hNull₀ : ∀ N : Set Ξ, Q N = 0 → MeasurableSet[𝒢 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤))

local notation "K" => F.actualOneWallUpperKernel (m := n+1) G R D hNull₀ hc hk L hb hρ hNoise u v
local notation "Kₐ" => F.actualOneWallUpperAmbientKernel (m := n+1) G R D hNull₀ hc hk L hb hρ hNoise u v

include q₀ huv hEnd in
open Classical in
/-- On each earlier filtration event, the genuine once-reflected
upper coordinate paths have the killed conditional determinant law. -/
theorem oneWallUpperCollisionKilledLaw_eq_bind
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (x : Upper) (s : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) (S : Set Ω) (hS : MeasurableSet[ℱ s] S) :
    let z (i : Fin (n+1)) : ↑(insert wall I : Set ℝ) := ⟨x.val i,x.property.2 i⟩
    let X := oneWallUpperVectorPath V z
    let live := oneWallUpperSurvival V z
    Measure.map (X (s+t)) (P.restrict (S ∩ live (s+t))) =
      (Measure.map (X s) (P.restrict (S ∩ live s))).bind
        ((Upper).piecewise (Kₐ t) (fun _ => 0)) := by

  let Kl := (Upper).piecewise (Kₐ t) (fun _ => 0)
  have hKl : Measurable Kl :=
    (Kₐ t).measurable.piecewise (measurableSet_oneWallUpperState R.isOpen.measurableSet) measurable_const
  have hKlRow (y : Upper) :
      Kl y.val = oneWallUpperCollisionKilledLaw V (fun i => ⟨y.val i,y.property.2 i⟩) t := by
    change (Upper).piecewise _ _ y.val = _
    rw [piecewise_eq_of_mem _ _ _ y.property,
      ← F.map_actualOneWallUpperKernel_eq_ambient G R D hNull₀ hc hk L hb hρ hNoise
        u v q₀ huv hEnd ht y]
    exact F.map_actualOneWallUpperKernel_eq_collisionKilledLaw G R D hNull₀ hc hk L hb hρ hNoise
      u v q₀ huv hEnd hNull hPaths hVector V ht y
  exact oneWallUpperCollisionKilledLaw_eq_bind_of_rows V R D L hb hρ hNoise hNull hPaths hVector
    x s t S hS Kl hKl (fun _ => piecewise_eq_of_notMem _ _ _) hKlRow

end OneWallLifetimeKernelFamily

end InterlacingDiffusions.Stochastic.ScalarStartLaw
