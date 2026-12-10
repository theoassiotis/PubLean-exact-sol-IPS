module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelScalarOneWallCompactKernel
public import InterlacingDiffusions.Stochastic.OneWallRegularChartConsistency

/-! The killed compact one-wall equation restarts from the actual
random position on each earlier event, with the original physical law. -/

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
  {a b : ℝ → ℝ} {A l u C c : ℝ}
  (R : ScalarDiffusionRegularOn a b univ)
  (M : ScalarWeakLaw.RegularScaleModel a b univ A C c)
  (hAl : A < l) (hlu : l < u) (huC : u < C)
  {isLower : Bool}
  (F : ∀ x : Icc l u, CompactScalarOneWallSolution P B hB ℱ hBa hind
    (fun r => Real.sqrt (2*a r)) b isLower l u (fun _ => x.val))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

local notation "p" => scalarScalePrimitive a b c 1

include R M hAl hlu huC hNull in
set_option maxHeartbeats 1300000 in
theorem compactScalarOneWall_randomInitial_restart_of_regular_chart
    {ξ : Ω → ℝ} (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ : ∀ ω, ξ ω ∈ Icc l u)
    (X : CompactScalarOneWallSolution P B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b isLower l u ξ)
    (s t : ℝ≥0) {D : Set Ω} (hD : MeasurableSet[ℱ s] D) :
    let Y (r : ℝ≥0) (ω : Ω) := X.path ω r
    let τ := compactScalarOneWallLifetime isLower l u Y
    Measure.map (Y (s+t)) (P.restrict (D ∩ {ω | ((s+t : ℝ≥0) : WithTop ℝ≥0) < τ ω})) =
      (Measure.map (projIcc l u hlu.le ∘ Y s) (P.restrict (D ∩ {ω | (s : WithTop ℝ≥0) < τ ω}))).bind
        (fun y => compactScalarOneWallKernel F y t) := by
  let e := scalarCompactScaleEquiv R M hAl hlu huC
  obtain ⟨hp,hMono,_,_,_⟩ := fixedCompact_scaleCoefficients R M hAl huC
  obtain ⟨U,hU,hUτ⟩ := exists_compactScalarOneWallScaleFamily R M hAl hlu huC F
  obtain ⟨V,hV,hVτ⟩ := exists_compactScalarOneWallScale R M hAl hlu huC hξ X
  let Y (r : ℝ≥0) (ω : Ω) := X.path ω r
  let Z (r : ℝ≥0) (ω : Ω) := V.path ω r
  let τ := compactScalarOneWallLifetime isLower l u Y
  let G (r : ℝ≥0) := D ∩ {ω | (r : WithTop ℝ≥0) < τ ω}
  let K (z : Icc (p l) (p u)) := compactScalarOneWallKernel U z t
  have hK : Measurable K := measurable_compactScalarOneWallKernel_at_time hNull (hMono hlu)
    M.L 0 M.lip.lipschitzOnWith (LipschitzWith.const (0 : ℝ)).lipschitzOnWith U t
  have hPos : p l < p u := hMono hlu
  let r : Ω → ℝ≥0 := fun _ => s
  have hr := isStoppingTime_const ℱ s
  have hDr : MeasurableSet[hr.measurableSpace] D := (IsStoppingTime.measurableSpace_const ℱ s).symm ▸ hD
  have hξ' : ∀ ω, (p ∘ ξ) ω ∈ Icc (p l) (p u) := fun ω =>
    ⟨hMono.monotone (hξ ω).1,hMono.monotone (hξ ω).2⟩
  have hRest := compactScalarOneWall_randomInitial_stoppedFuture_eq_bind_of_le hNull hPos M.L 0
    M.lip.lipschitzOnWith (LipschitzWith.const (0 : ℝ)).lipschitzOnWith U V
    (hp.continuous.comp_stronglyMeasurable hξa) hξ' (r := r) hr s
    (Eventually.of_forall fun _ => le_rfl) t hDr
  rw [hVτ] at hRest
  change Measure.map (Z (s+t)) (P.restrict (G (s+t))) =
    (Measure.map (projIcc (p l) (p u) hPos.le ∘ Z s) (P.restrict (G s))).bind K at hRest
  have hMap := congrArg (Measure.map M.inverse) hRest
  have hMz : Measurable (Z (s+t)) := ((V.adapted _).mono (ℱ.le _)).measurable
  rw [Measure.map_map M.smooth.continuous.measurable hMz,
    Measure.map_bind hK.aemeasurable M.smooth.continuous.measurable.aemeasurable] at hMap
  have hτ := compactScalarOneWallLifetime_isStoppingTime X.adapted
    (fun ω => (X.path ω).continuous) isLower l u
  have hG (q : ℝ≥0) : MeasurableSet (G q) :=
    (ℱ.le s _ hD).inter (measurableSet_lt measurable_const hτ.measurable')
  have hMem (q : ℝ≥0) : ∀ᵐ ω ∂P.restrict (G q), Y q ω ∈ Icc l u := by
    filter_upwards [ae_restrict_mem (hG q),ae_restrict_of_ae X.wall_bound] with ω he hw
    have hCap : q < q+1 := lt_add_of_pos_right _ zero_lt_one
    have hInit : Y 0 ω ∈ Icc l u := by simpa only [Y,X.initial] using hξ ω
    exact compactScalarOneWallExit_prefix_mem isLower l u (X.path ω).continuous hInit hw
      ((compactScalarOneWallExit_lt_iff_lifetime isLower l u Y (q+1) q ω hCap).mpr he.2).le
  have hFinish : M.inverse ∘ Z (s+t) =ᵐ[P.restrict (G (s+t))] Y (s+t) := by
    filter_upwards [hMem (s+t)] with ω hm
    change M.inverse (Z (s+t) ω) = Y (s+t) ω
    rw [show Z (s+t) ω = p (Y (s+t) ω) from hV ω (s+t)]
    exact M.inverse_scale_on_compact R (mem_univ _) (subset_univ _)
      ⟨hAl.le.trans hm.1,hm.2.trans huC.le⟩
  have hStart : projIcc (p l) (p u) hPos.le ∘ Z s =ᵐ[P.restrict (G s)]
      e ∘ (projIcc l u hlu.le ∘ Y s) := by
    filter_upwards [hMem s] with ω hm
    change projIcc (p l) (p u) hPos.le (Z s ω) = e (projIcc l u hlu.le (Y s ω))
    rw [show Z s ω = p (Y s ω) from hV ω s,projIcc_of_mem hlu.le hm]
    have hE : (e ⟨Y s ω,hm⟩).val = p (Y s ω) := rfl
    rw [← hE,projIcc_of_mem hPos.le (e ⟨_,hm⟩).property]
  have hY : Measurable (projIcc l u hlu.le ∘ Y s) :=
    continuous_projIcc.measurable.comp ((X.adapted s).mono (ℱ.le s)).measurable
  have hMapK : Measurable (fun z => (K z).map M.inverse) :=
    (Measure.measurable_map _ M.smooth.continuous.measurable).comp hK
  rw [Measure.map_congr hFinish,Measure.map_congr hStart,← Measure.map_map e.measurable hY,
    Measure.bind_map e.measurable.aemeasurable hMapK.aemeasurable] at hMap
  exact hMap.trans (congrArg (Measure.bind (Measure.map (projIcc l u hlu.le ∘ Y s)
    (P.restrict (G s)))) (funext fun y =>
      (compactScalarOneWallKernel_pushforward_scale R M hAl hlu huC F U hU hUτ y t).symm))

section PhysicalChart

variable {a b : ℝ → ℝ} {l u : ℝ} {isLower : Bool}
  (E : ScalarTwoRegularExtension a b l u) (hlu : l < u)
  (F : ∀ x : Icc l u, CompactScalarOneWallSolution P B hB ℱ hBa hind
    (fun r => Real.sqrt (2*a r)) b isLower l u (fun _ => x.val))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

include E hNull in
set_option maxHeartbeats 850000 in
/-- Apply the chart construction to the literal original coefficients.
The extension is only used on the closed chart before its artificial cutoff. -/
theorem compactScalarOneWall_original_properties :
    Measurable (fun q : Icc l u × ℝ≥0 => compactScalarOneWallKernel F q.1 q.2) ∧
      ∀ {ξ : Ω → ℝ} (_ : StronglyMeasurable[ℱ 0] ξ) (_ : ∀ ω, ξ ω ∈ Icc l u)
        (X : CompactScalarOneWallSolution P B hB ℱ hBa hind
          (fun r => Real.sqrt (2*a r)) b isLower l u ξ)
        (s t : ℝ≥0) {D : Set Ω}, MeasurableSet[ℱ s] D →
        let Y (r : ℝ≥0) (ω : Ω) := X.path ω r
        let τ := compactScalarOneWallLifetime isLower l u Y
        Measure.map (Y (s+t)) (P.restrict (D ∩ {ω | ((s+t : ℝ≥0) : WithTop ℝ≥0) < τ ω})) =
          (Measure.map (projIcc l u hlu.le ∘ Y s) (P.restrict (D ∩ {ω | (s : WithTop ℝ≥0) < τ ω}))).bind
            (fun y => compactScalarOneWallKernel F y t) := by
  let c := (l+u)/2
  have hAl : l-1 < l := by linarith
  have huC : u < u+1 := by linarith
  obtain ⟨M⟩ := ScalarWeakLaw.exists_regular_scale_model E.regular (l-1) (u+1) c
    (hAl.trans (hlu.trans huC)) (subset_univ _) (mem_univ _)
  let σ := fun r => Real.sqrt (2*E.diffusion r)
  have hσ : EqOn (fun r => Real.sqrt (2*a r)) σ (Icc l u) := by
    intro r hr
    change Real.sqrt (2*a r) = Real.sqrt (2*E.diffusion r)
    rw [E.diffusion_eq hr]
  let F' (x : Icc l u) := (F x).congrCoefficients (fun _ => x.property) σ E.drift hσ E.drift_eq.symm
  refine ⟨measurable_compactScalarOneWallKernel_of_regular_chart E.regular M hAl hlu huC F' hNull,?_⟩
  intro ξ hξa hξ X s t D hD
  let X' := X.congrCoefficients hξ σ E.drift hσ E.drift_eq.symm
  exact compactScalarOneWall_randomInitial_restart_of_regular_chart E.regular M hAl hlu huC F' hNull
    hξa hξ X' s t hD

end PhysicalChart

end InterlacingDiffusions.Stochastic.ScalarStartLaw
