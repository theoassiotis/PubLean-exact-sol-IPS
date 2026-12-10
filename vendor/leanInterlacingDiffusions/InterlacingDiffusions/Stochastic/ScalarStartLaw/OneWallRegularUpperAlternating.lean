module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperExhaustion
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PhysicalWallGeometry
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.KMExhaustionDensity

/-! Passage of the signed compact identity through the actual
one-wall lifetimes, before introducing any density. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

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
  (F : ∀ i, OneWallLifetimeKernelFamily a b W (hB i) ℱ (hBa i) (hind i))
  (x : Fin (n+1) → ↑(insert wall I : Set ℝ))

theorem oneWallChartVectorPath_eq_of_mem (j : ℕ)
    (hx : ∀ i, (x i).val ∈ Icc (W.lower j) (W.upper j)) :
    oneWallChartVectorPath F x j =
      fun t ω i => ((F i).charts j ⟨(x i).val,hx i⟩).path ω t := by
  funext t ω i
  exact dite_eq_left (hx i)

theorem oneWallChartSurvival_eq_capped (j : ℕ)
    (hx : ∀ i, (x i).val ∈ Icc (W.lower j) (W.upper j)) (T : ℝ≥0) :
    oneWallChartSurvival F x j T =
      oneWallCappedCollisionSurvival
        (fun t ω i => ((F i).charts j ⟨(x i).val,hx i⟩).path ω t)
        isLower (W.lower j) (W.upper j) (scalarInteriorHorizon j) T := by
  unfold oneWallChartSurvival oneWallCappedCollisionSurvival
  rw [oneWallChartVectorPath_eq_of_mem F x j hx]
  simp only [oneWallLifetimeChartClock,dite_eq_left (hx _),scalarOneWallClock]

theorem oneWallChartCollisionKilledLaw_eq_capped (j : ℕ)
    (hx : ∀ i, (x i).val ∈ Icc (W.lower j) (W.upper j)) (T : ℝ≥0) :
    oneWallChartCollisionKilledLaw F x j T =
      oneWallCappedCollisionKilledLaw P
        (fun t ω i => ((F i).charts j ⟨(x i).val,hx i⟩).path ω t)
        isLower (W.lower j) (W.upper j) (scalarInteriorHorizon j) T := by
  unfold oneWallChartCollisionKilledLaw oneWallCappedCollisionKilledLaw
  rw [oneWallChartSurvival_eq_capped F x j hx,oneWallChartVectorPath_eq_of_mem F x j hx]

variable (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I)
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hnoise : ∀ u ∈ I, ∀ v ∈ I, u ≠ v →
    (Real.sqrt (a u)-Real.sqrt (a v))^2 ≤ ρ |u-v|)

include R D in
/-- A common large chart contains every physical upper start and has
cap strictly above the requested deterministic observation. -/
theorem eventually_mem_oneWallCharts (T : ℝ≥0) :
    ∀ᶠ j in atTop, (∀ i, (x i).val ∈ Icc (W.lower j) (W.upper j)) ∧
      T < scalarInteriorHorizon j := by
  have hIn (i : Fin (n+1)) :
      ∀ᶠ j in atTop, (x i).val ∈ Icc (W.lower j) (W.upper j) := by
    rcases mem_insert_iff.mp (x i).property with he | hi
    · exact Eventually.of_forall fun j => by
        have hm : (if isLower then W.lower j else W.upper j) ∈
            Icc (W.lower j) (W.upper j) := by
          cases isLower
          · exact ⟨(W.lower_lt_upper j).le,le_rfl⟩
          · exact ⟨le_rfl,(W.lower_lt_upper j).le⟩
        exact (he.trans (W.physical_wall j).symm) ▸ hm
    · exact (W.cutoff_mem_Ioo_of_mem R.ordConnected D.endpoint_outside hi).mono
        (fun _ h => Ioo_subset_Icc_self h)
  have hTime : ∀ᶠ j in atTop, T < scalarInteriorHorizon j := by
    filter_upwards [eventually_ge_atTop (Nat.ceil T)] with j hj
    have he : T ≤ (j : ℝ≥0) := (Nat.le_ceil T).trans (by exact_mod_cast hj)
    exact he.trans_lt (lt_add_one _)
  exact (eventually_all.mpr hIn).and hTime

include R D hb hρ hnoise in
/-- Signed Karlin–McGregor identity for the actual independent one-wall
coordinates, including a start at the physical reflecting endpoint. -/
theorem integral_oneWallUpperCollisionKilledLaw_eq
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hx : StrictMono (fun i => (x i).val)) (T : ℝ≥0)
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hBnd : ∀ y, ‖f y‖ ≤ C) :
    (∫ y, f y ∂oneWallUpperCollisionKilledLaw F x T) =
      ∫ y, chamberAlternatingExtension f y ∂Measure.pi (fun i => (F i).law (x i) T) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_mem_oneWallCharts x R D T)
  let νj := fun j => oneWallChartCollisionKilledLaw F x (N+j) T
  let ν := oneWallUpperCollisionKilledLaw F x T
  let qj := fun j (i : Fin (n+1)) => oneWallLifetimeChartLaw (F i).charts (N+j) ((x i).val,T)
  let q := fun i => (F i).law (x i) T
  let (j : ℕ) (i : Fin (n+1)) : IsFiniteMeasure (qj j i) := by
    unfold qj oneWallLifetimeChartLaw
    infer_instance
  let (i : Fin (n+1)) : IsFiniteMeasure (q i) := by
    unfold q OneWallLifetimeKernelFamily.law
    infer_instance
  obtain ⟨hνmono,hνsup⟩ := oneWallUpperCollisionKilledLaw_eq_iSup_chart F x R D L hb hρ hnoise N T
  have hνle (j : ℕ) : νj j ≤ ν := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [show ν S = ⨆ j, νj j S from hνsup S hS]
    exact le_iSup (fun j => νj j S) j
  have hν : Tendsto (fun j => νj j univ) atTop (𝓝 (ν univ)) := by
    rw [show ν univ = ⨆ j, νj j univ from hνsup univ MeasurableSet.univ]
    exact tendsto_atTop_iSup (fun j k hjk => (hνmono hjk) univ)
  have hqle (j : ℕ) (i : Fin (n+1)) : qj j i ≤ q i := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [show q i S = ⨆ k, oneWallLifetimeChartLaw (F i).charts k ((x i).val,T) S from
      (F i).law_apply_eq_iSup_chart R D L hb hρ hnoise (x i) T hS]
    exact le_iSup (fun k => oneWallLifetimeChartLaw (F i).charts k ((x i).val,T) S) (N+j)
  have hq (i : Fin (n+1)) : Tendsto (fun j => qj j i univ) atTop (𝓝 (q i univ)) := by
    rw [show q i univ = ⨆ k, oneWallLifetimeChartLaw (F i).charts k ((x i).val,T) univ from
      (F i).law_apply_eq_iSup_chart R D L hb hρ hnoise (x i) T MeasurableSet.univ]
    have hc : Tendsto (fun j : ℕ => N+j) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun k => ⟨k,fun j hj => hj.trans (Nat.le_add_left j N)⟩)
    exact (tendsto_atTop_iSup (fun j k hjk =>
      (oneWallLifetimeChartLaw_monotone (F i).charts R D L hb hρ hnoise hjk ((x i).val,T)) univ)).comp hc
  have hAlt (j : ℕ) : (∫ y, f y ∂νj j) =
      ∫ y, chamberAlternatingExtension f y ∂Measure.pi (qj j) := by
    let k := N+j
    have hk := hN k (Nat.le_add_right N j)
    have hp := W.physical_wall k
    have hD : ScalarRegularEndpointLimits a b I (if isLower then W.lower k else W.upper k) :=
      hp.symm ▸ D
    have hDom : Icc (W.lower k) (W.upper k) \ {if isLower then W.lower k else W.upper k} ⊆ I :=
      hp.symm ▸ W.chart_subset k
    obtain ⟨Ls,hs⟩ := hD.exists_lipschitzOn_sqrt_two_compact R isLower (W.lower_lt_upper k) hDom
    have hb' := (hD.compact_coefficients R isLower (W.lower_lt_upper k) hDom L hb hρ hnoise).1
    let y (i : Fin (n+1)) : Icc (W.lower k) (W.upper k) := ⟨(x i).val,hk.1 i⟩
    have hRows (i : Fin (n+1)) : qj j i = compactScalarOneWallKernel ((F i).charts k) (y i) T :=
      oneWallLifetimeChartLaw_eq_of_mem (F i).charts k ((x i).val,T) (hk.1 i) hk.2
    change (∫ y, f y ∂oneWallChartCollisionKilledLaw F x k T) = _
    rw [oneWallChartCollisionKilledLaw_eq_capped F x k hk.1,show qj j = _ from funext hRows]
    exact integral_oneWallCappedCollisionKilledLaw_eq hNull hPaths hVector (W.lower_lt_upper k)
      Ls L hs hb' (fun i => (F i).charts k) y hx (scalarInteriorHorizon k) T hk.2 f hf C hC hBnd
  have hLeft := tendsto_integral_of_le_and_mass_convergence hνle hν f hf C hBnd
  have hRight := tendsto_integral_pi_of_coordinate_le_and_mass_convergence hqle hq
    (chamberAlternatingExtension f) (measurable_chamberAlternatingExtension hf)
    (((n+1).factorial : ℝ)*C) (norm_chamberAlternatingExtension_le f C hC hBnd)
  exact tendsto_nhds_unique hLeft (hRight.congr (fun j => (hAlt j).symm))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
