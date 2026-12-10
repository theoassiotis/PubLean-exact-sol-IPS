module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedAutonomousVectorLaw

/-! The actual lower chart clock and frozen ranked wall paths as functions
of the transported, individually stopped autonomous row. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open RandomInitialDualClock

/-- The compact lower chart is identified in law on two bases, jointly with
the retained input history. Both clocks and wall paths are the actual
objects used in the two-level construction. -/
theorem suppliedLowerChart_joint_identDistrib
    {Ω Ω' κ : Type*} {n : ℕ}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [P.IsComplete] [Q.IsComplete]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒢 : Filtration ℝ≥0 mΩ'}
    {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {C : Fin (n+1) → ℝ≥0 → Ω' → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hC : ∀ i, IsBrownianReal (C i) Q) (hCa : ∀ i, StronglyAdapted 𝒢 (C i))
    (hinc : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C i t ω-C i s ω) inferInstance) (𝒢 s) Q)
    (driver : Fin (n+1) → ℝ≥0 → κ) (initial : Fin (n+1) → κ)
    (W : Ω → κ → ℝ) (W' : Ω' → κ → ℝ)
    (hW : ∀ i ω t, W ω (driver i t) = B i t ω)
    (hW' : ∀ i ω t, W' ω (driver i t) = C i t ω)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hnull' : ∀ N : Set Ω', MeasurableSet N → Q N = 0 → MeasurableSet[𝒢 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} {z : ℝ} (E : ScalarInteriorExhaustion I z)
    (F : ∀ j (i : Fin (n+1)), RandomInitialInteriorPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun r => Real.sqrt (2*a r)) b (E.lower j) (E.upper j) (fun ω => W ω (initial i))
      (scalarInteriorHorizon j))
    (G : ∀ j (i : Fin (n+1)), RandomInitialInteriorPrefix Q (C i) (hC i) 𝒢 (hCa i) (hinc i)
      (fun r => Real.sqrt (2*a r)) b (E.lower j) (E.upper j) (fun ω => W' ω (initial i))
      (scalarInteriorHorizon j))
    (j : ℕ) {A D : ℝ} (hAl : A < E.lower j) (huD : E.upper j < D)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Icc A D))
    (ha : ContinuousOn a (Icc A D))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ Icc A D, ∀ y ∈ Icc A D, x ≠ y →
      (Real.sqrt (2*a x) - Real.sqrt (2*a y))^2 ≤ (K : ℝ) * ρ |x-y|)
    (hStart : ∀ i ω, W ω (initial i) ∈ Ioo (E.lower j) (E.upper j))
    (hStart' : ∀ i ω, W' ω (initial i) ∈ Ioo (E.lower j) (E.upper j))
    (hLaw : IdentDistrib W W' P Q) :
    IdentDistrib (fun ω => (W ω,stageClock F j ω,fun t => walls F j t ω))
      (fun ω => (W' ω,stageClock G j ω,fun t => walls G j t ω)) P Q := by
  let T := scalarInteriorHorizon j
  have hlu : E.lower j < E.upper j := (E.lower_initial j).trans (E.upper_initial j)
  have h := suppliedAutonomousVector_joint_identDistrib_on_Icc
    hB hBa hind hC hCa hinc driver initial W W' hW hW' hnull hnull'
    (scalarInteriorHorizon_pos j) hAl hlu huD L hb
    ((continuousOn_const.mul ha).sqrt) hρ K hnoise hStart hStart' (F j) (G j) hLaw
  let read := fun p : (κ → ℝ) × (Fin (n+1) → ℝ≥0 × (ℝ≥0 → ℝ)) =>
    (p.1,lowerStageReadout (E.lower j) (E.upper j) j T (fun t i => (p.2 i).2 t))
  have hr : Measurable read := measurable_fst.prodMk
    ((lowerStageReadout_measurable (E.lower j) (E.upper j) j T).comp
      (Measurable.of_eval fun t => Measurable.of_eval fun i =>
        (measurable_pi_apply t).comp (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))))
  have h' := h.comp hr
  have hf : (read ∘ fun ω => (W ω,fun i => (coordinateClock F j i ω,
       fun t => raw F j (min t (coordinateClock F j i ω)) ω i))) =
       fun ω => (W ω,stageClock F j ω,fun t => walls F j t ω) := by
    funext ω
    exact Prod.ext rfl (lowerStageReadout_eq_actual F j ω)
  have hg : (read ∘ fun ω => (W' ω,fun i => (coordinateClock G j i ω,
       fun t => raw G j (min t (coordinateClock G j i ω)) ω i))) =
       fun ω => (W' ω,stageClock G j ω,fun t => walls G j t ω) := by
    funext ω
    exact Prod.ext rfl (lowerStageReadout_eq_actual G j ω)
  change IdentDistrib (read ∘ fun ω => (W ω,fun i => (coordinateClock F j i ω,
      fun t => raw F j (min t (coordinateClock F j i ω)) ω i)))
    (read ∘ fun ω => (W' ω,fun i => (coordinateClock G j i ω,
      fun t => raw G j (min t (coordinateClock G j i ω)) ω i))) P Q at h'
  rwa [hf,hg] at h'

end InterlacingDiffusions.Stochastic.ScalarStartLaw
