module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MovingWallLawTransport

/-! Law transport for supplied reflected coordinates on a deterministic compact
time cap. The input history and every dependence between coordinates are kept. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem positiveConstantSensor_exit_eq_cap {Ω : Type*} (T : ℝ≥0) (ω : Ω) :
    boundedClosedExitTime (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) T ω = T := by
  apply le_antisymm (boundedClosedExitTime_le _ _ _)
  by_contra! h
  exact (not_le_of_gt zero_lt_one : ¬ (1 : ℝ) ≤ 0)
    (boundedClosedExitTime_touch _ _ _ continuous_const h)

/-- Equal laws of the retained input histories give equal joint laws of those
histories and the genuine finite vector of reflected paths through the cap.
The encoded history supplies each Brownian driver and the measurable wall and
initial-level readouts. -/
theorem movingWallCappedVector_joint_identDistrib_on_Icc
    {Ω Ω' ι κ : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [P.IsComplete] [Q.IsComplete]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒢 : Filtration ℝ≥0 mΩ'}
    {Bs : ι → ℝ≥0 → Ω → ℝ} {Cs : ι → ℝ≥0 → Ω' → ℝ}
    (hBs : ∀ i, IsBrownianReal (Bs i) P) (hBsa : ∀ i, StronglyAdapted ℱ (Bs i))
    (hBsi : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => Bs i t ω - Bs i s ω) inferInstance) (ℱ s) P)
    (hCs : ∀ i, IsBrownianReal (Cs i) Q) (hCsa : ∀ i, StronglyAdapted 𝒢 (Cs i))
    (hCsi : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => Cs i t ω - Cs i s ω) inferInstance) (𝒢 s) Q)
    (driver : ι → ℝ≥0 → κ) (W : Ω → κ → ℝ) (W' : Ω' → κ → ℝ)
    (hW : ∀ i ω t, W ω (driver i t) = Bs i t ω)
    (hW' : ∀ i ω t, W' ω (driver i t) = Cs i t ω)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hnull' : ∀ N : Set Ω', MeasurableSet N → Q N = 0 → MeasurableSet[𝒢 0] N)
    {σ b : ℝ → ℝ} {T : ℝ≥0}
    (a c : ℝ) (hac : a ≤ c) (Lb : ℝ≥0) (hbL : LipschitzOnWith Lb b (Icc a c))
    (hσc : ContinuousOn σ (Icc a c))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c,
      x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (l u : ι → Ω → C(ℝ≥0,ℝ)) (l' u' : ι → Ω' → C(ℝ≥0,ℝ))
    (ξ : ι → Ω → ℝ) (η : ι → Ω' → ℝ)
    (hl : ∀ i, Adapted ℱ (fun t ω => l i ω t)) (hu : ∀ i, Adapted ℱ (fun t ω => u i ω t))
    (hl' : ∀ i, Adapted 𝒢 (fun t ω => l' i ω t)) (hu' : ∀ i, Adapted 𝒢 (fun t ω => u' i ω t))
    (hsep : ∀ i ω t, t ≤ T → l i ω t < u i ω t)
    (hsep' : ∀ i ω t, t ≤ T → l' i ω t < u' i ω t)
    (hwall : ∀ i ω t, t ≤ T → a ≤ l i ω t ∧ u i ω t ≤ c)
    (hwall' : ∀ i ω t, t ≤ T → a ≤ l' i ω t ∧ u' i ω t ≤ c)
    (hξa : ∀ i, StronglyMeasurable[ℱ 0] (ξ i)) (hηa : ∀ i, StronglyMeasurable[𝒢 0] (η i))
    (hξl : ∀ i ω, l i ω 0 ≤ ξ i ω) (hξu : ∀ i ω, ξ i ω ≤ u i ω 0)
    (hηl : ∀ i ω, l' i ω 0 ≤ η i ω) (hηu : ∀ i ω, η i ω ≤ u' i ω 0)
    (S : ∀ i, ReflectedPrefixEquation P (Bs i) (hBs i) ℱ (hBsa i) (hBsi i) σ b
      (l i) (u i) (fun _ => T))
    (S' : ∀ i, ReflectedPrefixEquation Q (Cs i) (hCs i) 𝒢 (hCsa i) (hCsi i) σ b
      (l' i) (u' i) (fun _ => T))
    (hS₀ : ∀ i, (S i).path 0 =ᵐ[P] ξ i) (hS'₀ : ∀ i, (S' i).path 0 =ᵐ[Q] η i)
    (input : ι → (κ → ℝ) → (ℝ≥0 → ℝ) × ((ℝ≥0 → ℝ) × ℝ))
    (hinput : ∀ i, Measurable (input i))
    (hinputP : ∀ i, ∀ᵐ ω ∂P, input i (W ω) =
      ((fun t => l i ω (min t T)),(fun t => u i ω (min t T)),ξ i ω))
    (hinputQ : ∀ i, ∀ᵐ ω ∂Q, input i (W' ω) =
      ((fun t => l' i ω (min t T)),(fun t => u' i ω (min t T)),η i ω))
    (hLaw : IdentDistrib W W' P Q) :
    IdentDistrib (fun ω => (W ω,fun i t => (S i).path (min t T) ω))
      (fun ω => (W' ω,fun i t => (S' i).path (min t T) ω)) P Q := by
  let q (_ : ℝ≥0) (_ : Ω) : ℝ := 1
  let q' (_ : ℝ≥0) (_ : Ω') : ℝ := 1
  let R (i : ι) := (S i).restrictPrefix (boundedClosedExitTime q T)
    (Eventually.of_forall (boundedClosedExitTime_le q T))
    (l i) (u i) (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  let R' (i : ι) := (S' i).restrictPrefix (boundedClosedExitTime q' T)
    (Eventually.of_forall (boundedClosedExitTime_le q' T))
    (l' i) (u' i) (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  have hq (ω : Ω) : boundedClosedExitTime q T ω = T := positiveConstantSensor_exit_eq_cap T ω
  have hq' (ω : Ω') : boundedClosedExitTime q' T ω = T := positiveConstantSensor_exit_eq_cap T ω
  have h := movingWallStoppedVector_joint_identDistrib_on_Icc hBs hBsa hBsi hCs hCsa hCsi
    driver W W' hW hW' (fun _ => T) measurable_const q q'
    (fun _ => stronglyMeasurable_const) (fun _ => stronglyMeasurable_const)
    (Eventually.of_forall fun _ => continuous_const) (Eventually.of_forall fun _ => continuous_const)
    (Eventually.of_forall fun ω => (hq ω).symm) (Eventually.of_forall fun ω => (hq' ω).symm)
    hnull hnull' a c hac Lb hbL hσc hρ K hnoise l u l' u' ξ η hl hu hl' hu'
    hsep hsep' hwall hwall' hξa hηa hξl hξu hηl hηu R R' hS₀ hS'₀ input hinput hinputP hinputQ hLaw
  change IdentDistrib (fun ω => (W ω,fun i t => (S i).path (min t (boundedClosedExitTime q T ω)) ω))
    (fun ω => (W' ω,fun i t => (S' i).path (min t (boundedClosedExitTime q' T ω)) ω)) P Q at h
  simpa only [hq,hq'] using h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
