module

public import InterlacingDiffusions.Stochastic.TwoLevelCompactStageNonarrival
public import InterlacingDiffusions.Stochastic.DualInterlacingNestedCharts

/-! Strong pre-killing construction by actual compatible compact equations
for the interior source endpoint cases. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic
namespace TwoLevelCompactStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → I)
  (δ : ℕ → ℝ) (outer : ScalarInteriorExhaustion I (y 0))

variable {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}

omit δ outer in
/-- Compatible compact reflected equations with their actual patched lifetime
and individual regulators. Both source orientations use this carrier. -/
structure InteriorStageConstruction where
  delta : ℕ → ℝ
  inner : ScalarInteriorExhaustion I (y 0)
  outer : ScalarInteriorExhaustion I (y 0)
  prefixes : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
    (fun r => Real.sqrt (2*a r)) b (outer.lower j) (outer.upper j) (scalarInteriorHorizon j)
    (lower F w delta outer j) (upper F w delta outer j) (fun i _ => (x i).val)
  delta_pos : ∀ j, 0 < delta j
  delta_antitone : Antitone delta
  delta_limit : Tendsto delta atTop (𝓝 0)
  gap : ∀ j (i : Fin n), 2*delta j ≤ y i.succ-y i.castSucc
  padded : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j
  y_inside : ∀ j i, Icc ((E i).lower j) ((E i).upper j) ⊆ Ioo (inner.lower j) (inner.upper j)
  x_inside : ∀ j i, (x i).val ∈ Ioo (inner.lower j) (inner.upper j)
  clock_mono : ∀ᵐ ω ∂P, Monotone (fun j => clock F w x delta outer inner prefixes j ω)
  patch : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock F w x delta outer inner prefixes j ω → ∀ i,
    rawX F w x delta outer prefixes j t ω i = path F w x delta outer prefixes t ω i ∧
      ((prefixes j).equation i).lowerPush ω t = lowerPush F w x delta outer prefixes t ω i ∧
      ((prefixes j).equation i).upperPush ω t = upperPush F w x delta outer prefixes t ω i
  lifetime_eq : lifetime F w x delta outer inner prefixes =ᵐ[P] DualInterlacingClock.lifetime F delta

omit δ outer in
/-- Construct all compatible X prefixes from the original dual family and
Brownian drivers. The only physical conditions exclude primal X arrival at
an exterior side without a genuine Y wall. -/
theorem exists_interiorStageConstruction
    (R : ScalarDiffusionRegularOn a b I)
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hLower : (∀ i, ∃ l, w.lower i = some l) ∨ scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : (∀ i, ∃ u, w.upper i = some u) ∨ scalarFellerUpperSigma a b I c k v = ⊤)
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (hy : StrictMono y)
    (hInitL : ∀ i j, w.lower i = some j → y j ≤ (x i).val)
    (hInitU : ∀ i j, w.upper i = some j → (x i).val ≤ y j) :
    Nonempty (InteriorStageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) F w x) := by
  obtain ⟨δ,hδ,hδm,hδ0,hGap⟩ := DualInterlacingClock.exists_gapSequence hy
  obtain ⟨inner,outer,hPad,hYIn,hXIn⟩ := DualInterlacingClock.exists_nested_stage_charts E x
  obtain ⟨S⟩ := exists_prefixes F w x δ outer inner hPad hYIn hXIn hδ hGap
    R L K hb hρ hnoise XB hXB hXBa hindX (fun N _ hN => hNull N hN) hInitL hInitU
  have hA := stages_agree F w x δ outer inner S hδ hGap hXIn hPad hYIn L K hb hρ hnoise
  have hM := clock_ae_monotone F w x δ outer inner S hδ hGap hXIn hδm
    (hA.mono fun _ h j k t ht => funext fun i => (h j k t ht i).1)
  exact ⟨⟨δ,inner,outer,S,hδ,hδm,hδ0,hGap,hPad,hYIn,hXIn,hM,
    patches_agree F w x δ outer inner S hM hA,
    lifetime_eq_dual_of_feller F w x δ outer inner S hδ hδm hGap hXIn hPad hYIn
      R hc hk hv hLower hUpper⟩⟩


omit F w x δ outer [Nonempty ι] in
/-- The autonomous dual family used by the moving-wall construction is
obtained on the original coordinate Brownian bases by the checked scalar
interior constructor. No transition kernel is supplied as a premise. -/
theorem exists_autonomous_dual_prefixes
    (R : ScalarDiffusionRegularOn a b I)
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) (hy : ∀ j, y j ∈ I) :
    ∃ E : ∀ j, ScalarInteriorExhaustion I (y j),
      Nonempty (∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
        a (fun r => deriv a r-b r) (E j)) := by
  let E (j : Fin (n+1)) :=
    (exists_scalarInteriorExhaustion R.isOpen R.ordConnected (hy j)).some
  exact ⟨E,⟨fun j => (ScalarWeakLaw.exists_regular_family_for_exhaustion
    (hYB j) ℱ (hYBa j) (hindY j) (fun N _ hN => hNull N hN) R.dual (E j)).some⟩⟩

end TwoLevelCompactStage
end InterlacingDiffusions.Stochastic
