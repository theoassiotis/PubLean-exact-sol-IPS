module

public import InterlacingDiffusions.Stochastic.CompactReflectedStageConsistency
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RegularWallCompactClock

/-! Overlapping closed charts can retain a genuine reflecting wall on one
side. Once the genuine walls agree, the checked compact prefix uniqueness
argument identifies the two actual paths and both pushes. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {a c a' c' l u l' u' : ℝ} {T U : ℝ≥0}
  {lo hi lo' hi' : ι → Ω → C(ℝ≥0,ℝ)} {ξ : ι → Ω → ℝ}
  (S : CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b a c T lo hi ξ)
  (R : CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b a' c' U lo' hi' ξ)
  (pL pU : ι → Bool) (q r : ℝ≥0 → Ω → ℝ)

local notation "X" => (fun t ω i => ReflectedPrefixEquation.path (S.equation i) t ω)
local notation "Y" => (fun t ω i => ReflectedPrefixEquation.path (R.equation i) t ω)
local notation "κ" => regularWallCompactClock pL pU q T l u X
local notation "κ'" => regularWallCompactClock pL pU r U l' u' Y

private theorem regularWallCompactClock_eq_compactReflectedClock_of_mem
    {Z : ℝ≥0 → Ω → ι → ℝ}
    (pL pU : ι → Bool) (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (l u a c : ℝ)
    (hX : ∀ ω t i, Z t ω i ∈ Icc a c) :
    regularWallCompactClock pL pU q T l u Z = compactReflectedClock
      (fun t ω => min (q t ω) (regularWallVectorSensor pL pU l u (Z t ω)))
      T (a-1) (c+1) Z := by
  funext ω
  let f := fun t v => min (q t v) (regularWallVectorSensor pL pU l u (Z t v))
  let g := fun t v => compactVectorSensor (a-1) (c+1) (Z t v)
  have hg : boundedClosedExitTime g T ω = T := by
    have hEmpty : {t | t ≤ T ∧ g t ω ≤ 0} = (∅ : Set ℝ≥0) := by
      ext t
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      intro hh
      have hp : 0 < g t ω := compactVectorSensor_pos_iff.mpr fun i =>
        ⟨(by linarith only [(hX ω t i).1]),(by linarith only [(hX ω t i).2])⟩
      exact not_le_of_gt hp hh.2
    rw [boundedClosedExitTime,hEmpty,empty_union,csInf_singleton]
  change boundedClosedExitTime f T ω = boundedClosedExitTime (fun t v => min (f t v) (g t v)) T ω
  have h := boundedClosedExitTime_min_sensor_horizon f g T T ω
  simpa only [min_self,hg,min_eq_left (boundedClosedExitTime_le f T ω)] using h.symm

/-- Prefix uniqueness for the literal clocks with genuine physical sides
omitted. The comparison encloses the two compact carriers in auxiliary
open intervals and applies the existing same-basis proof there. -/
theorem CompactCoordinatePrefixFamily.path_push_agree_on_shared_regular_cutoff
    (hqa : StronglyAdapted ℱ q) (hra : StronglyAdapted ℱ r)
    (hqc : ∀ ω, Continuous (fun t => q t ω)) (hrc : ∀ ω, Continuous (fun t => r t ω))
    {D : Set ℝ} (hD : Icc a c ⊆ D) (hD' : Icc a' c' ⊆ D)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K L : ℝ≥0)
    (hnoise : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → (σ x-σ y)^2 ≤ (K : ℝ)*ρ |x-y|)
    (hb : LipschitzOnWith L b D)
    (hWalls : ∀ᵐ ω ∂P, ∀ t ≤ min (κ ω) (κ' ω), ∀ i,
      lo' i ω t ≤ lo i ω t ∧ hi i ω t ≤ hi' i ω t ∧
      (lo i ω t = lo' i ω t ∨ lo i ω t < X t ω i) ∧
      (hi i ω t = hi' i ω t ∨ X t ω i < hi i ω t) ∧ lo' i ω t < hi' i ω t) :
    ∀ᵐ ω ∂P, ∀ t ≤ min (κ ω) (κ' ω), ∀ i,
      X t ω i = Y t ω i ∧
        (S.equation i).lowerPush ω t = (R.equation i).lowerPush ω t ∧
        (S.equation i).upperPush ω t = (R.equation i).upperPush ω t := by
  let qs := fun t ω => min (q t ω) (regularWallVectorSensor pL pU l u (X t ω))
  let rs := fun t ω => min (r t ω) (regularWallVectorSensor pL pU l' u' (Y t ω))
  have hqsA : StronglyAdapted ℱ qs := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((hqa t).prodMk ((regularWallVectorSensor_continuous pL pU l u).comp_stronglyMeasurable (S.adapted t)))
  have hrsA : StronglyAdapted ℱ rs := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((hra t).prodMk ((regularWallVectorSensor_continuous pL pU l' u').comp_stronglyMeasurable (R.adapted t)))
  have hqsC (ω : Ω) : Continuous (fun t => qs t ω) :=
    (hqc ω).min ((regularWallVectorSensor_continuous pL pU l u).comp (S.continuous ω))
  have hrsC (ω : Ω) : Continuous (fun t => rs t ω) :=
    (hrc ω).min ((regularWallVectorSensor_continuous pL pU l' u').comp (R.continuous ω))
  have hS := regularWallCompactClock_eq_compactReflectedClock_of_mem pL pU q T l u a c
    (fun ω t i => S.domain i ω t)
  have hR := regularWallCompactClock_eq_compactReflectedClock_of_mem pL pU r U l' u' a' c'
    (fun ω t i => R.domain i ω t)
  rw [hS,hR] at hWalls ⊢
  exact S.path_push_agree_on_shared_cutoff R qs rs hqsA hrsA hqsC hrsC hD hD' hρ K L hnoise hb hWalls

end InterlacingDiffusions.Stochastic
