module

public import InterlacingDiffusions.Stochastic.CompactReflectedClock
public import InterlacingDiffusions.Stochastic.CompactInterlacingPrefixOrientations
public import InterlacingDiffusions.Stochastic.ReflectedYWContactConsistency

/-! Matching adjacent charts with possibly different artificial walls.
The X equation is compared only on a shared closed cutoff. -/

@[expose] public section
noncomputable section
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
  {lo hi lo' hi' : ι → Ω → C(ℝ≥0, ℝ)} {ξ : ι → Ω → ℝ}
  (S : CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b a c T lo hi ξ)
  (R : CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b a' c' U lo' hi' ξ)
  (q r : ℝ≥0 → Ω → ℝ)

set_option quotPrecheck false
local notation "X" => (fun t v i => (S.equation i).path t v)
local notation "Y" => (fun t v i => (R.equation i).path t v)
local notation "κ" => compactReflectedClock q T l u X
local notation "κ'" => compactReflectedClock r U l' u' Y

/-- Ordered artificial walls can differ between two charts if their old
contact is excluded through the shared compact cutoff. Actual moving
walls agree on that cutoff. This yields agreement of both individual pushes. -/
theorem CompactCoordinatePrefixFamily.path_push_agree_on_shared_cutoff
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
  let qs : ℝ≥0 → Ω → ℝ := fun t v => min (q t v) (compactVectorSensor l u (X t v))
  let rs : ℝ≥0 → Ω → ℝ := fun t v => min (r t v) (compactVectorSensor l' u' (Y t v))
  let w : ℝ≥0 → Ω → ℝ := fun t v => min (qs t v) (rs t v)
  let η := boundedClosedExitTime w (min T U)
  have hη (ω : Ω) : η ω = min (κ ω) (κ' ω) :=
    boundedClosedExitTime_min_sensor_horizon qs rs T U ω
  have hCutS : ∀ᵐ ω ∂P, η ω ≤ T := Eventually.of_forall fun ω =>
    (boundedClosedExitTime_le w _ ω).trans (min_le_left _ _)
  have hCutR : ∀ᵐ ω ∂P, η ω ≤ U := Eventually.of_forall fun ω =>
    (boundedClosedExitTime_le w _ ω).trans (min_le_right _ _)
  have hwc (ω : Ω) : Continuous (fun t => w t ω) :=
    ((hqc ω).min ((compactVectorSensor_continuous l u).comp (S.continuous ω))).min
      ((hrc ω).min ((compactVectorSensor_continuous l' u').comp (R.continuous ω)))
  have hwa : StronglyAdapted ℱ w := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      (((continuous_fst.min continuous_snd).comp_stronglyMeasurable
        ((hqa t).prodMk ((compactVectorSensor_continuous l u).comp_stronglyMeasurable (S.adapted t)))).prodMk
        ((continuous_fst.min continuous_snd).comp_stronglyMeasurable
          ((hra t).prodMk ((compactVectorSensor_continuous l' u').comp_stronglyMeasurable (R.adapted t)))))
  have hw := hWalls.mono fun ω h t (ht : t ≤ η ω) => h t (ht.trans_eq (hη ω))
  have hBoth (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ η ω,
      X t ω i = Y t ω i ∧
        (S.equation i).lowerPush ω t = (R.equation i).lowerPush ω t ∧
        (S.equation i).upperPush ω t = (R.equation i).upperPush ω t := by
    let S' := (S.equation i).restrictPrefixOfContact η hCutS (lo' i) (hi' i)
      (by
        filter_upwards [hCutS,hw,(S.equation i).lower_bound] with ω hcut hWall hB t ht
        exact (hWall t ht i).1.trans (hB t (ht.trans hcut)))
      (by
        filter_upwards [hCutS,hw,(S.equation i).upper_bound] with ω hcut hWall hB t ht
        exact (hB t (ht.trans hcut)).trans (hWall t ht i).2.1)
      (hw.mono fun ω hWall t ht hc => by
        rcases (hWall t ht i).2.2.1 with he | hl
        · exact hc.trans he
        · exact (hl.ne hc.symm).elim)
      (hw.mono fun ω hWall t ht hc => by
        rcases (hWall t ht i).2.2.2.1 with he | hl
        · exact hc.trans he
        · exact (hl.ne hc).elim)
    let R' := (R.equation i).restrictPrefix η hCutR (lo' i) (hi' i)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    exact S'.path_push_unique_of_contact R' hwa (Eventually.of_forall hwc) hρ K hnoise
      (Eventually.of_forall fun ω t _ => hD (S.domain i ω t))
      (Eventually.of_forall fun ω t _ => hD' (R.domain i ω t)) L hb
      (Eventually.of_forall fun ω => (S.initial i ω).trans (R.initial i ω).symm)
      (hw.mono fun _ h t ht => (h t ht i).2.2.2.2)
  filter_upwards [ae_all_iff.mpr hBoth] with ω h t ht i
  exact h i t (ht.trans_eq (hη ω).symm)

end InterlacingDiffusions.Stochastic
