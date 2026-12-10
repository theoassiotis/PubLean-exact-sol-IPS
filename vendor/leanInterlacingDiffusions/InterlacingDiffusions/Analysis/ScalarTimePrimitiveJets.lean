module

public import InterlacingDiffusions.Analysis.ScalarScaleDerivativePDE

/-! Positive-time differentiation of a classical scalar Poisson family.
The evolution input is the generator of its actual interval primitive. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology Interval ENNReal

namespace InterlacingDiffusions.Analysis

/-- The spatial generator commutes with a compact time integral when the
displayed first and second spatial derivatives are jointly continuous. -/
theorem scalarDiffusionGenerator_timeIntegral
    {I : Set ℝ} (hI : IsOpen I) {s t x : ℝ} (hst : s ≤ t) (hx : x ∈ I)
    (a b : ℝ → ℝ) {U Ux Uxx : ℝ → ℝ → ℝ}
    (hU : ContinuousOn (uncurry U) (Icc s t ×ˢ I))
    (hUx : ContinuousOn (uncurry Ux) (Icc s t ×ˢ I))
    (hUxx : ContinuousOn (uncurry Uxx) (Icc s t ×ˢ I))
    (hD : ∀ r ∈ Icc s t, ∀ y ∈ I, HasDerivAt (U r) (Ux r y) y)
    (hDD : ∀ r ∈ Icc s t, ∀ y ∈ I, HasDerivAt (Ux r) (Uxx r y) y) :
    scalarDiffusionGenerator a b (fun y => ∫ r in s..t, U r y) x =
      ∫ r in s..t, (a x * Uxx r x + b x * Ux r x) := by
  have e₁ (y : ℝ) (hy : y ∈ I) :
      deriv (fun z => ∫ r in s..t, U r z) y = ∫ r in s..t, Ux r y :=
    (hasDerivAt_intervalIntegral_parameter_of_le hI hst hy hU hUx hD).deriv
  have hdd := hasDerivAt_intervalIntegral_parameter_of_le hI hst hx hUx hUxx hDD
  have ev : deriv (fun z => ∫ r in s..t, U r z) =ᶠ[𝓝 x]
      (fun z => ∫ r in s..t, Ux r z) := by
    filter_upwards [hI.mem_nhds hx] with y hy using e₁ y hy
  have e₂ : deriv (deriv (fun z => ∫ r in s..t, U r z)) x = ∫ r in s..t, Uxx r x :=
    (hdd.congr_of_eventuallyEq ev).deriv
  have hix : IntervalIntegrable (fun r => Ux r x) volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact hUx.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,hx⟩)
  have hixx : IntervalIntegrable (fun r => Uxx r x) volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact hUxx.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,hx⟩)
  rw [scalarDiffusionGenerator,e₁ x hx,e₂,
    intervalIntegral.integral_add (hixx.const_mul _) (hix.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

/-- A classical scalar spatial family which has the correct time primitive
satisfies the pointwise time equation, with no uniform spatial bounds. -/
theorem hasDerivAt_time_of_scalarGenerator_timePrimitive
    {S I : Set ℝ} (hS : IsOpen S) (hSC : OrdConnected S) (hI : IsOpen I)
    (a b : ℝ → ℝ) {U Ux Uxx : ℝ → ℝ → ℝ}
    (hU : ContinuousOn (uncurry U) (S ×ˢ I))
    (hUx : ContinuousOn (uncurry Ux) (S ×ˢ I))
    (hUxx : ContinuousOn (uncurry Uxx) (S ×ˢ I))
    (hD : ∀ r ∈ S, ∀ y ∈ I, HasDerivAt (U r) (Ux r y) y)
    (hDD : ∀ r ∈ S, ∀ y ∈ I, HasDerivAt (Ux r) (Uxx r y) y)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    (hInt : ∀ s ∈ S, ∀ t ∈ S, s ≤ t →
      EqOn (scalarDiffusionGenerator a b (fun y => ∫ r in s..t, U r y))
        (fun y => U t y - U s y) I)
    {t x : ℝ} (ht : t ∈ S) (hx : x ∈ I) :
    HasDerivAt (fun r => U r x) (a x * Uxx t x + b x * Ux t x) t := by
  let W (r y : ℝ) := a y * Uxx r y + b y * Ux r y
  have hW : ContinuousOn (uncurry W) (S ×ˢ I) :=
    ((ha.comp continuous_snd.continuousOn (fun _ p => p.2)).mul hUxx).add
      ((hb.comp continuous_snd.continuousOn (fun _ p => p.2)).mul hUx)
  have hOrd (s : ℝ) (hs : s ∈ S) (r : ℝ) (hr : r ∈ S) (hsr : s ≤ r) :
      (∫ u in s..r, W u x) = U r x - U s x := by
    have hseg := hSC.out hs hr
    exact (scalarDiffusionGenerator_timeIntegral hI hsr hx a b
      (hU.mono (prod_mono hseg Subset.rfl)) (hUx.mono (prod_mono hseg Subset.rfl))
      (hUxx.mono (prod_mono hseg Subset.rfl))
      (fun q hq => hD q (hseg hq)) (fun q hq => hDD q (hseg hq))).symm.trans
      (hInt s hs r hr hsr hx)
  have hAll (r : ℝ) (hr : r ∈ S) : (∫ u in t..r, W u x) = U r x - U t x := by
    rcases le_total t r with h | h
    · exact hOrd t ht r hr h
    · rw [intervalIntegral.integral_symm r t, hOrd r hr t ht h]
      ring
  have hc : ContinuousOn (fun r => W r x) S :=
    hW.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr,hx⟩)
  have hd := (intervalIntegral.integral_hasDerivAt_right (a := t) (b := t)
    IntervalIntegrable.refl (hc.stronglyMeasurableAtFilter hS t ht)
    (hc.continuousAt (hS.mem_nhds ht))).add_const (U t x)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hS.mem_nhds ht] with r hr
  rw [hAll r hr,sub_add_cancel]

end InterlacingDiffusions.Analysis
