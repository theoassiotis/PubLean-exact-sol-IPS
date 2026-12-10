module

public import InterlacingDiffusions.Stochastic.CompactReflectedClock
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixExtension
public import InterlacingDiffusions.Analysis.ScalarDiffusionCompactEscape

/-! Bounded closed spatial exits for a finite edge vector on an interior
exhaustion. A fixed continuous live trajectory reaches the time cap on all
sufficiently large charts. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Shorten a genuine reflected prefix without changing its path,
regulators, or original stochastic integral. -/
def ReflectedPrefixEquation.restrictClock
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
    {σ b : ℝ → ℝ} {l u : Ω → C(ℝ≥0, ℝ)} {κ₁ κ₂ : Ω → ℝ≥0}
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u κ₂) (hκ : ∀ᵐ sample ∂P, κ₁ sample ≤ κ₂ sample) :
    ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u κ₁ := by
  refine { S with
    lower_bound := ?_
    upper_bound := ?_
    lower_contact := ?_
    upper_contact := ?_
    noise_prefix := ?_
    drift_prefix := ?_
    integral_equation := ?_ }
  · filter_upwards [S.lower_bound,hκ] with sample h hs t ht
    exact h t (ht.trans hs)
  · filter_upwards [S.upper_bound,hκ] with sample h hs t ht
    exact h t (ht.trans hs)
  · filter_upwards [S.lower_contact,hκ] with sample h hs
    exact ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr hs) h
  · filter_upwards [S.upper_contact,hκ] with sample h hs
    exact ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr hs) h
  · filter_upwards [S.noise_prefix,hκ] with sample h hs t ht
    exact h t (ht.trans hs)
  · filter_upwards [S.drift_prefix,hκ] with sample h hs t ht
    exact h t (ht.trans hs)
  · filter_upwards [S.integral_equation,hκ] with sample h hs t ht
    exact h t (ht.trans hs)

/-- Once a finite continuous path stays in the true interval through the
physical horizon, the spatial exit stops at that horizon eventually. -/
theorem compactVectorExit_eventually_eq_horizon {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {I : Set ℝ} {c : ℝ} (E : ScalarInteriorExhaustion I c)
    (X : ℝ≥0 → Ω → ι → ℝ) (T : ℝ≥0) (sample : Ω)
    (hc : Continuous (fun t => X t sample)) (hI : ∀ t ≤ T, ∀ i, X t sample i ∈ I) :
    ∀ᶠ n in atTop,
      boundedClosedExitTime (fun t s => compactVectorSensor (E.lower n) (E.upper n) (X t s)) T sample = T := by
  have hChart (i : ι) : ∀ᶠ n in atTop, ∀ t ≤ T,
      X t sample i ∈ Ioo (E.lower n) (E.upper n) := by
    let f (t : ℝ≥0) := X t sample i
    let K := f '' Icc 0 T
    have hK : IsCompact K := isCompact_Icc.image ((continuous_apply i).comp hc)
    have hKI : K ⊆ I := by
      rintro _ ⟨t,ht,rfl⟩
      exact hI t ht.2 i
    obtain ⟨N,hN⟩ := E.eventually_contains_compact hK hKI
    filter_upwards [eventually_ge_atTop N] with n hn t ht
    exact hN n hn ⟨t,⟨bot_le,ht⟩,rfl⟩
  filter_upwards [eventually_all.mpr hChart] with n hn
  let q (t : ℝ≥0) (s : Ω) := compactVectorSensor (E.lower n) (E.upper n) (X t s)
  have hq : Continuous (fun t => q t sample) := (compactVectorSensor_continuous _ _).comp hc
  have hle := boundedClosedExitTime_le q T sample
  apply le_antisymm hle
  by_contra! hlt
  have hhit := boundedClosedExitTime_touch q T sample hq hlt
  exact (not_le_of_gt (compactVectorSensor_pos_iff.mpr
    (fun i => hn i _ hle))) hhit

end InterlacingDiffusions.Stochastic
