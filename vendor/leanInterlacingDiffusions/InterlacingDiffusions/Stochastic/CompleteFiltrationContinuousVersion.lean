module

public import InterlacingDiffusions.Stochastic.FullMeasureTrace
public import Mathlib.Probability.Process.Stopping

/-! Continuous process representatives and literal stopped adaptedness
on the original filtration containing the null sets at time zero. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped NNReal Topology

namespace InterlacingDiffusions.Stochastic

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [TopologicalSpace E] {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E}

/-- Repair all exceptional paths on a single measurable time-zero null
event. The new path agrees with the actual path at all times almost surely. -/
theorem exists_everywhereContinuous_adapted_version
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (x : E) :
    ∃ X' : ℝ≥0 → Ω → E, StronglyAdapted ℱ X' ∧
      (∀ ω, Continuous (fun t => X' t ω)) ∧ ∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω := by
  classical
  obtain ⟨G,hG,hfull,hGc⟩ := exists_measurable_full_set hXc
  have hG₀ : MeasurableSet[ℱ 0] G := by
    have hGc₀ : MeasurableSet[ℱ 0] Gᶜ := hNull _ hG.compl (ae_iff.mp hfull)
    simpa only [compl_compl] using hGc₀.compl
  let X' : ℝ≥0 → Ω → E := fun t => G.piecewise (X t) (fun _ => x)
  refine ⟨X',fun t => (hXa t).piecewise (ℱ.mono zero_le G hG₀) stronglyMeasurable_const,?_,?_⟩
  · intro ω
    by_cases hω : ω ∈ G
    · simpa only [X',piecewise_eq_of_mem G _ _ hω] using hGc ω hω
    · simp only [X',piecewise_eq_of_notMem G _ _ hω,continuous_const]
  · filter_upwards [hfull] with ω hω t
    exact piecewise_eq_of_mem G _ _ hω

/-- Literal stopped evaluations remain adapted when the original paths are
almost surely continuous and all ambient null sets are initially measurable. -/
theorem stronglyAdapted_min_stop_of_ae_continuous
    [MetrizableSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (x : E) (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0))) :
    StronglyAdapted ℱ (fun t ω => X (min t (ρ ω)) ω) := by
  obtain ⟨Y,hYa,hYc,hYX⟩ :=
    exists_everywhereContinuous_adapted_version (fun N _ => hNull N) hXa hXc x
  have hYstop : StronglyAdapted ℱ (fun t ω => Y (min t (ρ ω)) ω) := by
    have he : stoppedProcess Y (fun ω => (ρ ω : WithTop ℝ≥0)) =
        (fun t ω => Y (min t (ρ ω)) ω) := by
      funext t ω
      change Y (min (t : WithTop ℝ≥0) (ρ ω : WithTop ℝ≥0)).untopA ω = _
      rw [← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
    rw [← he]
    exact hYa.stoppedProcess hYc hρ
  obtain ⟨G,hG,hfull,hGc⟩ := exists_measurable_full_set hYX
  have hG₀ : MeasurableSet[ℱ 0] G := by
    have hGc₀ : MeasurableSet[ℱ 0] Gᶜ := hNull _ (ae_iff.mp hfull)
    simpa only [compl_compl] using hGc₀.compl
  intro t
  apply Measurable.stronglyMeasurable
  intro s hs
  have hSplit : (fun ω => X (min t (ρ ω)) ω) ⁻¹' s =
      ((fun ω => Y (min t (ρ ω)) ω) ⁻¹' s ∩ G) ∪
        ((fun ω => X (min t (ρ ω)) ω) ⁻¹' s ∩ Gᶜ) := by
    ext ω
    by_cases hω : ω ∈ G
    · simp [hω,hGc ω hω]
    · simp [hω]
  rw [hSplit]
  exact ((hYstop t).measurable hs).inter (ℱ.mono zero_le _ hG₀) |>.union
    (ℱ.mono zero_le _ (hNull _ (measure_mono_null inter_subset_right (ae_iff.mp hfull))))

end InterlacingDiffusions.Stochastic
