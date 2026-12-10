module

public import InterlacingDiffusions.Stochastic.StoppedCanonicalLocalIto
public import LaguerreEvolution.Internal.ClosedExitStoppingApproximation

/-! Conditional increment identities for continuous stopped martingales and
the actual canonical local Itô integral. The raw exit is evaluated by the
existing countable-grid approximation in the original filtration. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Approximating bounded stopping times at or after a deterministic time
preserve the corresponding conditional mean in the continuous limit. -/
theorem continuous_martingale_setIntegral_of_countable_time_limit
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hm : Martingale M ℱ P)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun r => M r ω))
    (s T : ℝ≥0) (hst : s ≤ T)
    (τ : ℕ → Ω → WithTop ℝ≥0) (hτ : ∀ n, IsStoppingTime ℱ (τ n))
    (hLo : ∀ n ω, (s : WithTop ℝ≥0) ≤ τ n ω) (hHi : ∀ n ω, τ n ω ≤ T)
    (hCount : ∀ n, (Set.range (τ n)).Countable)
    (ρ : Ω → ℝ≥0)
    (hConv : ∀ᵐ ω ∂P, Tendsto (fun n => (τ n ω).untopA) atTop (𝓝 (ρ ω)))
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    Integrable (fun ω => M (ρ ω) ω) P ∧
      (∫ ω in A, M (ρ ω) ω ∂P) = ∫ ω in A, M s ω ∂P := by
  obtain ⟨hI,hL1,_⟩ := continuous_martingale_bounded_time_limit ℱ M hm hMc τ hτ T hHi hCount ρ hConv
  have hIn (n : ℕ) := bounded_countable_stopped_integrable ℱ M hm (τ n) (hτ n) T (hHi n) (hCount n)
  have hLimit := tendsto_setIntegral_of_L1' (fun ω => M (ρ ω) ω)
    (Eventually.of_forall hIn) hL1 A
  have hEq (n : ℕ) :
      (∫ ω in A, stoppedValue M (τ n) ω ∂P) = ∫ ω in A, M s ω ∂P := by
    have hcond := hm.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hτ n) (hHi n) (hCount n)
    calc
      _ = ∫ ω in A, P[M T | (hτ n).measurableSpace] ω ∂P :=
        integral_congr_ae (ae_restrict_of_ae hcond)
      _ = ∫ ω in A, M T ω ∂P :=
        setIntegral_condExp ((hτ n).measurableSpace_le_of_le (hHi n)) (hm.integrable T)
          ((hτ n).le_measurableSpace_of_const_le (hLo n) _ hA)
      _ = ∫ ω in A, P[M T | ℱ s] ω ∂P := (setIntegral_condExp (ℱ.le s) (hm.integrable T) hA).symm
      _ = _ := integral_congr_ae (ae_restrict_of_ae (hm.condExp_ae_eq hst))
  simp_rw [hEq] at hLimit
  exact ⟨hI,(tendsto_nhds_unique tendsto_const_nhds hLimit).symm⟩

/-- An elementary identity for the stopped increment. Its right side starts
at the fixed past time; if the cutoff has already happened both sides vanish. -/
private theorem stopped_increment_eq_after_max {M : ℝ≥0 → ℝ} {s t ρ : ℝ≥0}
    (hst : s ≤ t) :
    M (min t ρ)-M (min s ρ) = M (max s (min t ρ))-M s := by
  by_cases hρ : ρ ≤ s
  · rw [min_eq_right (hρ.trans hst),min_eq_right hρ,max_eq_left hρ,sub_self,sub_self]
  · have hsρ := (lt_of_not_ge hρ).le
    rw [min_eq_left hsρ,max_eq_right (le_min hst hsρ)]

/-- The actual raw closed-exit stopped martingale increment has zero
integral on every event measurable at the earlier time. This holds also
on paths already stopped at that time, where the increment is zero. -/
theorem continuous_martingale_closed_exit_prefix_setIntegral_increment_zero
    (ℱ : Filtration ℝ≥0 mΩ) (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun r => q r ω))
    (M : ℝ≥0 → Ω → ℝ) (hm : Martingale M ℱ P)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun r => M r ω))
    (T s t : ℝ≥0) (hst : s ≤ t)
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    let ρ (r : ℝ≥0) (ω : Ω) := min r (boundedClosedExitTime q T ω)
    Integrable (fun ω => M (ρ t ω) ω-M (ρ s ω) ω) P ∧
      (∫ ω in A, M (ρ t ω) ω-M (ρ s ω) ω ∂P) = 0 := by
  let ρ (r : ℝ≥0) (ω : Ω) := min r (boundedClosedExitTime q T ω)
  let σ (ω : Ω) := max s (ρ t ω)
  let τ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
    (max s (min t (prefixGridExitTime q T n ω)) : ℝ≥0)
  have hτ (n : ℕ) : IsStoppingTime ℱ (τ n) := by
    simpa only [τ,WithTop.coe_max,WithTop.coe_min] using
      (isStoppingTime_const ℱ s).max
        ((isStoppingTime_const ℱ t).min (prefixGridExitTime_isStoppingTime ℱ q hqa T n))
  have hCount (n : ℕ) : (Set.range (τ n)).Countable := by
    apply ((prefixGridExitTime_countable q T n).image
      (fun k => max (s : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) k))).mono
    rintro _ ⟨ω,rfl⟩
    exact ⟨_,mem_range_self ω,by simp [τ]⟩
  have hLo (n : ℕ) (ω : Ω) : (s : WithTop ℝ≥0) ≤ τ n ω :=
    WithTop.coe_le_coe.mpr (le_max_left _ _)
  have hHi (n : ℕ) (ω : Ω) : τ n ω ≤ (t : WithTop ℝ≥0) :=
    WithTop.coe_le_coe.mpr (max_le hst (min_le_left _ _))
  have hConv : ∀ᵐ ω ∂P, Tendsto (fun n => (τ n ω).untopA) atTop (𝓝 (σ ω)) := by
    filter_upwards [hqc] with ω hω
    simpa only [τ,σ,ρ,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using
      (tendsto_const_nhds.max (tendsto_const_nhds.min (prefixGridExitTime_tendsto q T ω hω)))
  obtain ⟨hIs,hEs⟩ := continuous_martingale_setIntegral_of_countable_time_limit
    ℱ M hm hMc s t hst τ hτ hLo hHi hCount σ hConv A hA
  have hEq (ω : Ω) : M (ρ t ω) ω - M (ρ s ω) ω = M (σ ω) ω - M s ω :=
    stopped_increment_eq_after_max (M := fun r => M r ω) hst
  refine ⟨(hIs.sub (hm.integrable s)).congr (Eventually.of_forall fun ω => (hEq ω).symm),?_⟩
  rw [integral_congr_ae (Eventually.of_forall hEq),
    integral_sub hIs.integrableOn (hm.integrable s).integrableOn, hEs, sub_self]

variable {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)

/-- The actual local Itô integral has a zero conditional stopped increment
when its integrand is deterministically bounded on the later stopped
prefix. Agreement with a single clipped martingale holds for both times. -/
theorem continuousLocalIto_closed_exit_prefix_setIntegral_increment_zero
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun r => K r ω))
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun r => q r ω))
    (T s t : ℝ≥0) (hst : s ≤ t) (C : ℝ≥0)
    (hBound : ∀ᵐ ω ∂P, ∀ r ≤ min t (boundedClosedExitTime q T ω), ‖K r ω‖ ≤ (C : ℝ))
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    let ρ (r : ℝ≥0) (ω : Ω) := min r (boundedClosedExitTime q T ω)
    let J := continuousLocalIto hB ℱ hBa hind K hKa hKc
    Integrable (fun ω => J (ρ t ω) ω-J (ρ s ω) ω) P ∧
      (∫ ω in A, J (ρ t ω) ω-J (ρ s ω) ω ∂P) = 0 := by
  let ρ (r : ℝ≥0) (ω : Ω) := min r (boundedClosedExitTime q T ω)
  let J := continuousLocalIto hB ℱ hBa hind K hKa hKc
  obtain ⟨_,_,G,hG,hAgree⟩ := continuousLocalIto_spec hB ℱ hBa hind K hKa hKc
  let n : ℕ := ⌈(C : ℝ)⌉₊
  have hEq : (fun ω => J (ρ t ω) ω-J (ρ s ω) ω) =ᵐ[P]
      (fun ω => G n (ρ t ω) ω-G n (ρ s ω) ω) := by
    filter_upwards [hBound,hAgree] with ω hB hJ
    have h : ∀ r ≤ ρ t ω, J r ω = G n r ω :=
      hJ (ρ t ω) n (fun r hr => (hB r hr).trans (Nat.le_ceil (C : ℝ)))
    rw [h (ρ t ω) le_rfl,h (ρ s ω) (min_le_min hst le_rfl)]
  have h := continuous_martingale_closed_exit_prefix_setIntegral_increment_zero ℱ q hqa hqc
    (G n) (hG n).2.1 (hG n).2.2.1 T s t hst A hA
  exact ⟨h.1.congr hEq.symm,(integral_congr_ae (ae_restrict_of_ae hEq)).trans h.2⟩

end InterlacingDiffusions.Stochastic
