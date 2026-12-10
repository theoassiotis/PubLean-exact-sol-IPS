module

public import LaguerreEvolution.Internal.CountableStoppingApproximation

/-! Optional stopping of continuous true martingales in the original filtration.
The stopped process must be strongly adapted; actual strong progressive
measurability supplies that condition without completing the filtration. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InfiniteDyson

open LaguerreGeneral.Internal

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The countable-range bounded sampling input, in a complete real normed space. -/
theorem bounded_countable_stopped_uniformIntegrable_normed
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → E) (hM : Martingale M F P)
    (τ : ℕ → Ω → WithTop ℝ≥0) (hτ : ∀ k, IsStoppingTime F (τ k))
    (T : ℝ≥0) (hT : ∀ k ω, τ k ω ≤ T)
    (hcount : ∀ k, (Set.range (τ k)).Countable) :
    UniformIntegrable (fun k => stoppedValue M (τ k)) 1 P := by
  let A := fun k => (hτ k).measurableSpace
  let W := fun k => P[M T | A k]
  let V := fun k => P[(fun ω => ‖M T ω‖) | A k]
  have hu : UniformIntegrable V 1 P := (hM.integrable T).norm.uniformIntegrable_condExp
    (fun k => (hτ k).measurableSpace_le_of_le (hT k))
  have hWm (k) : AEStronglyMeasurable (W k) P :=
    (stronglyMeasurable_condExp.mono ((hτ k).measurableSpace_le_of_le (hT k))).aestronglyMeasurable
  have hdom (k) : (fun ω => ‖W k ω‖) ≤ᵐ[P] V k := norm_condExp_le (M T)
  have hUI : UniformIntegrable W 1 P := by
    refine ⟨unifIntegrable_iff.mpr ?_, ?_⟩
    · intro ε hε
      obtain ⟨δ, hδ, hd⟩ := unifIntegrable_iff.mp hu.1 ε hε
      refine ⟨δ, hδ, fun k s hs => ?_⟩
      exact (eLpNorm_mono_ae_real (hWm k).restrict
        (ae_restrict_of_ae (hdom k))).trans (hd k s hs)
    · obtain ⟨C, hC⟩ := hu.2
      exact ⟨C, fun k => (eLpNorm_mono_ae_real (hWm k) (hdom k)).trans (hC k)⟩
  exact hUI.ae_eq fun k =>
    (hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (hτ k) (hT k) (hcount k)).symm

/-- Bounded countable stopping values converge in L¹ whenever they converge a.s. -/
theorem bounded_countable_stopped_L1_normed
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → E) (hM : Martingale M F P)
    (τ : ℕ → Ω → WithTop ℝ≥0) (hτ : ∀ k, IsStoppingTime F (τ k))
    (T : ℝ≥0) (hT : ∀ k ω, τ k ω ≤ T)
    (hcount : ∀ k, (Set.range (τ k)).Countable) (Z : Ω → E)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => stoppedValue M (τ k) ω) atTop (𝓝 (Z ω))) :
    Integrable Z P ∧
      Tendsto (fun k => eLpNorm (stoppedValue M (τ k) - Z) 1 P) atTop (𝓝 0) := by
  have hu := bounded_countable_stopped_uniformIntegrable_normed F M hM τ hτ T hT hcount
  have hz := hu.integrable_of_ae_tendsto hlim
  refine ⟨hz, ?_⟩
  exact tendsto_Lp_finite_of_tendsto_ae (by norm_num : (1 : ℝ≥0∞) ≤ 1)
    (by norm_num : (1 : ℝ≥0∞) ≠ ∞) (fun k => hu.aestronglyMeasurable k)
    (memLp_one_iff_integrable.mpr hz) hu.1 hlim

/-- A bounded stopping time is the a.s. and L¹ limit of its upward grid samples. -/
theorem continuous_martingale_bounded_stopping_L1_normed
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → E) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (ρ : Ω → ℝ≥0)
    (hρ : IsStoppingTime F (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T) :
    Integrable (fun ω => M (ρ ω) ω) P ∧
      Tendsto (fun k => eLpNorm
        ((fun ω => M (upwardTimeGrid k (ρ ω)) ω) - (fun ω => M (ρ ω) ω)) 1 P)
        atTop (𝓝 0) := by
  let τ := fun k ω => (upwardTimeGrid k (ρ ω) : WithTop ℝ≥0)
  have hτ (k) : IsStoppingTime F (τ k) := upwardTimeGrid_isStoppingTime F ρ hρ k
  have hcount (k) : (Set.range (τ k)).Countable := by
    apply (Set.countable_range (fun j : ℕ =>
      (((j : ℝ≥0) / ((k : ℝ≥0) + 1)) : WithTop ℝ≥0))).mono
    rintro x ⟨ω, rfl⟩
    exact ⟨Nat.ceil (((k : ℝ≥0) + 1) * ρ ω), rfl⟩
  have hτT (k ω) : τ k ω ≤ T + 1 := by
    apply WithTop.coe_le_coe.mpr
    calc
      _ ≤ ρ ω + 1 / ((k : ℝ≥0) + 1) := (upwardTimeGrid_bounds k (ρ ω)).2
      _ ≤ T + 1 := add_le_add (hT ω) ((div_le_one (by positivity)).mpr
        (le_add_of_nonneg_left (by positivity)))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun k => stoppedValue M (τ k) ω) atTop
      (𝓝 (M (ρ ω) ω)) := by
    filter_upwards [hc] with ω hω
    exact (hω.tendsto (ρ ω)).comp (by
      simpa only [τ, stoppedValue, WithTop.untopA_eq_untop WithTop.coe_ne_top,
        WithTop.untop_coe] using upwardTimeGrid_tendsto (ρ ω))
  obtain ⟨hi, hl⟩ := bounded_countable_stopped_L1_normed F M hM τ hτ (T + 1)
    hτT hcount (fun ω => M (ρ ω) ω) hlim
  have hfn (k) : stoppedValue M (τ k) = fun ω => M (upwardTimeGrid k (ρ ω)) ω := by
    funext ω
    change M ((upwardTimeGrid k (ρ ω) : WithTop ℝ≥0).untopA) ω = _
    simp only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  refine ⟨hi, ?_⟩
  simpa only [hfn] using hl

/-- Bounded optional sampling on every event of the stopping-time sigma-algebra.
No continuity property of the filtration is assumed. -/
theorem continuous_martingale_bounded_stopped_setIntegral
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → E) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (T : ℝ≥0) (hT : ∀ ω, τ ω ≤ T) :
    Integrable (stoppedValue M τ) P ∧
      ∀ A, MeasurableSet[hτ.measurableSpace] A →
        (∫ ω in A, stoppedValue M τ ω ∂P) = ∫ ω in A, M (T + 1) ω ∂P := by
  let ρ := fun ω => (τ ω).untopA
  have heq : (fun ω => (ρ ω : WithTop ℝ≥0)) = τ := by
    funext ω
    have hn := ne_top_of_le_ne_top WithTop.coe_ne_top (hT ω)
    change ((τ ω).untopA : WithTop ℝ≥0) = τ ω
    rw [WithTop.untopA_eq_untop hn]
    exact WithTop.coe_untop _ _
  have hρ : IsStoppingTime F (fun ω => (ρ ω : WithTop ℝ≥0)) := heq ▸ hτ
  obtain ⟨hi, hl⟩ := continuous_martingale_bounded_stopping_L1_normed F M hM hc ρ hρ T
    (fun ω => WithTop.untopA_le (hT ω))
  refine ⟨hi, ?_⟩
  intro A hA
  let σ := fun k ω => (upwardTimeGrid k (ρ ω) : WithTop ℝ≥0)
  have hσ (k) : IsStoppingTime F (σ k) := upwardTimeGrid_isStoppingTime F ρ hρ k
  have hcount (k) : (Set.range (σ k)).Countable := by
    apply (Set.countable_range (fun j : ℕ =>
      (((j : ℝ≥0) / ((k : ℝ≥0) + 1)) : WithTop ℝ≥0))).mono
    rintro x ⟨ω, rfl⟩
    exact ⟨Nat.ceil (((k : ℝ≥0) + 1) * ρ ω), rfl⟩
  have hσT (k ω) : σ k ω ≤ T + 1 := by
    apply WithTop.coe_le_coe.mpr
    calc
      _ ≤ ρ ω + 1 / ((k : ℝ≥0) + 1) := (upwardTimeGrid_bounds k (ρ ω)).2
      _ ≤ T + 1 := add_le_add (WithTop.untopA_le (hT ω))
        ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity)))
  have hτle (k) : τ ≤ σ k := by
    intro ω
    rw [← congrFun heq ω]
    exact WithTop.coe_le_coe.mpr (upwardTimeGrid_bounds k (ρ ω)).1
  have he (k) : (∫ ω in A, M (upwardTimeGrid k (ρ ω)) ω ∂P) =
      ∫ ω in A, M (T + 1) ω ∂P := by
    have hAk : MeasurableSet[(hσ k).measurableSpace] A :=
      hτ.measurableSpace_mono (hσ k) (hτle k) A hA
    have hei := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (hσ k) (hσT k) (hcount k)
    calc
      _ = ∫ ω in A, stoppedValue M (σ k) ω ∂P := by rfl
      _ = ∫ ω in A, P[M (T + 1) | (hσ k).measurableSpace] ω ∂P :=
        integral_congr_ae (ae_restrict_of_ae hei)
      _ = _ := setIntegral_condExp ((hσ k).measurableSpace_le_of_le (hσT k))
        (hM.integrable (T + 1)) hAk
  have hgi (k) : Integrable (fun ω => M (upwardTimeGrid k (ρ ω)) ω) P := by
    have hei := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (hσ k) (hσT k) (hcount k)
    exact integrable_condExp.congr hei.symm
  have hconv := tendsto_setIntegral_of_L1' (fun ω => M (ρ ω) ω)
    (Eventually.of_forall hgi) hl A
  simp_rw [he] at hconv
  exact (tendsto_nhds_unique tendsto_const_nhds hconv).symm

/-- Bounded optional sampling in set-integral form for two arbitrary stopping times. -/
theorem continuous_martingale_bounded_sampling_setIntegral
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → E) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (σ τ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime F σ) (hτ : IsStoppingTime F τ)
    (hστ : σ ≤ τ) (T : ℝ≥0) (hT : ∀ ω, τ ω ≤ T)
    (A : Set Ω) (hA : MeasurableSet[hσ.measurableSpace] A) :
    (∫ ω in A, stoppedValue M σ ω ∂P) = ∫ ω in A, stoppedValue M τ ω ∂P := by
  have hs := (continuous_martingale_bounded_stopped_setIntegral F M hM hc σ hσ T
    (fun ω => (hστ ω).trans (hT ω))).2 A hA
  have ht := (continuous_martingale_bounded_stopped_setIntegral F M hM hc τ hτ T hT).2
    A (hσ.measurableSpace_mono hτ hστ A hA)
  exact hs.trans ht.symm

/-- A continuous true martingale stopped at an arbitrary stopping time remains a
true martingale, provided its stopped process is actually strongly adapted to the
original filtration. No usual conditions on that filtration are imposed. -/
theorem continuous_martingale_stoppedProcess_of_stronglyAdapted
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → E) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (hadp : StronglyAdapted F (stoppedProcess M τ)) :
    Martingale (stoppedProcess M τ) F P := by
  have hi (t : ℝ≥0) : Integrable (stoppedProcess M τ t) P :=
    (continuous_martingale_bounded_stopped_setIntegral F M hM hc
      (fun ω => min (t : WithTop ℝ≥0) (τ ω))
      ((isStoppingTime_const F t).min hτ) t (fun _ => min_le_left _ _)).1
  refine ⟨hadp, fun s t hst => ?_⟩
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (hadp s).aestronglyMeasurable
  intro A hA _
  let C := A ∩ {ω | (s : WithTop ℝ≥0) ≤ τ ω}
  have hconst := isStoppingTime_const F s
  have hAc : MeasurableSet[hconst.measurableSpace] A := by
    rwa [IsStoppingTime.measurableSpace_const]
  have hC : MeasurableSet[(hconst.min hτ).measurableSpace] C :=
    hconst.measurableSet_inter_le hτ A hAc
  have hCglobal : MeasurableSet C := (hconst.min hτ).measurableSpace_le C hC
  have hAglobal : MeasurableSet A := F.le s A hA
  have hsample : (∫ ω in C, stoppedProcess M τ s ω ∂P) =
      ∫ ω in C, stoppedProcess M τ t ω ∂P := by
    exact continuous_martingale_bounded_sampling_setIntegral F M hM hc
      (fun ω => min (s : WithTop ℝ≥0) (τ ω))
      (fun ω => min (t : WithTop ℝ≥0) (τ ω))
      (hconst.min hτ) ((isStoppingTime_const F t).min hτ)
      (fun _ => min_le_min (WithTop.coe_le_coe.mpr hst) le_rfl)
      t (fun _ => min_le_left _ _) C hC
  have hdiff : (∫ ω in A \ C, stoppedProcess M τ s ω ∂P) =
      ∫ ω in A \ C, stoppedProcess M τ t ω ∂P := by
    apply setIntegral_congr_fun (hAglobal.diff hCglobal)
    intro ω hω
    have htau : τ ω ≤ (s : WithTop ℝ≥0) := by
      apply le_of_lt
      apply lt_of_not_ge
      intro hsτ
      exact hω.2 ⟨hω.1, hsτ⟩
    rw [stoppedProcess_eq_of_ge htau,
      stoppedProcess_eq_of_ge (htau.trans (WithTop.coe_le_coe.mpr hst))]
  rw [setIntegral_sdiff hCglobal (hi s).integrableOn (show C ⊆ A from inter_subset_left),
    setIntegral_sdiff hCglobal (hi t).integrableOn (show C ⊆ A from inter_subset_left),
    hsample] at hdiff
  exact sub_left_inj.mp hdiff

/-- Strong progressive measurability supplies the stopped adaptation needed for
continuous-time optional stopping in the same filtration. -/
theorem continuous_martingale_stoppedProcess
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → E) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hprog : IsStronglyProgressive F M)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    Martingale (stoppedProcess M τ) F P :=
  continuous_martingale_stoppedProcess_of_stronglyAdapted F M hM hc τ hτ
    (hprog.stronglyAdapted_stoppedProcess hτ)

end InfiniteDyson
