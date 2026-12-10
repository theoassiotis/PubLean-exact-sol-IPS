import CanonicalLocalMartingaleConsumer
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Continuous local-martingale transport infrastructure. Boundedness upgrades
actual stopped local martingales to true martingales by dominated convergence. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

set_option maxHeartbeats 1000000 in
/-- A uniformly bounded adapted local martingale is a genuine martingale.
The localizers only need the increasing cofinality in the definition. -/
theorem IsLocalMartingale.martingale_of_uniform_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale μ F M) (hAdapt : StronglyAdapted F M)
    (C : ℝ) (hBound : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ C) : Martingale M F μ := by
  obtain ⟨τ,hτ,hCover,hLocal⟩ := hM
  have hInt (t : ℝ≥0) : Integrable (M t) μ :=
    (integrable_const C).mono' ((hAdapt t).mono (F.le t)).aestronglyMeasurable
      (hBound.mono fun _ h => h t)
  have hEventually (t : ℝ≥0) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, stoppedProcess M (τ n) t ω = M t ω := by
    filter_upwards [hCover] with ω h
    obtain ⟨k,hk⟩ := h.2 t
    filter_upwards [eventually_ge_atTop k] with n hn
    exact stoppedProcess_eq_of_le (hk.le.trans (h.1 hn))
  have hLimit (t : ℝ≥0) (A : Set Ω) :
      Tendsto (fun n => ∫ ω in A, stoppedProcess M (τ n) t ω ∂μ) atTop (𝓝 (∫ ω in A, M t ω ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun n => ((hLocal n).stronglyAdapted t |>.mono (F.le t)).aestronglyMeasurable.restrict)
      (Eventually.of_forall fun _ => (ae_restrict_of_ae hBound).mono fun _ h => h _)
      (integrable_const C)
    exact (ae_restrict_of_ae (hEventually t)).mono fun _ h =>
      tendsto_const_nhds.congr' (h.mono fun _ he => he.symm)
  refine ⟨hAdapt,fun s t hst => ?_⟩
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hInt t)
    (fun _ _ _ => (hInt s).integrableOn) ?_ (hAdapt s).aestronglyMeasurable
  intro A hA _
  have hs := hLimit s A
  have ht := hLimit t A
  have he (n : ℕ) : (∫ ω in A, stoppedProcess M (τ n) s ω ∂μ) =
      ∫ ω in A, stoppedProcess M (τ n) t ω ∂μ := (hLocal n).setIntegral_eq hst hA
  simp_rw [he] at hs
  exact tendsto_nhds_unique hs ht

/-- The continuous local martingale property survives arbitrary
stopping on its original complete-at-zero filtration. -/
theorem IsLocalMartingale.stoppedProcess_of_ae_continuous_paths
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale μ F M) (hc : ∀ᵐ ω ∂μ, Continuous (fun t => M t ω))
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ) :
    IsLocalMartingale μ F (stoppedProcess M σ) := by
  obtain ⟨τ,hτ,hCover,hLocal⟩ := hM
  refine ⟨τ,hτ,hCover,fun n => ?_⟩
  have hCont : ∀ᵐ ω ∂μ, Continuous (fun t => stoppedProcess M (τ n) t ω) := by
    filter_upwards [hc] with ω h
    cases he : τ n ω using WithTop.recTopCoe with
    | top =>
        simp only [stoppedProcess,he,min_eq_left le_top]
        change Continuous (fun t => M t ω)
        exact h
    | coe u =>
        simp only [stoppedProcess,he,← WithTop.coe_min]
        change Continuous (fun t => M (min t u) ω)
        exact h.comp (continuous_id.min continuous_const)
  have hm := ExactSolIPS.Martingale.stoppedProcess_of_ae_continuous_paths (hLocal n) hCont hNull hσ
  have heq : stoppedProcess (stoppedProcess M (τ n)) σ = stoppedProcess (stoppedProcess M σ) (τ n) := by
    rw [stoppedProcess_stoppedProcess',stoppedProcess_stoppedProcess']
    congr 1
    funext ω
    exact min_comm _ _
  rwa [heq] at hm

/-- Martingale transport through a measurable sample map, with the target
past pulled back into the original filtration. No injectivity is required. -/
theorem Martingale.of_measurable_map
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → Ξ) (hf : Measurable f)
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mΞ}
    (hPast : ∀ t, @Measurable Ω Ξ (F t) (G t) f)
    {M : ℝ≥0 → Ξ → ℝ} (hAdapt : StronglyAdapted G M)
    (hM : Martingale (fun t ω => M t (f ω)) F μ) :
    Martingale M G (μ.map f) := by
  have hInt (t : ℝ≥0) : Integrable (M t) (μ.map f) :=
    (integrable_map_measure ((hAdapt t).mono (G.le t)).aestronglyMeasurable hf.aemeasurable).2
      (hM.integrable t)
  refine ⟨hAdapt,fun s t hst => ?_⟩
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (G.le s) (hInt t)
    (fun _ _ _ => (hInt s).integrableOn) ?_ (hAdapt s).aestronglyMeasurable
  intro A hA _
  have hAm : MeasurableSet A := G.le s _ hA
  rw [setIntegral_map hAm ((hAdapt s).mono (G.le s)).aestronglyMeasurable hf.aemeasurable,
    setIntegral_map hAm ((hAdapt t).mono (G.le t)).aestronglyMeasurable hf.aemeasurable]
  exact hM.setIntegral_eq hst (hPast s hA)

set_option maxHeartbeats 1400000 in
/-- A continuous zero-start process is a local martingale under pushforward
whenever its pullback is one. The proof constructs target-filtration hitting
localizers and transports the resulting bounded true martingales. -/
theorem IsLocalMartingale.of_measurable_map_of_continuous
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (f : Ω → Ξ) (hf : Measurable f)
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mΞ}
    (hPast : ∀ t, @Measurable Ω Ξ (F t) (G t) f)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    {M : ℝ≥0 → Ξ → ℝ} (hAdapt : StronglyAdapted G M)
    (hc : ∀ ξ, Continuous (fun t => M t ξ)) (h0 : ∀ ξ, M 0 ξ = 0)
    (hM : IsLocalMartingale μ F (fun t ω => M t (f ω))) :
    IsLocalMartingale (μ.map f) G M := by
  let q (n : ℕ) (t : ℝ≥0) (ξ : Ξ) := (n+1:ℝ) - ‖M t ξ‖
  let τ (n : ℕ) (ξ : Ξ) := LaguerreGeneral.Internal.boundedClosedExitTime (q n) (n+1) ξ
  have hqc (n : ℕ) (ξ : Ξ) : Continuous (fun t => q n t ξ) := continuous_const.sub (hc ξ).norm
  have hStop (n : ℕ) : IsStoppingTime G (fun ξ => (τ n ξ : WithTop ℝ≥0)) :=
    InterlacingDiffusions.Stochastic.boundedClosedExitTime_isStoppingTime_of_continuous G (q n)
      (fun t => stronglyMeasurable_const.sub (hAdapt t).norm) (hqc n) (n+1)
  have hMono (ξ : Ξ) : Monotone (fun n => τ n ξ) := by
    intro i j hij
    have hq : ∀ t, q i t ξ ≤ q j t ξ := fun _ => sub_le_sub_right (by exact_mod_cast Nat.add_le_add_right hij 1) _
    exact (InterlacingDiffusions.Stochastic.yw_closed_exit_antitone_sensor (q i) (q j) (i+1) ξ hq).trans
      (LaguerreGeneral.Internal.boundedClosedExitTime_mono (q j) (i+1) (j+1) (by exact_mod_cast Nat.add_le_add_right hij 1) ξ)
  have hCover (ξ : Ξ) (T : ℝ≥0) : ∃ n, T < τ n ξ := by
    obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ≥0) T)).exists_bound_of_continuousOn
      ((hc ξ).norm).continuousOn
    obtain ⟨n,hn⟩ := exists_nat_gt (max D (T:ℝ))
    have hTn : T < (n+1:ℝ≥0) := by exact_mod_cast (lt_of_le_of_lt (le_max_right D (T:ℝ)) hn).trans (by norm_num : (n:ℝ)<n+1)
    refine ⟨n,?_⟩
    by_contra h
    have he := (InterlacingDiffusions.Stochastic.boundedClosedExitTime_le_iff_closedPrefixEvent_of_continuous
      (q n) (n+1) T hTn ξ (hqc n ξ)).mp (le_of_not_gt h)
    rw [LaguerreGeneral.Internal.closedPrefixEvent_iff (q n) T ξ (hqc n ξ)] at he
    obtain ⟨r,hr,hqr⟩ := he
    have hMr : ‖M r ξ‖ ≤ D := by simpa using hD r ⟨bot_le,hr⟩
    have hnD : D < (n:ℝ) := (le_max_left _ _).trans_lt hn
    dsimp only [q] at hqr
    linarith
  have hBound (n : ℕ) (ξ : Ξ) (t : ℝ≥0) :
      ‖stoppedProcess M (fun ξ => (τ n ξ : WithTop ℝ≥0)) t ξ‖ ≤ (n+1:ℝ) := by
    by_cases hτ : τ n ξ = 0
    · simp only [stoppedProcess,hτ,WithTop.coe_zero]
      rw [min_eq_right (show (0:WithTop ℝ≥0) ≤ t from WithTop.coe_le_coe.mpr bot_le)]
      change ‖M 0 ξ‖ ≤ (n+1:ℝ)
      rw [h0,norm_zero]
      positivity
    · have hPos : 0 < τ n ξ := pos_iff_ne_zero.mpr hτ
      have hm : MapsTo (fun t => q n t ξ) (Ico 0 (τ n ξ)) (Ici 0) := fun t ht =>
        (LaguerreGeneral.Internal.boundedClosedExitTime_before (q n) (n+1) ξ t ht.2).le
      have hq : 0 ≤ q n (min t (τ n ξ)) ξ := by
        apply hm.closure_left (hqc n ξ) isClosed_Ici
        rw [closure_Ico hPos.ne]
        exact ⟨bot_le,min_le_right _ _⟩
      change ‖M (min t (τ n ξ)) ξ‖ ≤ _
      exact sub_nonneg.mp hq
  refine ⟨fun n ξ => (τ n ξ : WithTop ℝ≥0),hStop,?_,fun n => ?_⟩
  · exact Eventually.of_forall fun ξ => ⟨fun i j hij => WithTop.coe_le_coe.mpr (hMono ξ hij),
      fun T => let ⟨n,hn⟩ := hCover ξ T; ⟨n,WithTop.coe_lt_coe.mpr hn⟩⟩
  have hSourceStop : IsStoppingTime F (fun ω => (τ n (f ω) : WithTop ℝ≥0)) := fun t =>
    hPast t (hStop n t)
  have hStoppedLocal := hM.stoppedProcess_of_ae_continuous_paths
    (Eventually.of_forall fun ω => hc (f ω)) hNull hSourceStop
  have hStoppedAdapt := hAdapt.stoppedProcess hc (hStop n)
  have hSourceAdapt : StronglyAdapted F (fun t ω => stoppedProcess M (fun ξ => (τ n ξ : WithTop ℝ≥0)) t (f ω)) :=
    fun t => (hStoppedAdapt t).comp_measurable (hPast t)
  have hStoppedMart := hStoppedLocal.martingale_of_uniform_bound hSourceAdapt (n+1)
    (Eventually.of_forall fun ω t => hBound n (f ω) t)
  exact Martingale.of_measurable_map f hf hPast hStoppedAdapt hStoppedMart

#print axioms IsLocalMartingale.of_measurable_map_of_continuous
#print axioms Martingale.of_measurable_map
#print axioms IsLocalMartingale.martingale_of_uniform_bound
#print axioms IsLocalMartingale.stoppedProcess_of_ae_continuous_paths

end ExactSolIPS
