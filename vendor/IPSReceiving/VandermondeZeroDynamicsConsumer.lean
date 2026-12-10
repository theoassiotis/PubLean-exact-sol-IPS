import VandermondeOccupationCutsConsumer
import ContinuousStoppedMartingaleConsumer
import ExactSolIPS.UniformLocalization

open Filter MeasureTheory ProbabilityTheory Set
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoTimeShift
open scoped ENNReal NNReal Topology

noncomputable section

namespace ExactSolIPS

theorem vandermonde_stoppedProcess_continuous_at_sample
    {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) {ω : Ω}
    (hZ : Continuous (fun t => Z t ω)) :
    Continuous (fun t => stoppedProcess Z τ t ω) := by
  rcases eq_or_ne (τ ω) ⊤ with hTop | hFin
  · have he : (fun t => stoppedProcess Z τ t ω) = fun t => Z t ω := by
      funext t
      exact stoppedProcess_eq_of_le (by rw [hTop]; exact le_top)
    rwa [he]
  · let d := (τ ω).untop hFin
    have hd : (d : WithTop ℝ≥0) = τ ω := WithTop.coe_untop _ hFin
    have he : (fun t => stoppedProcess Z τ t ω) = fun t => Z (min t d) ω := by
      funext t
      simp only [stoppedProcess,← hd,← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    rw [he]
    exact hZ.comp (continuous_id.min continuous_const)

/-- A bounded stop of a continuous local martingale is a true martingale. -/
theorem isLocalMartingale_stopped_martingale_of_bounded
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsLocalMartingale μ F Z) (hZa : StronglyAdapted F Z)
    (hZc : ∀ ω, Continuous (fun t => Z t ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (B : ℝ≥0) (hBound : ∀ ω t, ‖stoppedProcess Z τ t ω‖ ≤ (B : ℝ)) :
    Martingale (stoppedProcess Z τ) F μ := by
  obtain ⟨σ,hσ,hEx,hM⟩ := hZ
  have hDouble (n : ℕ) : Martingale (stoppedProcess (stoppedProcess Z τ) (σ n)) F μ := by
    have h := ExactSolIPS.Martingale.stoppedProcess_of_continuous_paths (hM n)
      (fun ω => vandermonde_stoppedProcess_continuous_at_sample Z (σ n) (hZc ω)) hτ
    rw [stoppedProcess_stoppedProcess']
    rw [stoppedProcess_stoppedProcess'] at h
    simpa only [min_comm] using h
  apply martingale_of_exhausted_stops_uniform_L2 F _ (hZa.stoppedProcess hZc hτ) σ hEx hDouble
  intro t
  refine ⟨B,fun n => ?_⟩
  have hl := eLpNorm_le_of_ae_nnnorm_bound (p := 2)
    ((hDouble n).integrable t).aestronglyMeasurable (C := B) (Eventually.of_forall fun ω => by
      exact_mod_cast hBound ω ((min (t : WithTop ℝ≥0) (σ n ω)).untopA))
  simpa using hl

private theorem stoppedProcess_at_finite_clock
    {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess Z (fun ω => (τ ω : WithTop ℝ≥0)) t ω = Z (min t (τ ω)) ω := by
  simp only [stoppedProcess,← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

theorem vandermonde_finite_clock_sub_isStoppingTime
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (s : ℝ≥0) :
    IsStoppingTime (shiftedFiltration F s) (fun ω => ((τ ω-s : ℝ≥0) : WithTop ℝ≥0)) := by
  intro t
  have he : {ω : Ω | (((τ ω-s : ℝ≥0)) : WithTop ℝ≥0) ≤ t} =
      {ω : Ω | (τ ω : WithTop ℝ≥0) ≤ (s+t : ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_le_coe, tsub_le_iff_right, add_comm]
  rw [he]
  exact hτ (s+t)

private theorem stopped_shift_difference_eq
    {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (s t : ℝ≥0) (ω : Ω) :
    stoppedProcess (fun u ξ => Z (s+u) ξ - Z s ξ)
        (fun ξ => ((τ ξ-s : ℝ≥0) : WithTop ℝ≥0)) t ω =
      stoppedProcess Z (fun ξ => (τ ξ : WithTop ℝ≥0)) (s+t) ω -
        stoppedProcess Z (fun ξ => (τ ξ : WithTop ℝ≥0)) s ω := by
  simp only [stoppedProcess_at_finite_clock]
  by_cases h : s ≤ τ ω
  · rw [min_eq_left h,add_min,add_tsub_cancel_of_le h]
  · have hts : τ ω ≤ s := le_of_not_ge h
    have hm : min t 0 = 0 := min_eq_right bot_le
    rw [tsub_eq_zero_of_le hts,hm,add_zero,min_eq_right hts,
      min_eq_right (hts.trans (le_add_of_nonneg_right bot_le)),sub_self,sub_self]

/-- The centered shifted local martingale, stopped before the translated
finite clock, is true when the original stopped trajectory is bounded. -/
theorem stoppedProcess_centered_shift_martingale_of_local
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    (hZa : StronglyAdapted F Z) (hZc : ∀ ω, Continuous (fun t => Z t ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (B : ℝ≥0) (hBound : ∀ ω t, ‖Z (min t (τ ω)) ω‖ ≤ (B : ℝ)) (s : ℝ≥0)
    (hLoc : IsLocalMartingale μ (shiftedFiltration F s) (fun t ω => Z (s+t) ω - Z s ω)) :
    Martingale (fun t ω =>
      stoppedProcess Z (fun ξ => (τ ξ : WithTop ℝ≥0)) (s+t) ω -
      stoppedProcess Z (fun ξ => (τ ξ : WithTop ℝ≥0)) s ω) (shiftedFiltration F s) μ := by
  have hShiftA : StronglyAdapted (shiftedFiltration F s) (fun t ω => Z (s+t) ω - Z s ω) :=
    fun t => (hZa (s+t)).sub ((hZa s).mono (F.mono (le_add_of_nonneg_right bot_le)))
  have hShiftC (ω : Ω) : Continuous (fun t => Z (s+t) ω - Z s ω) :=
    ((hZc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hM := isLocalMartingale_stopped_martingale_of_bounded hLoc hShiftA hShiftC
    (vandermonde_finite_clock_sub_isStoppingTime hτ s) (B+B) fun ω t => by
      rw [stopped_shift_difference_eq,stoppedProcess_at_finite_clock,stoppedProcess_at_finite_clock]
      exact (norm_sub_le _ _).trans (add_le_add (hBound ω _) (hBound ω _))
  exact (show (stoppedProcess (fun t ω => Z (s+t) ω - Z s ω)
      (fun ω => ((τ ω-s : ℝ≥0) : WithTop ℝ≥0))) = _ from
      funext fun t => funext fun ω => stopped_shift_difference_eq Z τ s t ω) ▸ hM

private theorem positiveTimeMartingale_setIntegral_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hShift : ∀ s > 0, Martingale (fun t ω => W (s+t) ω - W s ω) (shiftedFiltration F s) μ)
    (hInt : ∀ t, Integrable (W t) μ)
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[F s] A) :
    (∫ ω in A, W t ω ∂μ) = ∫ ω in A, W s ω ∂μ := by
  have hA' : MeasurableSet[(shiftedFiltration F s) 0] A := by
    change MeasurableSet[F (s+0)] A
    rwa [add_zero]
  have h := (hShift s hs).setIntegral_eq (show (0 : ℝ≥0) ≤ t-s from bot_le) hA'
  simp only [add_zero,sub_self,integral_zero,add_tsub_cancel_of_le hst] at h
  rw [integral_sub (hInt _).integrableOn (hInt _).integrableOn] at h
  exact sub_eq_zero.mp h.symm

/-- For a uniformly bounded continuous process, the centered martingale
identities at every positive deterministic time imply the time-zero
martingale identity in the original filtration. -/
theorem martingale_of_bounded_positive_shifts
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hWa : StronglyAdapted F W)
    (hWc : ∀ᵐ ω ∂μ, Continuous (fun t => W t ω))
    (B : ℝ≥0) (hB : ∀ t, ∀ᵐ ω ∂μ, ‖W t ω‖ ≤ (B : ℝ))
    (hShift : ∀ s > 0, Martingale (fun t ω => W (s+t) ω - W s ω) (shiftedFiltration F s) μ) :
    Martingale W F μ := by
  have hWI (t : ℝ≥0) : Integrable (W t) μ :=
    (integrable_const (B : ℝ)).mono' ((hWa t).mono (F.le t)).aestronglyMeasurable (hB t)
  refine ⟨hWa,fun s t hst => Filter.EventuallyEq.symm ?_⟩
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hWI t)
    (fun _ _ _ => (hWI s).integrableOn) ?_ (hWa s).aestronglyMeasurable
  intro A hA _
  by_cases hs : 0 < s
  · exact (positiveTimeMartingale_setIntegral_eq hShift hWI hs hst hA).symm
  have hs0 : s = 0 := le_antisymm (le_of_not_gt hs) bot_le
  subst s
  rcases eq_or_lt_of_le hst with rfl | ht
  · rfl
  let d (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd₀ (n : ℕ) : 0 < d n := by unfold d; positivity
  have hL2 (n : ℕ) : eLpNorm (W (d n)) 2 μ ≤ B := by
    simpa using eLpNorm_le_of_ae_nnnorm_bound (p := 2) ((hWI (d n)).aestronglyMeasurable)
      (C := B) ((hB (d n)).mono fun _ h => by exact_mod_cast h)
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => W (d n) ω) atTop (𝓝 (W 0 ω)) :=
    hWc.mono fun _ h => (h.continuousAt : ContinuousAt (fun t => W t _) 0).tendsto.comp hd
  obtain ⟨_,hLim⟩ := integrable_and_tendsto_setIntegral_of_uniform_L2
    (fun n => (hWI (d n)).aestronglyMeasurable) B hL2 hlim
  refine tendsto_nhds_unique (hLim A) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hd (eventually_lt_nhds ht)] with n hn
  exact positiveTimeMartingale_setIntegral_eq hShift hWI (hd₀ n) hn.le
    (F.mono bot_le _ hA)

/-- The amplitude localization uses continuous real residuals rather than
a positive initial gap. -/
def vandermondeResidualClock {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ)
    (n : ℕ) : Ω → ℝ≥0 :=
  boundedClosedExitTime (fun t ω => (n : ℝ) + 1 - ‖Z t ω‖) ((n : ℝ≥0)+1)

private theorem vandermondeResidualClock_mono {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Monotone (fun n => vandermondeResidualClock Z n ω) := by
  intro m n hmn
  have hℝ : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hNN : (m : ℝ≥0) + 1 ≤ (n : ℝ≥0) + 1 := add_le_add (by exact_mod_cast hmn) le_rfl
  unfold vandermondeResidualClock boundedClosedExitTime
  apply le_csInf ⟨(n : ℝ≥0)+1,Or.inr (mem_singleton _)⟩
  intro t ht
  rcases ht with ht | ht
  · by_cases hs : t ≤ (m : ℝ≥0)+1
    · apply csInf_le ⟨0,fun _ _ => bot_le⟩
      exact Or.inl ⟨hs,by linarith [ht.2]⟩
    · exact (boundedClosedExitTime_le (fun t ω => (m : ℝ)+1-‖Z t ω‖) _ _).trans (le_of_not_ge hs)
  · exact (boundedClosedExitTime_le (fun t ω => (m : ℝ)+1-‖Z t ω‖) _ _).trans
      (hNN.trans_eq (mem_singleton_iff.mp ht).symm)

private theorem vandermondeResidualClock_exhausts {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ)
    {ω : Ω} (hZ : Continuous (fun t => Z t ω)) (t : ℝ≥0) :
    ∃ n : ℕ, t < vandermondeResidualClock Z n ω := by
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_bound_of_continuousOn hZ.continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt (max B (t:ℝ))
  have hnBound : t < ((n : ℝ≥0)+1) := by
    exact_mod_cast (lt_of_le_of_lt (le_max_right B (t:ℝ)) hn).trans
      (lt_add_of_pos_right (n:ℝ) zero_lt_one)
  refine ⟨n,lt_of_not_ge fun ht => ?_⟩
  have hTouch := boundedClosedExitTime_touch (fun u ξ => (n : ℝ)+1-‖Z u ξ‖) ((n : ℝ≥0)+1) ω
    (continuous_const.sub hZ.norm) (ht.trans_lt hnBound)
  have hCap := hB _ ⟨bot_le,ht⟩
  change (n : ℝ) + 1 - ‖Z (vandermondeResidualClock Z n ω) ω‖ ≤ 0 at hTouch
  linarith [show B < (n : ℝ) from (le_max_left B (t:ℝ)).trans_lt hn]

/-- A continuous adapted residual started at zero is a local martingale
from time zero once every positive centered shift is a local martingale.
There is no uniform integrability hypothesis at the unlocalized start. -/
theorem isLocalMartingale_of_continuous_positive_shifts
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    (hZa : StronglyAdapted F Z) (hZc : ∀ ω, Continuous (fun t => Z t ω))
    (hZ₀ : ∀ ω, Z 0 ω = 0)
    (hLocal : ∀ s > 0, IsLocalMartingale μ (shiftedFiltration F s)
      (fun t ω => Z (s+t) ω - Z s ω)) :
    IsLocalMartingale μ F Z := by
  let τ (n : ℕ) := vandermondeResidualClock Z n
  have hStop (n : ℕ) : IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0)) :=
    boundedClosedExitTime_isStoppingTime_of_continuous F _
      (fun t => stronglyMeasurable_const.sub (hZa t).norm)
      (fun ω => continuous_const.sub (hZc ω).norm) _
  refine ⟨fun n ω => (τ n ω : WithTop ℝ≥0),hStop,?_ ,?_⟩
  · exact Eventually.of_forall fun ω =>
      ⟨fun m n hmn => WithTop.coe_le_coe.mpr (vandermondeResidualClock_mono Z ω hmn),
        fun t => (vandermondeResidualClock_exhausts Z (hZc ω) t).imp fun _ => WithTop.coe_lt_coe.mpr⟩
  intro n
  let B : ℝ≥0 := (n : ℝ≥0)+1
  have hBd (ω : Ω) (t : ℝ≥0) : ‖Z (min t (τ n ω)) ω‖ ≤ (B : ℝ) := by
    have hInit : 0 ≤ (n : ℝ)+1-‖Z 0 ω‖ := by
      rw [hZ₀,norm_zero,sub_zero]
      positivity
    have h := closedExit_sensor_nonneg_through (fun t ω => (n : ℝ)+1-‖Z t ω‖) ((n : ℝ≥0)+1) ω
      (continuous_const.sub (hZc ω).norm) hInit
      (min t (τ n ω)) (min_le_right _ _)
    simpa only [B,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one] using sub_nonneg.mp h
  exact martingale_of_bounded_positive_shifts (hZa.stoppedProcess hZc (hStop n))
    (Eventually.of_forall fun ω => vandermonde_stoppedProcess_continuous_at_sample Z _ (hZc ω)) B
    (fun t => Eventually.of_forall fun ω => by simpa only [stoppedProcess_at_finite_clock] using hBd ω t)
    (fun s hs => stoppedProcess_centered_shift_martingale_of_local hZa hZc (hStop n) B hBd s
      (hLocal s hs))

#print axioms isLocalMartingale_stopped_martingale_of_bounded
#print axioms martingale_of_bounded_positive_shifts
#print axioms isLocalMartingale_of_continuous_positive_shifts

end ExactSolIPS
