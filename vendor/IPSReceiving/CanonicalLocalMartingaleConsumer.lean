import ExactSolIPS.Model
import ContinuousStoppedMartingaleConsumer
import MatrixBougerol.ContinuousPredictableL2
import MatrixBougerol.ContinuousLocalItoLocality
import MatrixBougerol.ContinuousLocalItoLinearity
import MatrixBougerol.ContinuousFiniteDriverItoProduct
import InterlacingDiffusions.Stochastic.ContinuousClosedExit
import InterlacingDiffusions.Stochastic.YamadaWatanabePrefix
import LaguerreEvolution.Internal.ClosedExitClockControl

/-! Actual canonical continuous Brownian integrals satisfy the receiving
stopped-martingale definition. A common amplitude exit localizes a finite sum. -/

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal MatrixBougerol.ContinuousPredictableL2
open MatrixBougerol.ContinuousLocalItoLocality
open scoped NNReal ENNReal Topology BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

set_option maxHeartbeats 1800000 in
/-- Finite sums of actual continuous canonical Brownian integrals are local
martingales with increasing bounded amplitude-exit stopping times. -/
theorem isLocalMartingale_sum_continuousLocalIto
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) μ)
    (F : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted F (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (F s) μ)
    (hNull : ∀ N : Set Ω, μ N = 0 → MeasurableSet[F 0] N)
    (K : ι → ℝ≥0 → Ω → ℝ) (hKa : ∀ i, StronglyAdapted F (K i))
    (hKc : ∀ i, ∀ᵐ ω ∂μ, Continuous (fun t => K i t ω)) :
    IsLocalMartingale μ F (fun t ω => ∑ i,
      continuousLocalIto (hB i) F (hBa i) (hind i) (K i) (hKa i) (hKc i) t ω) := by
  classical
  let good := {ω | ∀ i, Continuous (fun t => K i t ω)}
  have hGood : ∀ᵐ ω ∂μ, ω ∈ good := ae_all_iff.mpr hKc
  have hGoodMeas : MeasurableSet[F 0] good := by
    have hn : μ goodᶜ = 0 := by
      change μ {ω | ¬ω ∈ good} = 0
      exact ae_iff.mp hGood
    simpa only [compl_compl] using (hNull goodᶜ hn).compl
  let A (t : ℝ≥0) (ω : Ω) := if ω ∈ good then ∑ i, ‖K i t ω‖ else 0
  have hAa : StronglyAdapted F A := by
    intro t
    exact (Finset.stronglyMeasurable_fun_sum _ (fun i _ => (hKa i t).norm)).piecewise
      (F.mono bot_le _ hGoodMeas) stronglyMeasurable_const
  have hAc (ω : Ω) : Continuous (fun t => A t ω) := by
    by_cases hg : ω ∈ good
    · simpa only [A,ite_eq_left hg] using continuous_finsetSum _ (fun i _ => (hg i).norm)
    · simpa only [A,ite_eq_right hg] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0:ℝ)))
  let q (n : ℕ) (t : ℝ≥0) (ω : Ω) := (n+1 : ℝ) - A t ω
  let τ (n : ℕ) (ω : Ω) := boundedClosedExitTime (q n) (n+1) ω
  have hqc (n : ℕ) (ω : Ω) : Continuous (fun t => q n t ω) := continuous_const.sub (hAc ω)
  have hStop (n : ℕ) : IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0)) :=
    boundedClosedExitTime_isStoppingTime_of_continuous F (q n)
      (fun t => stronglyMeasurable_const.sub (hAa t)) (hqc n) (n+1)
  have hMono (ω : Ω) : Monotone (fun n => τ n ω) := by
    intro i j hij
    have hq : ∀ t, q i t ω ≤ q j t ω := fun _ => sub_le_sub_right (by exact_mod_cast Nat.add_le_add_right hij 1) _
    exact (yw_closed_exit_antitone_sensor (q i) (q j) (i+1) ω hq).trans
      (boundedClosedExitTime_mono (q j) (i+1) (j+1) (by exact_mod_cast Nat.add_le_add_right hij 1) ω)
  have hCover (ω : Ω) (T : ℝ≥0) : ∃ n, T < τ n ω := by
    obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ≥0) T)).exists_bound_of_continuousOn
      (hAc ω).continuousOn
    obtain ⟨n,hn⟩ := exists_nat_gt (max D (T : ℝ))
    have hTn : T < (n+1 : ℝ≥0) := by exact_mod_cast (lt_of_le_of_lt (le_max_right D (T:ℝ)) hn).trans (by norm_num : (n:ℝ)<n+1)
    refine ⟨n,?_⟩
    by_contra h
    have he := (boundedClosedExitTime_le_iff_closedPrefixEvent_of_continuous (q n) (n+1) T hTn ω (hqc n ω)).mp (le_of_not_gt h)
    rw [closedPrefixEvent_iff (q n) T ω (hqc n ω)] at he
    obtain ⟨r,hr,hqr⟩ := he
    have hAr : A r ω ≤ D := (le_abs_self _).trans ((hD r ⟨bot_le,hr⟩))
    have hnD : D < (n:ℝ) := (le_max_left _ _).trans_lt hn
    dsimp only [q] at hqr
    linarith
  have hPrefixBound (n : ℕ) (ω : Ω) (hg : ω ∈ good) (hPos : 0 < τ n ω) :
      ∀ i r, r ≤ τ n ω → ‖K i r ω‖ ≤ (n+1 : ℝ) := by
    intro i r hr
    have hm : MapsTo (fun t => q n t ω) (Ico 0 (τ n ω)) (Ici 0) :=
      fun t ht => (boundedClosedExitTime_before (q n) (n+1) ω t ht.2).le
    have hq : 0 ≤ q n r ω := by
      apply hm.closure_left (hqc n ω) isClosed_Ici
      rw [closure_Ico hPos.ne]
      exact ⟨bot_le,hr⟩
    have hi : ‖K i r ω‖ ≤ ∑ j, ‖K j r ω‖ := Finset.single_le_sum (f := fun j => ‖K j r ω‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    dsimp only [q,A] at hq
    rw [ite_eq_left hg] at hq
    exact hi.trans (sub_nonneg.mp hq)
  let L (n : ℕ) (i : ι) (t : ℝ≥0) (ω : Ω) := realAmplitudeClip (n+1) (K i t ω)
  have hLa (n : ℕ) (i : ι) : StronglyAdapted F (L n i) := fun t =>
    (realAmplitudeClip_continuous (n+1)).comp_stronglyMeasurable (hKa i t)
  have hLc (n : ℕ) (i : ι) : ∀ᵐ ω ∂μ, Continuous (fun t => L n i t ω) :=
    (hKc i).mono fun _ h => (realAmplitudeClip_continuous (n+1)).comp h
  let M (t : ℝ≥0) (ω : Ω) := ∑ i,
    continuousLocalIto (hB i) F (hBa i) (hind i) (K i) (hKa i) (hKc i) t ω
  let J (n : ℕ) (t : ℝ≥0) (ω : Ω) := ∑ i,
    continuousLocalIto (hB i) F (hBa i) (hind i) (L n i) (hLa n i) (hLc n i) t ω
  have hJm (n : ℕ) : Martingale (J n) F μ := by
    have hEach (i : ι) : Martingale
        (continuousLocalIto (hB i) F (hBa i) (hind i) (L n i) (hLa n i) (hLc n i)) F μ :=
      continuousLocalIto_martingale_of_memLp (hB i) F (hBa i) (hind i) (L n i) (hLa n i) (hLc n i)
        (fun T => horizonIntegrand_memLp_two F (L n i) (hLa n i) (hLc n i) (⟨n+1, by positivity⟩ : ℝ≥0) T
          (Eventually.of_forall fun ω t => by
            change ‖realAmplitudeClip (n+1) (K i t ω)‖ ≤ (n:ℝ)+1
            exact_mod_cast realAmplitudeClip_bound (n+1) (K i t ω)))
    have hSum (s : Finset ι) : Martingale (fun t ω => ∑ i ∈ s,
        continuousLocalIto (hB i) F (hBa i) (hind i) (L n i) (hLa n i) (hLc n i) t ω) F μ := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact martingale_const F μ 0
      | @insert i s hi hs =>
        simp only [Finset.sum_insert hi]
        have he : (continuousLocalIto (hB i) F (hBa i) (hind i) (L n i) (hLa n i) (hLc n i) +
            (fun t ω => ∑ j ∈ s, continuousLocalIto (hB j) F (hBa j) (hind j) (L n j) (hLa n j) (hLc n j) t ω)) =
            (fun t ω => continuousLocalIto (hB i) F (hBa i) (hind i) (L n i) (hLa n i) (hLc n i) t ω +
              ∑ j ∈ s, continuousLocalIto (hB j) F (hBa j) (hind j) (L n j) (hLa n j) (hLc n j) t ω) := by
          funext t ω
          rfl
        rw [← he]
        exact (hEach i).add hs
    exact hSum Finset.univ
  have hJc (n : ℕ) : ∀ᵐ ω ∂μ, Continuous (fun t => J n t ω) := by
    filter_upwards [ae_all_iff.mpr (fun i => (continuousLocalIto_spec (hB i) F (hBa i) (hind i)
      (L n i) (hLa n i) (hLc n i)).2.1)] with ω h
    exact continuous_finsetSum _ (fun i _ => h i)
  refine ⟨fun n ω => (τ n ω : WithTop ℝ≥0),hStop,?_,fun n => ?_⟩
  · exact Eventually.of_forall fun ω => ⟨fun i j hij => WithTop.coe_le_coe.mpr (hMono ω hij),
      fun T => let ⟨n,hn⟩ := hCover ω T; ⟨n,WithTop.coe_lt_coe.mpr hn⟩⟩
  have hLoc (i : ι) := continuousLocalIto_prefix_locality (hB i) F (hBa i) (hind i)
    (K i) (L n i) (hKa i) (hLa n i) (hKc i) (hLc n i)
  have hZero (i : ι) := continuousLocalIto_zero_time (hB i) F (hBa i) (hind i) (K i) (hKa i) (hKc i)
  have hZeroJ (i : ι) := continuousLocalIto_zero_time (hB i) F (hBa i) (hind i) (L n i) (hLa n i) (hLc n i)
  have hEq : ∀ᵐ ω ∂μ, ∀ t, stoppedProcess M (fun ω => (τ n ω : WithTop ℝ≥0)) t ω =
      stoppedProcess (J n) (fun ω => (τ n ω : WithTop ℝ≥0)) t ω := by
    filter_upwards [hGood,ae_all_iff.mpr hLoc,ae_all_iff.mpr hZero,ae_all_iff.mpr hZeroJ] with ω hg hl hz hzJ t
    change M (min t (τ n ω)) ω = J n (min t (τ n ω)) ω
    dsimp only [M,J]
    apply Finset.sum_congr rfl
    intro i _
    rcases eq_zero_or_pos (τ n ω) with hτ | hτ
    · simp only [hτ,min_zero,hz i,hzJ i]
    · exact hl i (τ n ω) (fun r hr => (realAmplitudeClip_eq_of_bound (n+1) _
        (by simpa only [Nat.cast_add,Nat.cast_one] using hPrefixBound n ω hg hτ i r hr)).symm) (min t (τ n ω)) (min_le_right _ _)
  have hStopped := ExactSolIPS.Martingale.stoppedProcess_of_ae_continuous_paths (hJm n) (hJc n) hNull (hStop n)
  have hMa : StronglyAdapted F M := fun t => Finset.stronglyMeasurable_fun_sum _ (fun i _ =>
    (continuousLocalIto_spec (hB i) F (hBa i) (hind i) (K i) (hKa i) (hKc i)).1 t)
  have hMc : ∀ᵐ ω ∂μ, Continuous (fun t => M t ω) := by
    filter_upwards [ae_all_iff.mpr (fun i => (continuousLocalIto_spec (hB i) F (hBa i) (hind i)
      (K i) (hKa i) (hKc i)).2.1)] with ω h
    exact continuous_finsetSum _ (fun i _ => h i)
  apply hStopped.congr (fun t => ?_) (fun t => hEq.mono fun _ h => (h t).symm)
  exact ExactSolIPS.StronglyAdapted.stoppedProcess_of_ae_continuous_paths hMa hMc hNull (hStop n) t

/-- Single-integral specialization of the common amplitude-exit result. -/
theorem isLocalMartingale_continuousLocalIto
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) (F : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted F B) (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted F K)
    (hKc : ∀ᵐ ω ∂μ, Continuous (fun t => K t ω)) :
    IsLocalMartingale μ F (continuousLocalIto hB F hBa hind K hKa hKc) := by
  simpa only [Fintype.sum_unique] using isLocalMartingale_sum_continuousLocalIto
    (fun _ : Unit => B) (fun _ => hB) F (fun _ => hBa) (fun _ => hind) hNull
    (fun _ => K) (fun _ => hKa) (fun _ => hKc)

/-- An indistinguishably zero integrand gives the zero canonical integral
on one event simultaneously for all times. -/
theorem continuousLocalIto_zero_integrand
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) (F : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted F B) (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted F K)
    (hKc : ∀ᵐ ω ∂μ, Continuous (fun t => K t ω)) (hZero : ∀ᵐ ω ∂μ, ∀ t, K t ω = 0) :
    ∀ᵐ ω ∂μ, ∀ t, continuousLocalIto hB F hBa hind K hKa hKc t ω = 0 := by
  let c : Fin 0 → ℝ := Fin.elim0
  let L : Fin 0 → ℝ≥0 → Ω → ℝ := Fin.elim0
  have hLa : ∀ i, StronglyAdapted F (L i) := fun i => Fin.elim0 i
  have hLc : ∀ i, ∀ᵐ ω ∂μ, Continuous (fun t => L i t ω) := fun i => Fin.elim0 i
  let Z := MatrixBougerol.FiniteLinearItoAssembly.finiteLinearProcess c L
  have hZa := MatrixBougerol.ContinuousLocalItoLinearity.finiteLinearProcess_adapted F c L hLa
  have hZc := MatrixBougerol.ContinuousLocalItoLinearity.finiteLinearProcess_continuous c L hLc
  have hLinear := MatrixBougerol.ContinuousLocalItoLinearity.continuousLocalIto_finite_linear
    hB F hBa hind c L hLa hLc
  have hLoc := continuousLocalIto_prefix_locality hB F hBa hind K Z hKa hZa hKc hZc
  filter_upwards [hZero,hLinear,hLoc] with ω hz hl hloc t
  have he : ∀ s ≤ t, K s ω = Z s ω := by
    intro s _
    rw [hz s]
    simp [Z,MatrixBougerol.FiniteLinearItoAssembly.finiteLinearProcess]
  exact (hloc t he t le_rfl).trans (by simpa [Z,c,L] using hl t)

/-- Null completeness at time zero preserves the receiving local martingale
property under indistinguishable real-valued modifications. -/
theorem IsLocalMartingale.congr_indistinguishable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {M N : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale μ F M)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (hEq : ∀ᵐ ω ∂μ, ∀ t, M t ω = N t ω) : IsLocalMartingale μ F N := by
  classical
  obtain ⟨τ,hτ,hCover,hLocal⟩ := hM
  refine ⟨τ,hτ,hCover,fun k => ?_⟩
  have hStopped (t : ℝ≥0) : stoppedProcess M (τ k) t =ᵐ[μ] stoppedProcess N (τ k) t :=
    hEq.mono fun _ h => h _
  apply (hLocal k).congr ?_ hStopped
  intro t
  apply Measurable.stronglyMeasurable
  intro A hA
  let Bad := {ω | stoppedProcess M (τ k) t ω ≠ stoppedProcess N (τ k) t ω}
  have hBadNull : μ Bad = 0 := ae_iff.mp (hStopped t)
  have hBad : MeasurableSet[F t] Bad := F.mono bot_le _ (hNull Bad hBadNull)
  have hPart : MeasurableSet[F t] (stoppedProcess N (τ k) t ⁻¹' A ∩ Bad) :=
    F.mono bot_le _ (hNull _ (measure_mono_null inter_subset_right hBadNull))
  have he : stoppedProcess N (τ k) t ⁻¹' A =
      (stoppedProcess M (τ k) t ⁻¹' A \ Bad) ∪ (stoppedProcess N (τ k) t ⁻¹' A ∩ Bad) := by
    ext ω
    by_cases hω : ω ∈ Bad
    · simp [hω]
    · have he : stoppedProcess M (τ k) t ω = stoppedProcess N (τ k) t ω := not_not.mp hω
      simp [hω,he]
  rw [he]
  exact (((hLocal k).stronglyMeasurable t).measurable hA).diff hBad |>.union hPart

set_option maxHeartbeats 1600000 in
/-- The compensated product of two finite canonical Brownian integral sums
is a local martingale, with its exact covariance integral. -/
theorem isLocalMartingale_canonical_product_compensation
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) μ)
    (F : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted F (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (F s) μ)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) μ)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω - B i s ω,B j t ω - B j s ω)) inferInstance) (F s) μ)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (K H : ι → ℝ≥0 → Ω → ℝ) (hKa : ∀ i, StronglyAdapted F (K i))
    (hHa : ∀ i, StronglyAdapted F (H i))
    (hKc : ∀ i, ∀ᵐ ω ∂μ, Continuous (fun t => K i t ω))
    (hHc : ∀ i, ∀ᵐ ω ∂μ, Continuous (fun t => H i t ω)) :
    let X := fun t ω => ∑ i, continuousLocalIto (hB i) F (hBa i) (hind i) (K i) (hKa i) (hKc i) t ω
    let Y := fun t ω => ∑ i, continuousLocalIto (hB i) F (hBa i) (hind i) (H i) (hHa i) (hHc i) t ω
    IsLocalMartingale μ F (fun t ω => X t ω * Y t ω -
      ∫ r in Ioc (0:ℝ) (t:ℝ), ∑ i, K i r.toNNReal ω * H i r.toNNReal ω) := by
  classical
  intro X Y
  have hXa : StronglyAdapted F X := fun t => Finset.stronglyMeasurable_fun_sum _ (fun i _ =>
    (continuousLocalIto_spec (hB i) F (hBa i) (hind i) (K i) (hKa i) (hKc i)).1 t)
  have hYa : StronglyAdapted F Y := fun t => Finset.stronglyMeasurable_fun_sum _ (fun i _ =>
    (continuousLocalIto_spec (hB i) F (hBa i) (hind i) (H i) (hHa i) (hHc i)).1 t)
  have hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω) := by
    filter_upwards [ae_all_iff.mpr (fun i => (continuousLocalIto_spec (hB i) F (hBa i) (hind i)
      (K i) (hKa i) (hKc i)).2.1)] with ω h
    exact continuous_finsetSum _ (fun i _ => h i)
  have hYc : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω) := by
    filter_upwards [ae_all_iff.mpr (fun i => (continuousLocalIto_spec (hB i) F (hBa i) (hind i)
      (H i) (hHa i) (hHc i)).2.1)] with ω h
    exact continuous_finsetSum _ (fun i _ => h i)
  have hX0 : X 0 =ᵐ[μ] 0 := by
    filter_upwards [ae_all_iff.mpr (fun i => continuousLocalIto_zero_time (hB i) F (hBa i) (hind i)
      (K i) (hKa i) (hKc i))] with ω h
    simp only [X,h,Pi.zero_apply,Finset.sum_const_zero]
  have hY0 : Y 0 =ᵐ[μ] 0 := by
    filter_upwards [ae_all_iff.mpr (fun i => continuousLocalIto_zero_time (hB i) F (hBa i) (hind i)
      (H i) (hHa i) (hHc i))] with ω h
    simp only [Y,h,Pi.zero_apply,Finset.sum_const_zero]
  let Db : Sum ι ι → ℝ≥0 → Ω → ℝ := Sum.elim B B
  let Dh : ∀ i, IsBrownianReal (Db i) μ := by
    intro i
    cases i with
    | inl i => exact hB i
    | inr i => exact hB i
  let Da : ∀ i, StronglyAdapted F (Db i) := by
    intro i
    cases i with
    | inl i => exact hBa i
    | inr i => exact hBa i
  let Di : ∀ i s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => Db i t ω - Db i s ω) inferInstance) (F s) μ := by
    intro i
    cases i with
    | inl i => exact hind i
    | inr i => exact hind i
  let L : Sum ι ι → ℝ≥0 → Ω → ℝ := Sum.elim (fun i t ω => X t ω * H i t ω)
    (fun i t ω => Y t ω * K i t ω)
  have hLa : ∀ i, StronglyAdapted F (L i) := by
    intro i
    cases i with
    | inl i => exact fun t => (hXa t).mul (hHa i t)
    | inr i => exact fun t => (hYa t).mul (hKa i t)
  have hLc : ∀ i, ∀ᵐ ω ∂μ, Continuous (fun t => L i t ω) := by
    intro i
    cases i with
    | inl i => exact (hXc.and (hHc i)).mono fun _ h => h.1.mul h.2
    | inr i => exact (hYc.and (hKc i)).mono fun _ h => h.1.mul h.2
  have hLocal := isLocalMartingale_sum_continuousLocalIto Db Dh F Da Di hNull L hLa hLc
  have hProd := MatrixBougerol.ContinuousFiniteDriverItoProduct.continuous_finite_driver_product_ito
    B hB F hBa hind hcross hjoint X Y (fun _ _ => 0) (fun _ _ => 0) hXa hYa hXc hYc
    (Eventually.of_forall fun _ _ _ => intervalIntegrable_const)
    (Eventually.of_forall fun _ _ _ => intervalIntegrable_const)
    K H hKa hHa hKc hHc
    (fun t => by filter_upwards [hX0] with ω hx; simp only [hx,Pi.zero_apply,integral_zero,sub_zero,X])
    (fun t => by filter_upwards [hY0] with ω hy; simp only [hy,Pi.zero_apply,integral_zero,sub_zero,Y])
  apply hLocal.congr_indistinguishable hNull
  filter_upwards [hProd,hX0,hY0] with ω h hx hy t
  have he := h t
  simp only [hx,hy,Pi.zero_apply,mul_zero,sub_zero,add_zero,zero_add] at he
  rw [Fintype.sum_sum_type]
  change (∑ i, MatrixBougerol.LocalFiniteDriverItoSums.weightedLocalIto (hB i) F (hBa i) (hind i)
      X (H i) hXa (hHa i) hXc (hHc i) t ω) +
    (∑ i, MatrixBougerol.LocalFiniteDriverItoSums.weightedLocalIto (hB i) F (hBa i) (hind i)
      Y (K i) hYa (hKa i) hYc (hKc i) t ω) = _
  linarith only [he]

#print axioms isLocalMartingale_continuousLocalIto
#print axioms continuousLocalIto_zero_integrand
#print axioms IsLocalMartingale.congr_indistinguishable
#print axioms isLocalMartingale_sum_continuousLocalIto
#print axioms isLocalMartingale_canonical_product_compensation

end ExactSolIPS
