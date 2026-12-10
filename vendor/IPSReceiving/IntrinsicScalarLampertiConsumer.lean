import IntrinsicScalarLampertiStoppedConsumer
import IntrinsicLevyVectorConsumer
import InterlacingDiffusions.Analysis.ScalarDiffusionInteriorFamily
import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorSurvival

/-! Exhaust the live scalar interval and use the exact deterministic
Lamperti bracket to obtain the normalized Brownian path and its equation. -/

open Filter Function MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {X M : ℝ≥0 → Ω → ℝ}

private theorem boundedClosedExitTime_le_of_sensor_le
    (f g : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) (h : ∀ t, f t ω ≤ g t ω) :
    boundedClosedExitTime f T ω ≤ boundedClosedExitTime g T ω := by
  apply le_csInf ⟨T,Or.inr (mem_singleton T)⟩
  intro r hr
  rcases hr with ⟨hr,hg⟩ | hr
  · exact csInf_le ⟨0,fun _ _ => bot_le⟩ (Or.inl ⟨hr,(h r).trans hg⟩)
  · rw [mem_singleton_iff.mp hr]
    exact boundedClosedExitTime_le _ _ _

theorem scalarInteriorExhaustion_exit_monotone
    {I : Set ℝ} {x : ℝ} (D : ScalarInteriorExhaustion I x) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Monotone (fun n => scalarInteriorExit X (D.lower n) (D.upper n) (scalarInteriorHorizon n) ω) := by
  intro n m hnm
  unfold scalarInteriorExit
  apply le_trans (boundedClosedExitTime_le_of_sensor_le _ _ _ ω ?_)
    (boundedClosedExitTime_mono _ _ _ (scalarInteriorHorizon_monotone hnm) ω)
  intro t
  exact min_le_min (sub_le_sub_left (D.lower_antitone hnm) _)
    (sub_le_sub_right (D.upper_monotone hnm) _)

theorem scalarInteriorExhaustion_exit_cofinal
    {I : Set ℝ} {x : ℝ} (D : ScalarInteriorExhaustion I x)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (hXc : Continuous (X · ω))
    (hXI : ∀ t, X t ω ∈ I) (t : ℝ≥0) :
    ∃ n, t < scalarInteriorExit X (D.lower n) (D.upper n) (scalarInteriorHorizon n) ω := by
  let S := (fun r => X r ω) '' Icc 0 t
  have hS : IsCompact S := isCompact_Icc.image hXc
  have hS₀ : S.Nonempty := ⟨X 0 ω, ⟨0,⟨le_rfl,bot_le⟩,rfl⟩⟩
  obtain ⟨l,hl,hll⟩ := hS.exists_isLeast hS₀
  obtain ⟨u,hu,huu⟩ := hS.exists_isGreatest hS₀
  have hSI : S ⊆ I := fun z hz => by
    obtain ⟨r,_,rfl⟩ := hz
    exact hXI r
  obtain ⟨i,hi⟩ := D.covers l (hSI hl)
  obtain ⟨j,hj⟩ := D.covers u (hSI hu)
  obtain ⟨k,hk⟩ := scalarInteriorHorizon_covers t
  let n := max (max i j) k
  have hi' : i ≤ n := (le_max_left i j).trans (le_max_left (max i j) k)
  have hj' : j ≤ n := (le_max_right i j).trans (le_max_left (max i j) k)
  have htn : t < scalarInteriorHorizon n :=
    hk.trans_le (scalarInteriorHorizon_monotone (le_max_right (max i j) k))
  refine ⟨n,(scalarInteriorExit_survives_iff X _ _ htn ω hXc).2 ?_⟩
  intro r hr
  have hR : X r ω ∈ S := ⟨r,⟨bot_le,hr⟩,rfl⟩
  exact ⟨(D.lower_antitone hi').trans_lt (hi.1.trans_le (hll hR)),
    ((huu hR).trans_lt hj.2).trans_le (D.upper_monotone hj')⟩

private theorem measurable_inside_zero {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → ℝ} (hf : ContinuousOn f I) : Measurable (I.indicator f) := by
  classical
  exact hf.measurable_piecewise continuous_const.continuousOn hI.measurableSet

/-- On a complete-at-zero filtered basis, the actual intrinsic scalar
martingale on the live interval yields the exact Lamperti Brownian driver.
The resulting Brownian equation uses the source physical drift and variance. -/
theorem intrinsicScalar_lamperti_brownian
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (ha : Continuous a) (hb : Continuous b) {x : ℝ} (hx : x ∈ I)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (hXa : StronglyAdapted F X) (hXc : ∀ ω, Continuous (X · ω))
    (hX0 : ∀ ω, X 0 ω = x) (hXI : ∀ ω t, X t ω ∈ I)
    (hMa : StronglyAdapted F M) (hMc : ∀ᵐ ω ∂μ, Continuous (M · ω))
    (hLoc : IsLocalMartingale μ F M)
    (hComp : IsLocalMartingale μ F (fun t ω => M t ω * M t ω -
      vandermondeTimePrimitive (fun r ξ => 2*a (X r ξ)) t ω))
    (heq : ∀ᵐ ω ∂μ, ∀ t, X t ω = X 0 ω +
      (vandermondeTimePrimitive (fun r ξ => b (X r ξ)) t ω + M t ω)) :
    let φ := scalarLampertiPrimitive a x
    let L := scalarDiffusionGenerator a b φ
    let U := fun t ω => φ (X t ω) - φ (X 0 ω) -
      vandermondeTimePrimitive (fun r ξ => L (X r ξ)) t ω
    IsBrownianReal U μ ∧ StronglyAdapted F U ∧
      (∀ s t : ℝ≥0, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω => U t ω - U s ω) inferInstance) (F s) μ) := by
  intro φ L U
  obtain ⟨D⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hx
  let τ (n : ℕ) := scalarInteriorExit X (D.lower n) (D.upper n) (scalarInteriorHorizon n)
  have hτ (n : ℕ) : IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0)) :=
    scalarInteriorExit_isStoppingTime F X _ _ _ hXa hXc
  have hl (ω : Ω) : Monotone (fun n => (τ n ω : WithTop ℝ≥0)) ∧
      ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) < τ n ω := by
    refine ⟨fun n m hnm => WithTop.coe_le_coe.mpr (scalarInteriorExhaustion_exit_monotone D X ω hnm),
      fun t => ?_⟩
    obtain ⟨n,hn⟩ := scalarInteriorExhaustion_exit_cofinal D X ω (hXc ω) (hXI ω) t
    exact ⟨n,WithTop.coe_lt_coe.mpr hn⟩
  let S (n : ℕ) (t : ℝ≥0) (ω : Ω) := U (min t (τ n ω)) ω
  have hs (n : ℕ) : Martingale (S n) F μ ∧
      Martingale (fun t ω => S n t ω*S n t ω - ((min t (τ n ω) : ℝ≥0):ℝ)) F μ :=
    intrinsicScalar_lamperti_stopped_martingales R ha hb hx (D.lower_initial n) (D.upper_initial n)
      (D.inside n) (scalarInteriorHorizon n) (by unfold scalarInteriorHorizon; positivity)
      hNull hXa hXc hX0 hMa hMc hLoc hComp heq
  have hstop (V : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
      stoppedProcess V (fun ω => (τ n ω : WithTop ℝ≥0)) t ω = V (min t (τ n ω)) ω := by
    change V (min (t : WithTop ℝ≥0) (τ n ω : WithTop ℝ≥0)).untopA ω = _
    rw [← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  have hUl : IsLocalMartingale μ F U := by
    refine ⟨fun n ω => (τ n ω : WithTop ℝ≥0),hτ,ae_of_all _ hl,fun n => ?_⟩
    have he : stoppedProcess U (fun ω => (τ n ω : WithTop ℝ≥0)) = S n := by
      funext t ω
      exact hstop _ n t ω
    rw [he]
    exact (hs n).1
  have hUql : IsLocalMartingale μ F (fun t ω => U t ω*U t ω-(t:ℝ)) := by
    refine ⟨fun n ω => (τ n ω : WithTop ℝ≥0),hτ,ae_of_all _ hl,fun n => ?_⟩
    have he : stoppedProcess (fun t ω => U t ω*U t ω-(t:ℝ))
        (fun ω => (τ n ω : WithTop ℝ≥0)) =
          fun t ω => S n t ω*S n t ω-((min t (τ n ω) : ℝ≥0):ℝ) := by
      funext t ω
      exact hstop _ n t ω
    rw [he]
    exact (hs n).2
  have hφc : ContinuousOn φ I := (R.lampertiPrimitive_contDiffOn hx).continuousOn
  have hLc : ContinuousOn L I := R.lamperti_generator_continuousOn hx
  have hφm : Measurable (I.indicator φ) := measurable_inside_zero R.isOpen hφc
  have hLm : Measurable (I.indicator L) := measurable_inside_zero R.isOpen hLc
  have hfE : (fun t ω => φ (X t ω)) = fun t ω => I.indicator φ (X t ω) := by
    funext t ω
    exact (indicator_of_mem (hXI ω t) _).symm
  have hLE : (fun t ω => L (X t ω)) = fun t ω => I.indicator L (X t ω) := by
    funext t ω
    exact (indicator_of_mem (hXI ω t) _).symm
  have hFa : StronglyAdapted F (fun t ω => φ (X t ω)) := by
    rw [hfE]
    exact (vandermondeState_isStronglyProgressive hXa hXc hφm).stronglyAdapted
  have hLp : IsStronglyProgressive F (fun t ω => L (X t ω)) := by
    rw [hLE]
    exact vandermondeState_isStronglyProgressive hXa hXc hLm
  have hUa : StronglyAdapted F U := fun t =>
    ((hFa t).sub ((hFa 0).mono (F.mono bot_le))).sub (vandermondeTimePrimitive_adapted hLp t)
  have hUc (ω : Ω) : Continuous (U · ω) := by
    have hLx : Continuous (fun t => L (X t ω)) := hLc.comp_continuous (hXc ω) (hXI ω)
    exact ((hφc.comp_continuous (hXc ω) (hXI ω)).sub continuous_const).sub
      (vandermondeTimePrimitive_continuous (fun t =>
        (hLx.comp continuous_real_toNNReal).intervalIntegrable 0 ↑t))
  have hU0 : ∀ᵐ ω ∂μ, U 0 ω = 0 := ae_of_all _ fun ω => by simp [U,vandermondeTimePrimitive]
  obtain ⟨hB,hInd⟩ := intrinsicScalar_brownian_of_constantBracket hUl hUa (ae_of_all _ hUc) hU0 hUql
  exact ⟨hB,hUa,hInd⟩

#print axioms intrinsicScalar_lamperti_brownian

end ExactSolIPS
