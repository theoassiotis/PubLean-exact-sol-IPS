import IntrinsicTransformedMartingaleConsumer
import VandermondeZeroDynamicsStoppedRatesConsumer
import InterlacingDiffusions.Analysis.ScalarDiffusionStopped

/-! Turn the literal scalar intrinsic equations into bounded true
martingales on their actual compact interior exits. -/

open Filter Function MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic MatrixBougerol.CanonicalItoTimeShift
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {X M : ℝ≥0 → Ω → ℝ}

theorem stronglyProgressive_stoppedRate_zero (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous (X · ω)) {g : ℝ → ℝ} (hg : Measurable g)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    IsStronglyProgressive F (vandermondeStoppedRate X g 0 τ) := by
  have he : shiftedFiltration F 0 = F := by
    apply Filtration.ext
    funext t
    change F (0+t) = F t
    rw [zero_add]
  simpa only [he] using vandermondeStoppedRate_isStronglyProgressive hXa hXc hg 0 hτ

theorem measurable_stoppedRate_zero (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous (X · ω)) {g : ℝ → ℝ} (hg : Measurable g)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    Measurable (uncurry (vandermondeStoppedRate X g 0 τ)) :=
  vandermondeStoppedRate_measurable
    (measurable_uncurry_of_continuous_of_measurable hXc
      (fun t => ((hXa t).mono (F.le t)).measurable)) hg 0
    (by simpa only [WithTop.untopD_coe] using hτ.measurable'.untopD 0)

theorem stoppedTimePrimitive_at_zero
    (X : ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    vandermondeTimePrimitive (vandermondeStoppedRate X g 0 τ) t ω =
      vandermondeTimePrimitive (fun r ξ => g (X r ξ)) (min t (τ ω)) ω := by
  have he := vandermondeTimePrimitive_stoppedRate_eq X g 0 t τ ω
  rw [zero_add, NNReal.coe_zero] at he
  exact he.trans (intervalIntegral.integral_of_le (min t (τ ω)).coe_nonneg).symm

theorem stoppedRate_norm_le_of_prefix
    (X : ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ) (τ : Ω → ℝ≥0) (K : ℝ≥0)
    (hBound : ∀ ω t, t ≤ τ ω → ‖g (X t ω)‖ ≤ (K : ℝ)) (t : ℝ≥0) (ω : Ω) :
    ‖vandermondeStoppedRate X g 0 τ t ω‖ ≤ (K : ℝ) := by
  simp only [vandermondeStoppedRate,zero_add,tsub_zero]
  split_ifs with hT
  · exact hBound ω t hT.2
  · exact norm_zero.trans_le K.coe_nonneg

theorem stoppedRate_nonneg_of_prefix
    (X : ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ) (τ : Ω → ℝ≥0)
    (hBound : ∀ ω t, t ≤ τ ω → 0 ≤ g (X t ω)) (t : ℝ≥0) (ω : Ω) :
    0 ≤ vandermondeStoppedRate X g 0 τ t ω := by
  simp only [vandermondeStoppedRate,zero_add,tsub_zero]
  split_ifs with hT
  · exact hBound ω t hT.2
  · exact le_rfl

/-- Bounded primitive on the actual stopped prefix. -/
theorem norm_stoppedTimePrimitive_le
    (X : ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ) (τ : Ω → ℝ≥0) (K : ℝ≥0)
    (hBound : ∀ ω t, t ≤ τ ω → ‖g (X t ω)‖ ≤ (K : ℝ))
    (t : ℝ≥0) (ω : Ω) :
    ‖vandermondeTimePrimitive (fun r ξ => g (X r ξ)) (min t (τ ω)) ω‖ ≤
      (K:ℝ)*((min t (τ ω) : ℝ≥0):ℝ) := by
  unfold vandermondeTimePrimitive
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := ((min t (τ ω) : ℝ≥0):ℝ)) (C := (K:ℝ)) (f := fun r => g (X r.toNNReal ω))
    (fun r hr => by
      rw [uIoc_of_le (min t (τ ω)).coe_nonneg] at hr
      exact hBound ω _ ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right _ _)))
  simpa only [sub_zero,abs_of_nonneg (min t (τ ω)).coe_nonneg] using hh

/-- Under bounded coefficients on the realized compact prefix, stopping
the intrinsic drift and bracket equations gives bounded true martingales. -/
theorem intrinsicScalar_stop_martingales_of_prefix
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (hXa : StronglyAdapted F X) (hXc : ∀ ω, Continuous (X · ω))
    (hMa : StronglyAdapted F M) (hMc : ∀ᵐ ω ∂μ, Continuous (M · ω))
    (q b : ℝ → ℝ) (hq : Measurable q)
    (hLoc : IsLocalMartingale μ F M)
    (hComp : IsLocalMartingale μ F (fun t ω => M t ω * M t ω -
      vandermondeTimePrimitive (fun r ξ => q (X r ξ)) t ω))
    (hqi : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => q (X r.toNNReal ω)) volume 0 ↑t)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (heq : ∀ᵐ ω ∂μ, ∀ t ≤ τ ω, X t ω = X 0 ω +
      (vandermondeTimePrimitive (fun r ξ => b (X r ξ)) t ω + M t ω))
    (T K Q D : ℝ≥0)
    (hT : ∀ ω, τ ω ≤ T)
    (hK : ∀ ω t, t ≤ τ ω → ‖X t ω‖ ≤ (K : ℝ))
    (hQ : ∀ ω t, t ≤ τ ω → 0 ≤ q (X t ω) ∧ ‖q (X t ω)‖ ≤ (Q : ℝ))
    (hD : ∀ ω t, t ≤ τ ω → ‖b (X t ω)‖ ≤ (D : ℝ)) :
    let Y := fun t ω => X (min t (τ ω)) ω
    let N := stoppedProcess M (fun ω => (τ ω : WithTop ℝ≥0))
    let A := vandermondeTimePrimitive (vandermondeStoppedRate X q 0 τ)
    let J := vandermondeTimePrimitive (vandermondeStoppedRate X b 0 τ)
    let B := 2*K+D*T
    Martingale N F μ ∧ Martingale (fun t ω => N t ω * N t ω - A t ω) F μ ∧
    StronglyAdapted F Y ∧ (∀ ω, Continuous (Y · ω)) ∧
    (∀ᵐ ω ∂μ, ∀ t, ‖N t ω‖ ≤ (B : ℝ)) ∧
    (∀ t ω, ‖Y t ω‖ ≤ (K : ℝ)) ∧
    (∀ᵐ ω ∂μ, ∀ t, Y t ω = Y 0 ω + (J t ω + N t ω)) := by
  intro Y N A J B
  let stop := fun ω => (τ ω : WithTop ℝ≥0)
  let G := fun t ω => M t ω * M t ω - vandermondeTimePrimitive (fun r ξ => q (X r ξ)) t ω
  have hNval (t : ℝ≥0) (ω : Ω) : N t ω = M (min t (τ ω)) ω := by
    change M (min (t : WithTop ℝ≥0) (τ ω : WithTop ℝ≥0)).untopA ω = _
    rw [← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  have hYval : Y = stoppedProcess X stop := by
    funext t ω
    change _ = X (min (t : WithTop ℝ≥0) (τ ω : WithTop ℝ≥0)).untopA ω
    rw [← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  have hYa : StronglyAdapted F Y := hYval.symm ▸ hXa.stoppedProcess hXc hτ
  have hYc (ω : Ω) : Continuous (Y · ω) := (hXc ω).comp (continuous_id.min continuous_const)
  have hN : IsLocalMartingale μ F N := hLoc.stoppedProcess_of_ae_continuous_paths hMc hNull hτ
  have hNa : StronglyAdapted F N :=
    StronglyAdapted.stoppedProcess_of_ae_continuous_paths hMa hMc hNull hτ
  have hGb (X' : ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ) (K' : ℝ≥0)
      (hB' : ∀ ω t, t ≤ τ ω → ‖g (X' t ω)‖ ≤ (K':ℝ)) (t : ℝ≥0) (ω : Ω) :
      ‖vandermondeTimePrimitive (fun r ξ => g (X' r ξ)) (min t (τ ω)) ω‖ ≤ (K':ℝ)*(T:ℝ) :=
    (norm_stoppedTimePrimitive_le X' g τ K' hB' t ω).trans
      (mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.mpr ((min_le_right _ _).trans (hT ω))) K'.coe_nonneg)
  have hNb : ∀ᵐ ω ∂μ, ∀ t, ‖N t ω‖ ≤ (B:ℝ) := by
    filter_upwards [heq] with ω he t
    rw [hNval,show M (min t (τ ω)) ω = X (min t (τ ω)) ω - X 0 ω -
      vandermondeTimePrimitive (fun r ξ => b (X r ξ)) (min t (τ ω)) ω by
        linarith only [he (min t (τ ω)) (min_le_right _ _)]]
    have hx := hK ω (min t (τ ω)) (min_le_right _ _)
    have h0 := hK ω 0 bot_le
    have hb' := hGb X b D hD t ω
    have hh := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hx h0)) hb')
    simpa only [B,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,two_mul] using hh
  have hNm : Martingale N F μ := hN.martingale_of_uniform_bound hNa B hNb
  have hGc : ∀ᵐ ω ∂μ, Continuous (G · ω) := by
    filter_upwards [hMc,hqi] with ω hc hi
    exact (hc.mul hc).sub (vandermondeTimePrimitive_continuous hi)
  have hGa : StronglyAdapted F G := fun t =>
    ((hMa t).mul (hMa t)).sub (vandermondeTimePrimitive_adapted
      (vandermondeState_isStronglyProgressive hXa hXc hq) t)
  have hNG : IsLocalMartingale μ F (stoppedProcess G stop) :=
    hComp.stoppedProcess_of_ae_continuous_paths hGc hNull hτ
  have hNGa : StronglyAdapted F (stoppedProcess G stop) :=
    StronglyAdapted.stoppedProcess_of_ae_continuous_paths hGa hGc hNull hτ
  have hNGval : stoppedProcess G stop = fun t ω => N t ω*N t ω-A t ω := by
    funext t ω
    change G (min (t : WithTop ℝ≥0) (τ ω : WithTop ℝ≥0)).untopA ω = _
    rw [← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe,
      hNval,show A t ω = _ from stoppedTimePrimitive_at_zero X q τ t ω]
  have hNGm : Martingale (stoppedProcess G stop) F μ := by
    apply hNG.martingale_of_uniform_bound hNGa (B^2+Q*T)
    filter_upwards [hNb] with ω hn t
    rw [hNGval]
    change ‖N t ω * N t ω - A t ω‖ ≤ _
    have ha : ‖A t ω‖ ≤ (Q:ℝ)*(T:ℝ) := by
      rw [show A t ω = _ from stoppedTimePrimitive_at_zero X q τ t ω]
      exact hGb X q Q (fun ω t ht => (hQ ω t ht).2) t ω
    have hs : ‖N t ω * N t ω‖ ≤ (B:ℝ)^2 := by
      rw [norm_mul,pow_two]
      exact mul_le_mul (hn t) (hn t) (norm_nonneg _) B.coe_nonneg
    exact (norm_sub_le _ _).trans (add_le_add hs ha)
  refine ⟨hNm,hNGval ▸ hNGm,hYa,hYc,hNb,fun t ω => hK ω _ (min_le_right _ _),?_⟩
  filter_upwards [heq] with ω he t
  change X (min t (τ ω)) ω = X (min 0 (τ ω)) ω + (J t ω + N t ω)
  rw [zero_min,hNval,show J t ω = _ from stoppedTimePrimitive_at_zero X b τ t ω]
  exact he _ (min_le_right _ _)

/-- Under bounded coefficients on the realized compact prefix, stopping
the intrinsic drift and bracket equations gives bounded true martingales. -/
theorem intrinsicScalar_stop_martingales
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (hXa : StronglyAdapted F X) (hXc : ∀ ω, Continuous (X · ω))
    (hMa : StronglyAdapted F M) (hMc : ∀ᵐ ω ∂μ, Continuous (M · ω))
    (q b : ℝ → ℝ) (hq : Measurable q)
    (hLoc : IsLocalMartingale μ F M)
    (hComp : IsLocalMartingale μ F (fun t ω => M t ω * M t ω -
      vandermondeTimePrimitive (fun r ξ => q (X r ξ)) t ω))
    (hqi : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => q (X r.toNNReal ω)) volume 0 ↑t)
    (heq : ∀ᵐ ω ∂μ, ∀ t, X t ω = X 0 ω +
      (vandermondeTimePrimitive (fun r ξ => b (X r ξ)) t ω + M t ω))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (T K Q D : ℝ≥0)
    (hT : ∀ ω, τ ω ≤ T)
    (hK : ∀ ω t, t ≤ τ ω → ‖X t ω‖ ≤ (K : ℝ))
    (hQ : ∀ ω t, t ≤ τ ω → 0 ≤ q (X t ω) ∧ ‖q (X t ω)‖ ≤ (Q : ℝ))
    (hD : ∀ ω t, t ≤ τ ω → ‖b (X t ω)‖ ≤ (D : ℝ)) :
    let Y := fun t ω => X (min t (τ ω)) ω
    let N := stoppedProcess M (fun ω => (τ ω : WithTop ℝ≥0))
    let A := vandermondeTimePrimitive (vandermondeStoppedRate X q 0 τ)
    let J := vandermondeTimePrimitive (vandermondeStoppedRate X b 0 τ)
    let B := 2*K+D*T
    Martingale N F μ ∧ Martingale (fun t ω => N t ω * N t ω - A t ω) F μ ∧
    StronglyAdapted F Y ∧ (∀ ω, Continuous (Y · ω)) ∧
    (∀ᵐ ω ∂μ, ∀ t, ‖N t ω‖ ≤ (B : ℝ)) ∧
    (∀ t ω, ‖Y t ω‖ ≤ (K : ℝ)) ∧
    (∀ᵐ ω ∂μ, ∀ t, Y t ω = Y 0 ω + (J t ω + N t ω)) :=
  intrinsicScalar_stop_martingales_of_prefix hNull hXa hXc hMa hMc q b hq hLoc hComp hqi τ hτ
    (heq.mono fun _ h t _ => h t) T K Q D hT hK hQ hD

#print axioms intrinsicScalar_stop_martingales
#print axioms intrinsicScalar_stop_martingales_of_prefix

end ExactSolIPS
