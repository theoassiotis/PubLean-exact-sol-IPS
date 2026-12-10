import IntrinsicScalarStoppedConsumer
import IntrinsicVariationControlConsumer
import InterlacingDiffusions.Reflection.StieltjesStopped
import InterlacingDiffusions.Reflection.WeightedStieltjesRegulator

/-! Exact compact stopped clocks for intrinsic reflected coordinates.
The drift is a Lebesgue primitive and the regulators are actual Stieltjes
functions throughout. -/

open Filter Function MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Reflection
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {X M N A : ℝ≥0 → Ω → ℝ}

/-- The real process evaluated at a finite samplewise stop. -/
def finiteStoppedReal (X : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  X (min t (τ ω)) ω

theorem finiteStoppedReal_eq (X : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) :
    finiteStoppedReal X τ = stoppedProcess X (fun ω => (τ ω : WithTop ℝ≥0)) := by
  funext t ω
  change _ = X (min (t : WithTop ℝ≥0) (τ ω : WithTop ℝ≥0)).untopA ω
  rw [← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  rfl

theorem boundedStopped_intrinsic_martingale
    (hNull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[F 0] S)
    (hLoc : IsLocalMartingale μ F M) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂μ, Continuous (M · ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (D : ℝ≥0) (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖finiteStoppedReal M τ t ω‖ ≤ (D:ℝ)) :
    Martingale (finiteStoppedReal M τ) F μ := by
  rw [finiteStoppedReal_eq] at hMb ⊢
  exact (hLoc.stoppedProcess_of_ae_continuous_paths hMc hNull hτ).martingale_of_uniform_bound
    (StronglyAdapted.stoppedProcess_of_ae_continuous_paths hMa hMc hNull hτ) D hMb

theorem boundedStopped_intrinsic_compensatedProduct
    (hNull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[F 0] S)
    (hComp : IsLocalMartingale μ F (fun t => M t*N t-A t))
    (hMa : StronglyAdapted F M) (hNa : StronglyAdapted F N) (hAa : StronglyAdapted F A)
    (hMc : ∀ᵐ ω ∂μ, Continuous (M · ω))
    (hNc : ∀ᵐ ω ∂μ, Continuous (N · ω))
    (hAc : ∀ᵐ ω ∂μ, Continuous (A · ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (D E B : ℝ≥0)
    (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖finiteStoppedReal M τ t ω‖ ≤ (D:ℝ))
    (hNb : ∀ᵐ ω ∂μ, ∀ t, ‖finiteStoppedReal N τ t ω‖ ≤ (E:ℝ))
    (hAb : ∀ᵐ ω ∂μ, ∀ t, ‖finiteStoppedReal A τ t ω‖ ≤ (B:ℝ)) :
    Martingale (fun t => finiteStoppedReal M τ t * finiteStoppedReal N τ t -
      finiteStoppedReal A τ t) F μ := by
  let G (t : ℝ≥0) := M t*N t-A t
  have hGa : StronglyAdapted F G := fun t => ((hMa t).mul (hNa t)).sub (hAa t)
  have hGc : ∀ᵐ ω ∂μ, Continuous (G · ω) := by
    filter_upwards [hMc,hNc,hAc] with ω hm hn ha
    exact (hm.mul hn).sub ha
  have hGb : ∀ᵐ ω ∂μ, ∀ t, ‖finiteStoppedReal G τ t ω‖ ≤ ((D*E+B : ℝ≥0):ℝ) := by
    filter_upwards [hMb,hNb,hAb] with ω hm hn ha t
    change ‖finiteStoppedReal M τ t ω*finiteStoppedReal N τ t ω-finiteStoppedReal A τ t ω‖ ≤ _
    have h := (norm_sub_le _ _).trans
      (add_le_add ((norm_mul _ _).le.trans (mul_le_mul (hm t) (hn t) (norm_nonneg _) D.coe_nonneg)) (ha t))
    simpa only [NNReal.coe_add,NNReal.coe_mul] using h
  exact boundedStopped_intrinsic_martingale hNull hComp hGa hGc hτ (D*E+B) hGb

omit [IsProbabilityMeasure μ] in
/-- A path of bounded Lebesgue rate through a deterministic cap has
bounded total variation on every chronological grid. -/
theorem HasBoundedMeshVariation.of_capped_rate
    (g : ℝ≥0 → Ω → ℝ) (T D : ℝ≥0)
    (hInt : ∀ ω s t, IntervalIntegrable (fun r : ℝ => g r.toNNReal ω) volume s t)
    (hBound : ∀ ω t, ‖g t ω‖ ≤ (D:ℝ)) (hZero : ∀ ω t, T < t → g t ω = 0) :
    HasBoundedMeshVariation μ (vandermondeTimePrimitive g) (D*T) := by
  apply ae_of_all
  intro ω q hq n
  let σ (j : ℕ) := min (q j) T
  let d (r : ℝ) := g r.toNNReal ω
  have hh (t : ℝ≥0) : vandermondeTimePrimitive g t ω = vandermondeTimePrimitive g (min t T) ω := by
    by_cases h : t ≤ T
    · rw [min_eq_left h]
    rw [min_eq_right (le_of_not_ge h)]
    have h' : (T : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (le_of_not_ge h)
    unfold vandermondeTimePrimitive
    rw [intervalIntegral.integral_of_le t.coe_nonneg,intervalIntegral.integral_of_le T.coe_nonneg]
    have he : d = (Iic (T : ℝ)).indicator d := by
      funext r
      by_cases hr : r ∈ Iic (T:ℝ)
      · exact (indicator_of_mem hr d).symm
      · rw [indicator_of_notMem hr d]
        exact hZero ω _ (lt_of_not_ge (fun hh => hr (Real.toNNReal_le_iff_le_coe.mp hh)))
    change (∫ r in Ioc 0 (t:ℝ), d r) = ∫ r in Ioc 0 (T:ℝ), d r
    calc
      _ = ∫ r in Ioc 0 (t:ℝ), (Iic (T:ℝ)).indicator d r :=
        setIntegral_congr_fun measurableSet_Ioc (fun r _ => congrFun he r)
      _ = _ := by rw [setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic,min_eq_right h']
  have hσ : Monotone σ := fun _ _ h => min_le_min (hq h) le_rfl
  have hEq (t : ℝ≥0) : vandermondeTimePrimitive g t ω = timeIntegralPrimitive d t :=
    intervalIntegral.integral_of_le t.coe_nonneg
  simp only [hh (q _), hEq]
  change (∑ j ∈ Finset.range n, |timeIntegralPrimitive d (σ (j+1)) -
      timeIntegralPrimitive d (σ j)|) ≤ _
  apply (timeIntegralPrimitive_mesh_variation_le d (hInt ω) σ hσ n).trans
  rw [← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr (hσ (Nat.zero_le _)))]
  have hB := intervalIntegral.norm_integral_le_of_norm_le_const (a := (σ 0:ℝ)) (b := (σ n:ℝ))
    (C := (D:ℝ)) (f := fun r => |d r|) (fun r _ => by
      simpa only [d,Real.norm_eq_abs,abs_abs] using hBound ω r.toNNReal)
  have hpositive : 0 ≤ (∫ r in (σ 0:ℝ)..(σ n:ℝ), |d r|) :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr (hσ (Nat.zero_le _))) (fun _ _ => abs_nonneg _)
  rw [Real.norm_of_nonneg hpositive,abs_of_nonneg (sub_nonneg.mpr
    (NNReal.coe_le_coe.mpr (hσ (Nat.zero_le _))))] at hB
  apply hB.trans
  rw [NNReal.coe_mul]
  apply mul_le_mul_of_nonneg_left _ D.coe_nonneg
  exact (sub_le_self _ (σ 0).coe_nonneg).trans (NNReal.coe_le_coe.mpr (min_le_right _ _))

omit [IsProbabilityMeasure μ] in
/-- A Stieltjes primitive with bounded continuous nonnegative weight has
total variation bounded by the weight times the regulator's total mass. -/
theorem HasBoundedMeshVariation.of_stieltjes_weight
    (k : Ω → StieltjesFunction ℝ≥0) (hk : ∀ ω, Continuous (k ω))
    (w : ℝ≥0 → Ω → ℝ) (hw : ∀ ω, Continuous (w · ω)) (H D : ℝ≥0)
    (hw₀ : ∀ ω t, 0 ≤ w t ω) (hwB : ∀ ω t, ‖w t ω‖ ≤ (H:ℝ))
    (hkB : ∀ ω t, k ω t-k ω 0 ≤ (D:ℝ)) :
    HasBoundedMeshVariation μ (fun t ω => stieltjesPrimitive (k ω) (w · ω) t) (H*D) := by
  apply HasBoundedMeshVariation.of_monotone
  apply ae_of_all
  intro ω
  let K := weightedStieltjesRegulator (k ω) (hk ω) (w · ω) (hw ω) (hw₀ ω)
  refine ⟨K.mono,fun t => ?_⟩
  have h := norm_stieltjesPrimitive_increment_le (k ω) (hw ω).continuousOn
    (show (0:ℝ≥0) ≤ t from bot_le) le_rfl (C := (H:ℝ)) (fun r _ => hwB ω r)
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact h.trans (mul_le_mul_of_nonneg_left (hkB ω t) H.coe_nonneg)

#print axioms boundedStopped_intrinsic_compensatedProduct
#print axioms HasBoundedMeshVariation.of_capped_rate
#print axioms HasBoundedMeshVariation.of_stieltjes_weight

end ExactSolIPS
