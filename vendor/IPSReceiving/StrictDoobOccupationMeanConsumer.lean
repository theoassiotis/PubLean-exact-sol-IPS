import StrictDoobActualEntranceDynamicsConsumer
import VandermondeZeroDynamicsStoppedRatesConsumer

/-! The true positive-time stopped martingale supplies the exact expected
Dynkin identity used to remove the inverse-gap cutoff at the weak start. -/

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoTimeShift
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

/-- The compact shifted martingales on continuous paths imply the expected
Dynkin identity through the same stopping times. The endpoint difference
is bounded on the physical chart, even on paths whose chart has already
stopped before the positive-time restart. -/
theorem hasVandermondeChartDynkin_of_shifted_martingales
    {N : ℕ} (ν : Measure C(ℝ≥0,Fin N → ℝ)) [IsProbabilityMeasure ν]
    (D : Coefficients) {l u : ℝ} (hlu : l ≤ u) (T : ℝ≥0)
    (hMart : ∀ (f : (Fin N → ℝ) → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      ∀ s > 0, ∀ m : ℕ,
      Martingale (vandermondeShiftedChartDynkinTest D (fun t p => p t) f l u T s m)
        (shiftedFiltration (continuousPositionFiltration (Fin N → ℝ)) s) ν) :
    HasVandermondeChartDynkin ν D (fun t p => p t) l u T := by
  intro f hf s hs m
  let Path := C(ℝ≥0,Fin N → ℝ)
  let X (t : ℝ≥0) (p : Path) := p t
  let G := continuousPositionFiltration (Fin N → ℝ)
  let τ := vandermondeChartClock X l u T
  let η := vandermondeStrictOccupationClock X τ T s m
  let V (p : Path) := f (p (η p)) - f (p (min s (η p)))
  let J (p : Path) := ∫ r in Ioc (s : ℝ) (η p : ℝ), realRepulsiveGenerator D f (p r.toNNReal)
  let U := vandermondeShiftedChartDynkinTest D X f l u T s m
  have hM : Martingale U (shiftedFiltration G s) ν := hMart f hf s hs m
  have hητ (p : Path) : η p ≤ τ p := vandermondeStrictOccupationClock_le X τ T s m p
  have hηT (p : Path) : η p ≤ T := (hητ p).trans (vandermondeChartClock_le X l u T p)
  have hXa : StronglyAdapted G X := continuousPositionFiltration_adapted
  have hXc (p : Path) : Continuous (fun t => X t p) := p.continuous
  have hStopτ : IsStoppingTime G (fun p => (τ p : WithTop ℝ≥0)) :=
    vandermondeChartClock_isStoppingTime hXa hXc l u T
  have hStopη : IsStoppingTime G (fun p => (η p : WithTop ℝ≥0)) :=
    vandermondeStrictOccupationClock_isStoppingTime hXa hXc hStopτ T s m
  have hηm : Measurable η := by
    simpa only [WithTop.untopD_coe] using hStopη.measurable'.untopD 0
  have hXjoint : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable hXc fun t => ((hXa t).mono (G.le t)).measurable
  have hVm : Measurable V :=
    (hf.continuous.measurable.comp (hXjoint.comp (hηm.prodMk measurable_id))).sub
      (hf.continuous.measurable.comp
        (hXjoint.comp ((measurable_const.min hηm).prodMk measurable_id)))
  have hBox : IsCompact {z : Fin N → ℝ | ∀ i, z i ∈ Icc l u} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨B,hB⟩ := hBox.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hVb (p : Path) : ‖V p‖ ≤ 2 * max B 0 := by
    by_cases hp : s < η p
    · have hInside (t : ℝ≥0) (ht : t ≤ η p) : ∀ i, p t i ∈ Icc l u := by
        apply mem_Icc_of_vandermondeChartSensor_nonneg hlu
        let a (t : ℝ≥0) (p : Path) := vandermondeChartSensor l u (p t)
        have ha : Continuous (fun t => a t p) := (vandermondeChartSensor_continuous l u).comp p.continuous
        have h0 : 0 < a 0 p := boundedClosedExitTime_before a T p 0
          (bot_le.trans_lt (hp.trans_le (hητ p)))
        exact closedExit_sensor_nonneg_through a T p ha h0.le t (ht.trans (hητ p))
      have hF₁ := (hB _ (hInside (η p) le_rfl)).trans (le_max_left B 0)
      have hF₀ := (hB _ (hInside (min s (η p)) (min_le_right _ _))).trans (le_max_left B 0)
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add hF₁ hF₀)
    · have he : V p = 0 := by simp [V,min_eq_right (le_of_not_gt hp)]
      rw [he,norm_zero]
      positivity
  have hVi : Integrable V ν := Integrable.of_bound hVm.aestronglyMeasurable _ (ae_of_all _ hVb)
  have hUT (p : Path) : U T p = V p - J p := by
    unfold U vandermondeShiftedChartDynkinTest
    have ht : η p ≤ s+T := (hηT p).trans le_add_self
    change (f (p (min (s+T) (η p))) - f (p (min s (η p))) -
      ∫ r in Ioc (s : ℝ) ((min (s+T) (η p) : ℝ≥0) : ℝ), realRepulsiveGenerator D f (p r.toNNReal))
      = V p - J p
    rw [min_eq_right ht]
  have hU0 (p : Path) : U 0 p = 0 := by
    change f (p (min (s+0) (η p))) - f (p (min s (η p))) -
      ∫ r in Ioc (s : ℝ) ((min (s+0) (η p) : ℝ≥0) : ℝ), realRepulsiveGenerator D f (p r.toNNReal) = 0
    rw [add_zero,sub_self,Ioc_eq_empty
      (not_lt.mpr (NNReal.coe_le_coe.mpr (min_le_left s (η p)))),setIntegral_empty,sub_zero]
  have hJφ : J = V - U T := funext fun p => by have he := hUT p; change J p = V p - U T p; linarith only [he]
  have hJi : Integrable J ν := by rw [hJφ]; exact hVi.sub (hM.integrable T)
  have hMean := hM.setIntegral_eq (show (0:ℝ≥0) ≤ T from bot_le)
    (@MeasurableSet.univ Path (shiftedFiltration G s 0))
  rw [setIntegral_univ,setIntegral_univ,show U 0 = (fun _ => 0) from funext hU0,integral_zero,
    show U T = V-J from funext hUT,integral_sub' hVi hJi] at hMean
  change (∫ p, J p ∂ν) = ∫ p, V p ∂ν
  linarith only [hMean]

#print axioms hasVandermondeChartDynkin_of_shifted_martingales

end ExactSolIPS
