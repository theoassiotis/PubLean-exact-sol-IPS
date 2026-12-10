module

public import InterlacingDiffusions.Stochastic.FellerEndpoint
import Mathlib.Tactic

/-! Deterministic bounds furnished by a finite lower source Feller test. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology Interval

namespace InterlacingDiffusions.ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

theorem speedPrimitive_strictMonoOn {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) :
    StrictMonoOn (scalarSpeedPrimitive a b c k) I := by
  apply strictMonoOn_of_deriv_pos R.ordConnected.convex
  · intro z hz
    exact (R.hasDerivAt_speedPrimitive hc hz hk).continuousAt.continuousWithinAt
  · intro z hz
    have hzI := interior_subset hz
    rw [(R.hasDerivAt_speedPrimitive hc hzI hk).deriv]
    exact R.speedDensity_pos hk hzI

/-- On a lower cutoff, the finite potential computes exactly the
truncation of the original Appendix 6 `Σ` test. -/
theorem ofReal_fellerPotential_eq_lowerSigma_truncation {c k q z : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I) (hz : z ∈ I) (hzq : z ≤ q) :
    ENNReal.ofReal (scalarFellerPotential a b c k q z) =
      scalarFellerSigma a b c k q (Ioc z q) := by
  rw [R.ofReal_fellerPotential_lower_eq hc hk hq hz hzq, scalarFellerSigma]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro y _
  unfold scalarFellerIntegrand
  apply congrArg ENNReal.ofReal
  ring

/-- The positive potential is bounded below the anchor by the actual
finite lower `Σ` value. -/
theorem fellerPotential_le_lowerSigma_toReal {c k q z : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I) (hz : z ∈ I) (hzq : z ≤ q)
    (hSigma : scalarFellerLowerSigma a b I c k q < ⊤) :
    scalarFellerPotential a b c k q z ≤ (scalarFellerLowerSigma a b I c k q).toReal := by
  have h : scalarFellerSigma a b c k q (Ioc z q) ≤ scalarFellerLowerSigma a b I c k q :=
    lintegral_mono_set (fun y hy => ⟨R.ordConnected.out hz hq (Ioc_subset_Icc_self hy), hy.2⟩)
  simpa only [← R.ofReal_fellerPotential_eq_lowerSigma_truncation hc hk hq hz hzq,
    ENNReal.toReal_ofReal (R.fellerPotential_nonneg hc hk hq hz)] using ENNReal.toReal_mono hSigma.ne h

/-- A common bound for the exact generator-one potential on an interval
up to any fixed interior upper point beyond the anchor. -/
theorem exists_fellerPotential_bound_below_of_lowerSigma_lt_top {c k q u : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I) (hu : u ∈ I)
    (hSigma : scalarFellerLowerSigma a b I c k q < ⊤) :
    ∃ M : ℝ, ∀ z ∈ I, z ≤ u → scalarFellerPotential a b c k q z ≤ M := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((R.fellerPotential_contDiffOn hc hk hq).continuousOn.mono (R.ordConnected.out hq hu))
  refine ⟨max K (scalarFellerLowerSigma a b I c k q).toReal, fun z hz hzu => ?_⟩
  rcases le_total z q with hzq | hqz
  · exact (R.fellerPotential_le_lowerSigma_toReal hc hk hq hz hzq hSigma).trans (le_max_right _ _)
  · exact (le_abs_self _).trans ((hK z ⟨hqz,hzu⟩).trans (le_max_left _ _))

/-- A finite lower `Σ` bounds the source scale below. The bound uses a
positive speed increment between two strict interior anchors. -/
theorem exists_scalePrimitive_lowerBound_of_lowerSigma_lt_top {c k q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerLowerSigma a b I c k q < ⊤) :
    ∃ B : ℝ, ∀ z ∈ I, B ≤ scalarScalePrimitive a b c k z := by
  obtain ⟨p,u,hpq,hqu,hseg⟩ := scalar_open_interval_margin R.isOpen hq
  have hp : p ∈ I := hseg ⟨le_rfl,(hpq.trans hqu).le⟩
  let s := scalarScalePrimitive a b c k
  let M := scalarSpeedPrimitive a b c k
  let K := M q - M p
  let m := (scalarFellerLowerSigma a b I c k q).toReal
  have hK : 0 < K := sub_pos.mpr (R.speedPrimitive_strictMonoOn hc hk hp hq hpq)
  refine ⟨s p - m / K, fun z hz => ?_⟩
  rcases le_total p z with hpz | hzp
  · exact (sub_le_self _ (div_nonneg ENNReal.toReal_nonneg hK.le)).trans
      ((R.scalePrimitive_strictMonoOn hc hk).monotoneOn hp hz hpz)
  have hzq := hzp.trans hpq.le
  let d := scalarScaleDensity a b c k
  let f := fun y => -scalarFellerIntegrand a b c k q y
  have hD : ContinuousOn d I := R.scaleDensity_continuousOn hc k
  have hF : ContinuousOn f I := (R.fellerIntegrand_contDiffOn hc hk).continuousOn.neg
  have hIntD : IntervalIntegrable d volume z p := (hD.mono (R.ordConnected.uIcc_subset hz hp)).intervalIntegrable
  have hIntF : IntervalIntegrable f volume z p := (hF.mono (R.ordConnected.uIcc_subset hz hp)).intervalIntegrable
  have hIntF' : IntervalIntegrable f volume p q := (hF.mono (R.ordConnected.uIcc_subset hp hq)).intervalIntegrable
  have hComp : K * (∫ y in z..p, d y) ≤ ∫ y in z..p, f y := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hzp (hIntD.const_mul K) hIntF
    intro y hy
    have hy' := R.ordConnected.out hz hp hy
    have hSpeed := R.speedPrimitive_monotoneOn hc hk hy' hp hy.2
    have he : f y = (M q - M y) * d y := by unfold f scalarFellerIntegrand M d; ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left hSpeed _) (scalarScaleDensity_pos a b c hk y).le
  have hPos : 0 ≤ ∫ y in p..q, f y := by
    apply intervalIntegral.integral_nonneg hpq.le
    intro y hy
    exact neg_nonneg.mpr (R.fellerIntegrand_nonpos hc hk hq (R.ordConnected.out hp hq hy) hy.2)
  have hAdd := intervalIntegral.integral_add_adjacent_intervals hIntF hIntF'
  have hd : (∫ y in z..p, d y) = s p - s z := (R.scalePrimitive_sub hc hp hz).symm
  have hg : (∫ y in z..q, f y) = scalarFellerPotential a b c k q z := by
    rw [scalarFellerPotential, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    simp only [f, neg_neg]
  have hBound : K * (s p - s z) ≤ m := by
    rw [hd] at hComp
    calc
      _ ≤ (∫ y in z..p, f y) + (∫ y in p..q, f y) := hComp.trans (le_add_of_nonneg_right hPos)
      _ = scalarFellerPotential a b c k q z := hAdd.trans hg
      _ ≤ m := R.fellerPotential_le_lowerSigma_toReal hc hk hq hz hzq hSigma
  have hh := (le_div_iff₀ hK).mpr (by simpa only [mul_comm] using hBound)
  linarith only [hh]

end InterlacingDiffusions.ScalarDiffusionRegularOn
