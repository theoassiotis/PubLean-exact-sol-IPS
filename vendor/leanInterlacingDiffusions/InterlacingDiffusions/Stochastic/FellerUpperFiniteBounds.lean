module

public import InterlacingDiffusions.Stochastic.FellerFiniteBounds

/-! Deterministic potential and scale bounds under the finite upper
endpoint test of Appendix 6. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology Interval

namespace InterlacingDiffusions.ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

theorem fellerPotential_le_upperSigma_toReal {c k q z : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I) (hz : z ∈ I) (hqz : q ≤ z)
    (hSigma : scalarFellerUpperSigma a b I c k q < ⊤) :
    scalarFellerPotential a b c k q z ≤ (scalarFellerUpperSigma a b I c k q).toReal := by
  have h : (∫⁻ y in Icc q z, ENNReal.ofReal (scalarFellerIntegrand a b c k q y)) ≤
      scalarFellerUpperSigma a b I c k q :=
    lintegral_mono_set (fun y hy => ⟨R.ordConnected.out hq hz hy,hy.1⟩)
  simpa only [← R.ofReal_fellerPotential_upper_eq hc hk hq hz hqz,
    ENNReal.toReal_ofReal (R.fellerPotential_nonneg hc hk hq hz)] using ENNReal.toReal_mono hSigma.ne h

theorem exists_fellerPotential_bound_above_of_upperSigma_lt_top {c k q l : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I) (hl : l ∈ I)
    (hSigma : scalarFellerUpperSigma a b I c k q < ⊤) :
    ∃ M : ℝ, ∀ z ∈ I, l ≤ z → scalarFellerPotential a b c k q z ≤ M := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((R.fellerPotential_contDiffOn hc hk hq).continuousOn.mono (R.ordConnected.out hl hq))
  refine ⟨max K (scalarFellerUpperSigma a b I c k q).toReal, fun z hz hlz => ?_⟩
  rcases le_total q z with hqz | hzq
  · exact (R.fellerPotential_le_upperSigma_toReal hc hk hq hz hqz hSigma).trans (le_max_right _ _)
  · exact (le_abs_self _).trans ((hK z ⟨hlz,hzq⟩).trans (le_max_left _ _))

theorem exists_scalePrimitive_upperBound_of_upperSigma_lt_top {c k q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerUpperSigma a b I c k q < ⊤) :
    ∃ B : ℝ, ∀ z ∈ I, scalarScalePrimitive a b c k z ≤ B := by
  obtain ⟨l,p,hlq,hqp,hseg⟩ := scalar_open_interval_margin R.isOpen hq
  have hp : p ∈ I := hseg ⟨(hlq.trans hqp).le,le_rfl⟩
  let s := scalarScalePrimitive a b c k
  let M := scalarSpeedPrimitive a b c k
  let K := M p - M q
  let m := (scalarFellerUpperSigma a b I c k q).toReal
  have hK : 0 < K := sub_pos.mpr (R.speedPrimitive_strictMonoOn hc hk hq hp hqp)
  refine ⟨s p + m / K, fun z hz => ?_⟩
  rcases le_total z p with hzp | hpz
  · exact ((R.scalePrimitive_strictMonoOn hc hk).monotoneOn hz hp hzp).trans
      (le_add_of_nonneg_right (div_nonneg ENNReal.toReal_nonneg hK.le))
  have hqz := hqp.le.trans hpz
  let d := scalarScaleDensity a b c k
  let f := scalarFellerIntegrand a b c k q
  have hD : ContinuousOn d I := R.scaleDensity_continuousOn hc k
  have hF : ContinuousOn f I := (R.fellerIntegrand_contDiffOn hc hk).continuousOn
  have hIntD : IntervalIntegrable d volume p z := (hD.mono (R.ordConnected.uIcc_subset hp hz)).intervalIntegrable
  have hIntF : IntervalIntegrable f volume p z := (hF.mono (R.ordConnected.uIcc_subset hp hz)).intervalIntegrable
  have hIntF' : IntervalIntegrable f volume q p := (hF.mono (R.ordConnected.uIcc_subset hq hp)).intervalIntegrable
  have hComp : K * (∫ y in p..z, d y) ≤ ∫ y in p..z, f y := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hpz (hIntD.const_mul K) hIntF
    intro y hy
    have hy' := R.ordConnected.out hp hz hy
    have hSpeed := R.speedPrimitive_monotoneOn hc hk hp hy' hy.1
    change K * d y ≤ d y * (M y - M q)
    rw [mul_comm (d y)]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right hSpeed _) (scalarScaleDensity_pos a b c hk y).le
  have hPos : 0 ≤ ∫ y in q..p, f y := by
    apply intervalIntegral.integral_nonneg hqp.le
    intro y hy
    exact R.fellerIntegrand_nonneg hc hk hq (R.ordConnected.out hq hp hy) hy.1
  have hAdd := intervalIntegral.integral_add_adjacent_intervals hIntF' hIntF
  have hd : (∫ y in p..z, d y) = s z - s p := (R.scalePrimitive_sub hc hz hp).symm
  have hBound : K * (s z - s p) ≤ m := by
    rw [hd] at hComp
    calc
      _ ≤ (∫ y in q..p, f y) + (∫ y in p..z, f y) := hComp.trans (le_add_of_nonneg_left hPos)
      _ = scalarFellerPotential a b c k q z := hAdd
      _ ≤ m := R.fellerPotential_le_upperSigma_toReal hc hk hq hz hqz hSigma
  have hh := (le_div_iff₀ hK).mpr (by simpa only [mul_comm] using hBound)
  linarith only [hh]

end InterlacingDiffusions.ScalarDiffusionRegularOn
