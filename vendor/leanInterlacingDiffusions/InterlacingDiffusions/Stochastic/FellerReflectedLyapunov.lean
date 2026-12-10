module

public import InterlacingDiffusions.Stochastic.FellerNonarrival

/-! One-sided Feller tests which vanish before the opposing moving wall.
The compact interpolation preserves the original growth at the other end. -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology

namespace InterlacingDiffusions

/-- Lower nonarrival test, constant above the transition interval. -/
def scalarLowerFellerLyapunov (a b : ℝ → ℝ) (c k v p q z : ℝ) : ℝ :=
  (1 - scalarSmoothStep p q z) * scalarFellerPotential a b c k v z

/-- Upper nonarrival test, constant below the transition interval. -/
def scalarUpperFellerLyapunov (a b : ℝ → ℝ) (c k v p q z : ℝ) : ℝ :=
  scalarSmoothStep p q z * scalarFellerPotential a b c k v z

theorem scalarLowerFellerLyapunov_eq_potential {a b : ℝ → ℝ} {c k v p q z : ℝ}
    (hpq : p < q) (hz : z ≤ p) :
    scalarLowerFellerLyapunov a b c k v p q z = scalarFellerPotential a b c k v z := by
  rw [scalarLowerFellerLyapunov,scalarSmoothStep_zero hpq hz,sub_zero,one_mul]

theorem scalarUpperFellerLyapunov_eq_potential {a b : ℝ → ℝ} {c k v p q z : ℝ}
    (hpq : p < q) (hz : q ≤ z) :
    scalarUpperFellerLyapunov a b c k v p q z = scalarFellerPotential a b c k v z := by
  rw [scalarUpperFellerLyapunov,scalarSmoothStep_one hpq hz,one_mul]

theorem scalarLowerFellerLyapunov_eq_zero {a b : ℝ → ℝ} {c k v p q z : ℝ}
    (hpq : p < q) (hz : q ≤ z) :
    scalarLowerFellerLyapunov a b c k v p q z = 0 := by
  rw [scalarLowerFellerLyapunov,scalarSmoothStep_one hpq hz,sub_self,zero_mul]

theorem scalarUpperFellerLyapunov_eq_zero {a b : ℝ → ℝ} {c k v p q z : ℝ}
    (hpq : p < q) (hz : z ≤ p) :
    scalarUpperFellerLyapunov a b c k v p q z = 0 := by
  rw [scalarUpperFellerLyapunov,scalarSmoothStep_zero hpq hz,zero_mul]

theorem deriv_scalarLowerFellerLyapunov_eq_zero {a b : ℝ → ℝ} {c k v p q z : ℝ}
    (hpq : p < q) (hz : q < z) :
    deriv (scalarLowerFellerLyapunov a b c k v p q) z = 0 := by
  have h : scalarLowerFellerLyapunov a b c k v p q =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds hz] with y hy
    exact scalarLowerFellerLyapunov_eq_zero hpq hy.le
  rw [h.deriv_eq,deriv_const]

theorem deriv_scalarUpperFellerLyapunov_eq_zero {a b : ℝ → ℝ} {c k v p q z : ℝ}
    (hpq : p < q) (hz : z < p) :
    deriv (scalarUpperFellerLyapunov a b c k v p q) z = 0 := by
  have h : scalarUpperFellerLyapunov a b c k v p q =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [isOpen_Iio.mem_nhds hz] with y hy
    exact scalarUpperFellerLyapunov_eq_zero hpq hy.le
  rw [h.deriv_eq,deriv_const]

namespace ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
  {c k v p q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)

include R hc hk hv

theorem fellerLyapunov_contDiffOn :
    ContDiffOn ℝ 2 (scalarLowerFellerLyapunov a b c k v p q) I ∧
      ContDiffOn ℝ 2 (scalarUpperFellerLyapunov a b c k v p q) I :=
  ⟨(contDiffOn_const.sub (scalarSmoothStep_contDiff p q).contDiffOn).mul
      (R.fellerPotential_contDiffOn hc hk hv),
    (scalarSmoothStep_contDiff p q).contDiffOn.mul (R.fellerPotential_contDiffOn hc hk hv)⟩

theorem fellerLyapunov_nonneg {z : ℝ} (hz : z ∈ I) :
    0 ≤ scalarLowerFellerLyapunov a b c k v p q z ∧
      0 ≤ scalarUpperFellerLyapunov a b c k v p q z :=
  ⟨mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))
      (R.fellerPotential_nonneg hc hk hv hz),
    mul_nonneg (Real.smoothTransition.nonneg _) (R.fellerPotential_nonneg hc hk hv hz)⟩

omit hc hk hv in
private theorem generator_continuousOn_of_contDiffOn {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) :
    ContinuousOn (scalarDiffusionGenerator a b f) I := by
  have h1 : ContDiffOn ℝ 1 (deriv f) I :=
    (contDiffOn_succ_iff_deriv_of_isOpen R.isOpen).mp hf |>.2.2
  exact (R.diffusion.continuousOn.mul (h1.continuousOn_deriv_of_isOpen R.isOpen le_rfl)).add
    (R.drift.mul h1.continuousOn)

omit R hc hk hv in
private theorem generator_eq_of_eventuallyEq {f g : ℝ → ℝ} {z : ℝ}
    (h : f =ᶠ[𝓝 z] g) :
    scalarDiffusionGenerator a b f z = scalarDiffusionGenerator a b g z := by
  rw [scalarDiffusionGenerator,scalarDiffusionGenerator,h.deriv_eq,h.deriv.deriv_eq]

theorem fellerLyapunov_generator_bounded (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q) :
    ∃ C : ℝ≥0, ∀ z ∈ I,
      ‖scalarDiffusionGenerator a b (scalarLowerFellerLyapunov a b c k v p q) z‖ ≤ (C : ℝ) ∧
      ‖scalarDiffusionGenerator a b (scalarUpperFellerLyapunov a b c k v p q) z‖ ≤ (C : ℝ) := by
  have hI : Icc p q ⊆ I := R.ordConnected.out hp hq
  have hDiff := R.fellerLyapunov_contDiffOn hc hk hv (p := p) (q := q)
  obtain ⟨Cl,hl⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((R.generator_continuousOn_of_contDiffOn hDiff.1).mono hI)
  obtain ⟨Cu,hu⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((R.generator_continuousOn_of_contDiffOn hDiff.2).mono hI)
  let D : ℝ := max 1 (max Cl Cu)
  let C : ℝ≥0 := D.toNNReal
  have hCD : D ≤ (C : ℝ) := Real.le_coe_toNNReal _
  have hOne : (1 : ℝ) ≤ C := (le_max_left _ _).trans hCD
  refine ⟨C,fun z hz => ?_⟩
  by_cases hseg : z ∈ Icc p q
  · exact ⟨(hl z hseg).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hCD)),
      (hu z hseg).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hCD))⟩
  have hout : z < p ∨ q < z := by simpa only [mem_Icc,not_and_or,not_le] using hseg
  rcases hout with hzp | hqz
  · have hL : scalarLowerFellerLyapunov a b c k v p q =ᶠ[𝓝 z] scalarFellerPotential a b c k v := by
      filter_upwards [isOpen_Iio.mem_nhds hzp] with y hy
      exact scalarLowerFellerLyapunov_eq_potential hpq hy.le
    have hU : scalarUpperFellerLyapunov a b c k v p q =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hzp] with y hy
      exact scalarUpperFellerLyapunov_eq_zero hpq hy.le
    rw [generator_eq_of_eventuallyEq hL,generator_eq_of_eventuallyEq hU,
      R.fellerPotential_generator hc hk hv hz]
    exact ⟨by simpa using hOne,by simp [scalarDiffusionGenerator]⟩
  · have hL : scalarLowerFellerLyapunov a b c k v p q =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds hqz] with y hy
      exact scalarLowerFellerLyapunov_eq_zero hpq hy.le
    have hU : scalarUpperFellerLyapunov a b c k v p q =ᶠ[𝓝 z] scalarFellerPotential a b c k v := by
      filter_upwards [isOpen_Ioi.mem_nhds hqz] with y hy
      exact scalarUpperFellerLyapunov_eq_potential hpq hy.le
    rw [generator_eq_of_eventuallyEq hL,generator_eq_of_eventuallyEq hU,
      R.fellerPotential_generator hc hk hv hz]
    exact ⟨by simp [scalarDiffusionGenerator],by simpa using hOne⟩

end ScalarDiffusionRegularOn

namespace ScalarInteriorExhaustion

variable {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} (E : ScalarInteriorExhaustion I x)
  (R : ScalarDiffusionRegularOn a b I) {c k v p q : ℝ} (hc : c ∈ I) (hk : 0 < k)
  (hv : v ∈ I) (hpq : p < q)

include R hc hk hv hpq

theorem fellerLyapunov_lower_tendsto_of_lowerSigma_eq_top (hp : p ∈ I)
    (hSigma : scalarFellerLowerSigma a b I c k v = ⊤) :
    Tendsto (fun n => scalarLowerFellerLyapunov a b c k v p q (E.lower n)) atTop atTop := by
  obtain ⟨N,hN⟩ := E.covers p hp
  apply (E.fellerPotential_lower_tendsto_of_lowerSigma_eq_top R hc hk hv hSigma).congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (scalarLowerFellerLyapunov_eq_potential hpq ((E.lower_antitone hn).trans hN.1.le)).symm

theorem fellerLyapunov_upper_tendsto_of_upperSigma_eq_top (hq : q ∈ I)
    (hSigma : scalarFellerUpperSigma a b I c k v = ⊤) :
    Tendsto (fun n => scalarUpperFellerLyapunov a b c k v p q (E.upper n)) atTop atTop := by
  obtain ⟨N,hN⟩ := E.covers q hq
  apply (E.fellerPotential_upper_tendsto_of_upperSigma_eq_top R hc hk hv hSigma).congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (scalarUpperFellerLyapunov_eq_potential hpq (hN.2.le.trans (E.upper_monotone hn))).symm

end ScalarInteriorExhaustion
end InterlacingDiffusions
