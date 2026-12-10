module

public import ExactSolIPS.AnalyticHeatODE
public import ExactSolIPS.Model
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

import Mathlib.Tactic

/-! Interior Pearson coefficients supply the analytic bounds in the spatial heat recurrence. -/

@[expose] public section

open Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal

namespace ExactSolIPS

private theorem iteratedDeriv_re_ofReal_eq {V : Set ℂ} {F : ℂ → ℂ} (hV : IsOpen V)
    (hF : AnalyticOnNhd ℂ F V) (n : ℕ) :
    EqOn (iteratedDeriv n (fun x : ℝ => (F (x : ℂ)).re))
      (fun x : ℝ => (iteratedDeriv n F (x : ℂ)).re) (Complex.ofReal ⁻¹' V) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]; intro x _; rfl
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hOpen : IsOpen (Complex.ofReal ⁻¹' V) := hV.preimage Complex.continuous_ofReal
    have hLoc : iteratedDeriv n (fun x : ℝ => (F (x : ℂ)).re) =ᶠ[𝓝 x]
        (fun x : ℝ => (iteratedDeriv n F (x : ℂ)).re) := by
      filter_upwards [show ∀ᶠ y in 𝓝 x, y ∈ Complex.ofReal ⁻¹' V from hOpen.mem_nhds hx]
        with y hy
      exact ih hy
    rw [hLoc.deriv_eq]
    have hD : DifferentiableAt ℂ (iteratedDeriv n F) (x : ℂ) := by
      simpa [iteratedDeriv_eq_iterate] using ((hF _ hx).iterated_deriv n).differentiableAt
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      hD.hasDerivAt.comp_ofReal).deriv

/-- Cauchy's estimates for the real part of a holomorphic function, uniformly
over a real neighborhood of the center. -/
theorem heatLocalCoefficientFactorialBound {V : Set ℂ} {F : ℂ → ℂ} {x : ℝ}
    (hV : IsOpen V) (hF : AnalyticOnNhd ℂ F V) (hx : (x : ℂ) ∈ V) :
    ∃ ρ > 0, ∃ C ≥ 0, ∃ R > 0, ∀ n z, z ∈ ball x ρ →
      ‖iteratedDeriv n (fun a : ℝ => (F (a : ℂ)).re) z‖ ≤ C * R^n * (n.factorial : ℝ) := by
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV (x : ℂ) hx
  let ρ := ε/3
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hK : closedBall (x : ℂ) (2*ρ) ⊆ V :=
    (closedBall_subset_ball (by dsimp [ρ]; linarith)).trans hεV
  obtain ⟨D, hD⟩ := (isCompact_closedBall (x : ℂ) (2*ρ)).exists_bound_of_continuousOn
    (hF.continuousOn.mono hK)
  refine ⟨ρ, hρ, max D 0, le_max_right _ _, ρ⁻¹, inv_pos.mpr hρ, ?_⟩
  intro n z hz
  have hz' : (z : ℂ) ∈ ball (x : ℂ) ρ := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
    exact mem_ball_iff_norm.mp hz
  have hsub : closedBall (z : ℂ) ρ ⊆ closedBall (x : ℂ) (2*ρ) := by
    intro w hw
    rw [mem_closedBall] at hw ⊢
    exact (dist_triangle w (z : ℂ) (x : ℂ)).trans
      (by linarith [mem_ball.mp hz'])
  have hzV : (z : ℂ) ∈ V := hK (hsub (mem_closedBall_self hρ.le))
  have hCont : DiffContOnCl ℂ F (ball (z : ℂ) ρ) :=
    ⟨hF.differentiableOn.mono (ball_subset_closedBall.trans (hsub.trans hK)),
      hF.continuousOn.mono (closure_ball_subset_closedBall.trans (hsub.trans hK))⟩
  rw [iteratedDeriv_re_ofReal_eq hV hF n hzV]
  calc
    _ ≤ ‖iteratedDeriv n F (z : ℂ)‖ := RCLike.norm_re_le_norm (K := ℂ) _
    _ ≤ (n.factorial : ℝ) * max D 0 / ρ^n :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ hCont
        fun w hw => (hD w (hsub (sphere_subset_closedBall hw))).trans (le_max_left _ _)
    _ = _ := by rw [inv_pow, div_eq_mul_inv]; ring

private def pearsonAComplex (C : Coefficients) (z : ℂ) : ℂ :=
  C.a₂ * z^2 + C.a₁ * z + C.a₀

private def pearsonBComplex (C : Coefficients) (z : ℂ) : ℂ :=
  C.b₁ * z + C.b₀

private theorem pearsonAComplex_ofReal (C : Coefficients) (z : ℝ) :
    pearsonAComplex C z = (C.a z : ℂ) := by
  simp only [pearsonAComplex, Coefficients.a]
  push_cast
  rfl

private theorem pearsonBComplex_ofReal (C : Coefficients) (z : ℝ) :
    pearsonBComplex C z = (C.b z : ℂ) := by
  simp only [pearsonBComplex, Coefficients.b]
  push_cast
  rfl

/-- Corresponding bounds for the two Pearson coefficients obtained by
solving the spatial heat equation for the second derivative. -/
theorem pearsonRatioLocalFactorialBound (C : Coefficients) {x : ℝ} (hx : 0 < C.a x) :
    (∃ ρ > 0, ∃ A ≥ 0, ∃ R > 0, ∀ n z, z ∈ ball x ρ →
      ‖iteratedDeriv n (fun w => (C.a w)⁻¹) z‖ ≤ A * R^n * (n.factorial : ℝ)) ∧
    (∃ ρ > 0, ∃ A ≥ 0, ∃ R > 0, ∀ n z, z ∈ ball x ρ →
      ‖iteratedDeriv n (fun w => -(C.b w) / C.a w) z‖ ≤ A * R^n * (n.factorial : ℝ)) := by
  let V := {z : ℂ | pearsonAComplex C z ≠ 0}
  have hA (z : ℂ) : AnalyticAt ℂ (pearsonAComplex C) z := by unfold pearsonAComplex; fun_prop
  have hB (z : ℂ) : AnalyticAt ℂ (pearsonBComplex C) z := by unfold pearsonBComplex; fun_prop
  have hAc : Continuous (pearsonAComplex C) := continuous_iff_continuousAt.mpr
    fun z => (hA z).continuousAt
  have hV : IsOpen V := isOpen_ne_fun hAc continuous_const
  have hxV : (x : ℂ) ∈ V := by simpa [V, pearsonAComplex_ofReal] using hx.ne'
  have hα : AnalyticOnNhd ℂ (fun z => (pearsonAComplex C z)⁻¹) V :=
    fun z hz => (hA z).inv hz
  have hβ : AnalyticOnNhd ℂ (fun z => -(pearsonBComplex C z) / pearsonAComplex C z) V :=
    fun z hz => (hB z).neg.div (hA z) hz
  have hαr : (fun w : ℝ => ((pearsonAComplex C w)⁻¹).re) = (fun w => (C.a w)⁻¹) := by
    funext w
    rw [pearsonAComplex_ofReal, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hβr : (fun w : ℝ => (-(pearsonBComplex C w) / pearsonAComplex C w).re) =
      (fun w => -(C.b w) / C.a w) := by
    funext w
    rw [pearsonAComplex_ofReal, pearsonBComplex_ofReal,
      ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.ofReal_re]
  exact ⟨hαr ▸ heatLocalCoefficientFactorialBound hV hα hxV,
    hβr ▸ heatLocalCoefficientFactorialBound hV hβ hxV⟩

/-- The backward Pearson hierarchy has a Taylor radius determined by the
interior chart, coefficients and time growth rate. The radius is fixed
before choosing the profiles or the amplitude in their factorial bound. -/
theorem heatPearsonPowerSeriesOnBall_of_timeFactorial {U : Set ℝ} (hU : IsOpen U)
    (C : Coefficients) (ha : ∀ x ∈ U, 0 < C.a x)
    {x ρ R : ℝ} (hx : x ∈ U) (hρ : 0 < ρ) (hR : 0 ≤ R) :
    ∃ radius : ℝ≥0, 0 < radius ∧ (radius : ℝ) ≤ ρ ∧ ball x radius ⊆ U ∧
      ∀ {f : ℕ → ℝ → ℝ} {M : ℝ}, (∀ n, ContDiffOn ℝ 2 (f n) U) →
        (∀ n, EqOn (f (n+1))
          (fun y => C.a y * iteratedDeriv 2 (f n) y + C.b y * deriv (f n) y) U) →
        0 ≤ M → (∀ n y, y ∈ ball x ρ → ‖f n y‖ ≤ M * R^n * (n.factorial : ℝ)) →
        HasFPowerSeriesOnBall (f 0)
          (FormalMultilinearSeries.ofScalars ℝ (fun n => iteratedDeriv n (f 0) x / n.factorial))
          x radius := by
  let α : ℝ → ℝ := fun y => (C.a y)⁻¹
  let β : ℝ → ℝ := fun y => -(C.b y) / C.a y
  have haa (y : ℝ) : AnalyticAt ℝ C.a y := by unfold Coefficients.a; fun_prop
  have hba (y : ℝ) : AnalyticAt ℝ C.b y := by unfold Coefficients.b; fun_prop
  have hα : ContDiffOn ℝ ∞ α U := by
    intro y hy
    exact ((haa y).inv (ha y hy).ne').contDiffAt.contDiffWithinAt
  have hβ : ContDiffOn ℝ ∞ β U := by
    intro y hy
    exact ((hba y).neg.div (haa y) (ha y hy).ne').contDiffAt.contDiffWithinAt
  obtain ⟨⟨ρα,hρα,A,hA,Rα,hRα,hαb⟩, ⟨ρβ,hρβ,B,hB,Rβ,hRβ,hβb⟩⟩ :=
    pearsonRatioLocalFactorialBound C (ha x hx)
  obtain ⟨ρU, hρU, hρUV⟩ := Metric.isOpen_iff.mp hU x hx
  let σ := min ρ (min ρα (min ρβ ρU))
  let δ := min (σ/2) ((4*(B+1))⁻¹)
  have hσ : 0 < σ := lt_min hρ (lt_min hρα (lt_min hρβ hρU))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδσ : δ < σ := (min_le_left _ _).trans_lt (by linarith)
  have hchart : Icc (x-δ) (x+δ) ⊆ ball x σ := by
    intro y hy
    rw [mem_ball_iff_norm, Real.norm_eq_abs]
    exact (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩).trans_lt hδσ
  have hσt : σ ≤ ρ := min_le_left _ _
  have hσα : σ ≤ ρα := (min_le_right _ _).trans (min_le_left _ _)
  have hσβ : σ ≤ ρβ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσU : σ ≤ ρU := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hI : Icc (x-δ) (x+δ) ⊆ U :=
    hchart.trans ((ball_subset_ball hσU).trans hρUV)
  have hshort : B * ((x+δ)-(x-δ)) ≤ 1/2 := by
    have hL : 0 < 4*(B+1) := by positivity
    have h := mul_le_mul_of_nonneg_left (min_le_right (σ/2) ((4*(B+1))⁻¹)) hL.le
    rw [mul_inv_cancel₀ hL.ne'] at h
    nlinarith
  let S := max 1 (max R (max Rα (max Rβ (A+B))))
  have hS : 1 ≤ S := le_max_left _ _
  have hRS : R ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hRαS : Rα ≤ S := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hRβS : Rβ ≤ S := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hABS : A+B ≤ S := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  let radius : ℝ≥0 := ⟨min δ S⁻¹, (lt_min hδ (inv_pos.mpr hSpos)).le⟩
  have hradius : 0 < radius := NNReal.coe_pos.mp (lt_min hδ (inv_pos.mpr hSpos))
  have hδradius : (radius : ℝ) ≤ δ := min_le_left _ _
  have hChartRadius : (radius : ℝ) ≤ min (x-(x-δ)) (x+δ-x) :=
    le_min (by linarith) (by linarith)
  have hRadiusGrowth : S * (radius : ℝ) ≤ 1 := by
    calc
      _ ≤ S*S⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hSpos.le
      _ = 1 := mul_inv_cancel₀ hSpos.ne'
  refine ⟨radius, hradius, (hδradius.trans hδσ.le).trans hσt, ?_, ?_⟩
  · exact (ball_subset_ball (hδradius.trans hδσ.le)).trans
      ((ball_subset_ball hσU).trans hρUV)
  intro f M hf heq hM ht
  have hEq : ∀ n, EqOn (iteratedDeriv 2 (f n))
      (fun y => α y * f (n+1) y + β y * deriv (f n) y) U := by
    intro n y hy
    change iteratedDeriv 2 (f n) y = α y * f (n+1) y + β y * deriv (f n) y
    rw [heq n hy]
    dsimp [α, β]
    field_simp [(ha y hy).ne']
    ring
  refine heatPowerSeriesOnBall_of_values_on_short_interval hU hI
    ⟨by linarith, by linarith⟩ hM hA hB hS hABS hshort hf hα hβ hEq
    ?_ ?_ ?_ hradius hChartRadius hRadiusGrowth
  · intro m y hy
    exact (hαb m y (ball_subset_ball hσα (hchart hy))).trans (by gcongr)
  · intro m y hy
    exact (hβb m y (ball_subset_ball hσβ (hchart hy))).trans (by gcongr)
  · intro n y hy
    exact (ht n y (ball_subset_ball hσt (hchart hy))).trans (by gcongr)

/-- Spatial analyticity for the backward Pearson heat equation on the
interior of its real interval, as needed for arXiv:2210.12450v2, §1.1.
The input gives the time profiles as twice differentiable spatial functions,
with the exact generator recursion and local factorial bounds on their values. -/
theorem heatPearsonAnalyticAt_of_timeFactorial {U : Set ℝ} (hU : IsOpen U)
    (C : Coefficients) (ha : ∀ x ∈ U, 0 < C.a x)
    {f : ℕ → ℝ → ℝ} (hf : ∀ n, ContDiffOn ℝ 2 (f n) U)
    (heq : ∀ n, EqOn (f (n+1))
      (fun x => C.a x * iteratedDeriv 2 (f n) x + C.b x * deriv (f n) x) U)
    {x ρ M R : ℝ} (hx : x ∈ U) (hρ : 0 < ρ) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (ht : ∀ n y, y ∈ ball x ρ → ‖f n y‖ ≤ M * R^n * (n.factorial : ℝ)) :
    AnalyticAt ℝ (f 0) x := by
  obtain ⟨_, _, _, _, hPower⟩ := heatPearsonPowerSeriesOnBall_of_timeFactorial hU C ha hx hρ hR
  exact (hPower hf heq hM ht).analyticAt

end ExactSolIPS
