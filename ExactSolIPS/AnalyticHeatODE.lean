module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Convex.Topology

import Mathlib.Tactic

/-! A factorial majorant for the spatial derivatives of a one-dimensional heat equation. -/

@[expose] public section

open Set Filter Metric
open scoped Topology ContDiff NNReal ENNReal

namespace ExactSolIPS

private theorem choose_factorial_product_le {m k d : ℕ} (hkm : k ≤ m) (hmd : m ≤ d) :
    (m.choose k : ℝ) * (k.factorial : ℝ) * ((d-k).factorial : ℝ) ≤ (d.factorial : ℝ) := by
  have hchoose : m.choose k ≤ d.choose k := Nat.choose_mono k hmd
  have h := Nat.mul_le_mul_right ((d-k).factorial) (Nat.mul_le_mul_right k.factorial hchoose)
  rw [Nat.choose_mul_factorial_mul_factorial (hkm.trans hmd)] at h
  exact_mod_cast h

private theorem norm_iteratedDeriv_mul_le_factorial {g h : ℝ → ℝ} {x : ℝ}
    {C A R : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hR : 0 ≤ R) {m d : ℕ} (hmd : m ≤ d)
    (hg : ContDiffAt ℝ m g x) (hh : ContDiffAt ℝ m h x)
    (hgb : ∀ k ≤ m, ‖iteratedDeriv k g x‖ ≤ C * R^k * (k.factorial : ℝ))
    (hhb : ∀ k ≤ m, ‖iteratedDeriv (m-k) h x‖ ≤
      A * R^(d-k) * ((d-k).factorial : ℝ)) :
    ‖iteratedDeriv m (fun y => g y * h y) x‖ ≤
      (m+1 : ℕ) * (C * A * R^d * (d.factorial : ℝ)) := by
  rw [iteratedDeriv_fun_mul hg hh]
  calc
    ‖∑ k ∈ Finset.range (m+1),
        (m.choose k : ℝ) * iteratedDeriv k g x * iteratedDeriv (m-k) h x‖ ≤
        ∑ k ∈ Finset.range (m+1),
          ‖(m.choose k : ℝ) * iteratedDeriv k g x * iteratedDeriv (m-k) h x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (m+1), C * A * R^d * (d.factorial : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc
        ‖(m.choose k : ℝ) * iteratedDeriv k g x * iteratedDeriv (m-k) h x‖ ≤
            (m.choose k : ℝ) * (C * R^k * (k.factorial : ℝ)) *
              (A * R^(d-k) * ((d-k).factorial : ℝ)) := by
          simp only [norm_mul, Real.norm_natCast]
          gcongr
          · exact hgb k hkm
          · exact hhb k hkm
        _ = C * A * R^d * ((m.choose k : ℝ) * (k.factorial : ℝ) *
              ((d-k).factorial : ℝ)) := by
          have hpow : R^k * R^(d-k) = R^d := by
            rw [← pow_add, Nat.add_sub_of_le (hkm.trans hmd)]
          calc
            _ = C * A * (R^k * R^(d-k)) * ((m.choose k : ℝ) * (k.factorial : ℝ) *
                ((d-k).factorial : ℝ)) := by ring
            _ = _ := by rw [hpow]
        _ ≤ _ := mul_le_mul_of_nonneg_left (choose_factorial_product_le hkm hmd) (by positivity)
    _ = _ := by simp [nsmul_eq_mul]

/-- In the one-dimensional backward heat equation, a factorial majorant for time
derivatives and their first spatial derivatives propagates to every spatial
derivative. The assumed identity is the solved spatial equation
`f_n'' = α f_(n+1) + β f_n'` on the open interior `U`. -/
theorem heatSpatialFactorialBound {U s : Set ℝ} {f : ℕ → ℝ → ℝ} {α β : ℝ → ℝ}
    {A Cα Cβ R : ℝ} (hU : IsOpen U) (hs : s ⊆ U) (hA : 0 ≤ A)
    (hα₀ : 0 ≤ Cα) (hβ₀ : 0 ≤ Cβ) (hR : 0 ≤ R) (hcoef : Cα+Cβ ≤ R)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hα : ContDiffOn ℝ ∞ α U)
    (hβ : ContDiffOn ℝ ∞ β U)
    (heq : ∀ n, EqOn (iteratedDeriv 2 (f n))
      (fun x => α x * f (n+1) x + β x * deriv (f n) x) U)
    (hαb : ∀ m x, x ∈ s → ‖iteratedDeriv m α x‖ ≤ Cα * R^m * (m.factorial : ℝ))
    (hβb : ∀ m x, x ∈ s → ‖iteratedDeriv m β x‖ ≤ Cβ * R^m * (m.factorial : ℝ))
    (hzero : ∀ n x, x ∈ s → ‖f n x‖ ≤ A * R^n * (n.factorial : ℝ))
    (hone : ∀ n x, x ∈ s → ‖deriv (f n) x‖ ≤ A * R^(n+1) * ((n+1).factorial : ℝ)) :
    ∀ m n x, x ∈ s → ‖iteratedDeriv m (f n) x‖ ≤ A * R^(n+m) * ((n+m).factorial : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n x hx
    rcases m with _ | _ | m
    · simpa only [iteratedDeriv_zero, Nat.add_zero] using hzero n x hx
    · simpa only [Nat.zero_add, iteratedDeriv_one] using hone n x hx
    have hxU : x ∈ U := hs hx
    have hfa (j : ℕ) : ContDiffAt ℝ ∞ (f j) x := (hf j).contDiffAt (hU.mem_nhds hxU)
    have hαa : ContDiffAt ℝ m α x := (hα.contDiffAt (hU.mem_nhds hxU)).of_le (by simp)
    have hβa : ContDiffAt ℝ m β x := (hβ.contDiffAt (hU.mem_nhds hxU)).of_le (by simp)
    have hfn : ContDiffAt ℝ m (f (n+1)) x := (hfa (n+1)).of_le (by simp)
    have hdn : ContDiffAt ℝ m (deriv (f n)) x := (hfa n).derivWithin (by simp)
    let d := n+m+1
    have hmd : m ≤ d := by dsimp [d]; omega
    have h1 := norm_iteratedDeriv_mul_le_factorial hα₀ hA hR hmd hαa hfn
      (fun k _ => hαb k x hx) fun k hk => by
        have h := ih (m-k) (by omega) (n+1) x hx
        rwa [show n+1+(m-k) = d-k by dsimp [d]; omega] at h
    have h2 := norm_iteratedDeriv_mul_le_factorial hβ₀ hA hR hmd hβa hdn
      (fun k _ => hβb k x hx) fun k hk => by
        rw [← iteratedDeriv_succ']
        have h := ih (m-k+1) (by omega) n x hx
        rwa [show n+(m-k+1) = d-k by dsimp [d]; omega] at h
    have hEq : iteratedDeriv (m+2) (f n) x =
        iteratedDeriv m (fun y => α y * f (n+1) y) x +
        iteratedDeriv m (fun y => β y * deriv (f n) y) x := by
      rw [show m+2 = (m+1)+1 by omega, iteratedDeriv_succ', iteratedDeriv_succ']
      have hEvent : iteratedDeriv 2 (f n) =ᶠ[𝓝 x]
          (fun y => α y * f (n+1) y + β y * deriv (f n) y) :=
        by
          filter_upwards [show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hxU] with y hy
          exact heq n hy
      have hD := hEvent.iteratedDeriv_eq m
      rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero] at hD
      rw [hD, iteratedDeriv_fun_add (hαa.mul hfn) (hβa.mul hdn)]
    rw [hEq]
    calc
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = (m+1 : ℕ) * (Cα+Cβ) * (A * R^d * (d.factorial : ℝ)) := by ring
      _ ≤ (d+1 : ℕ) * R * (A * R^d * (d.factorial : ℝ)) := by
        gcongr
      _ = _ := by
        rw [show n+(m+2) = d+1 by dsimp [d]; omega, Nat.factorial_succ d, pow_succ R d]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring

/-- Uniform factorial derivative estimates on a real ball give a convergent
Taylor series with the indicated coefficients at its center. -/
theorem heatPowerSeriesOnBall_of_factorial_derivatives {f : ℝ → ℝ} {x ρ A R : ℝ}
    {r : ℝ≥0} (hr : 0 < r) (hrρ : (r : ℝ) ≤ ρ) (hR : 0 < R)
    (hRr : R * (r : ℝ) ≤ 1) (hA : 0 ≤ A)
    (hf : ContDiffOn ℝ ∞ f (ball x ρ))
    (h : ∀ n z, z ∈ ball x ρ → ‖iteratedDeriv n f z‖ ≤ A * R^n * (n.factorial : ℝ)) :
    HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℝ (fun n => iteratedDeriv n f x / n.factorial)) x r := by
  let c : ℕ → ℝ := fun n => iteratedDeriv n f x / n.factorial
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hx : x ∈ ball x ρ := mem_ball_self ((NNReal.coe_pos.mpr hr).trans_le hrρ)
  have hb : ∀ n, ‖p n‖ ≤ A * R^n := by
    intro n
    rw [show p = FormalMultilinearSeries.ofScalars ℝ c from rfl,
      FormalMultilinearSeries.ofScalars_norm]
    simp only [c, norm_div, Real.norm_natCast]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mpr (h n x hx)
  have hRad : (r : ℝ≥0∞) ≤ p.radius := p.le_radius_of_bound A fun n => by
    calc
      ‖p n‖ * (r : ℝ)^n ≤ (A * R^n) * (r : ℝ)^n :=
        mul_le_mul_of_nonneg_right (hb n) (by positivity)
      _ = A * (R * (r : ℝ))^n := by rw [mul_pow]; ring
      _ ≤ A := by
        simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hRr) hA
  have hr' : 0 < (r : ℝ≥0∞) := ENNReal.coe_pos.mpr hr
  refine ⟨hRad, hr', fun {y} hy => ?_⟩
  have hs := (p.hasFPowerSeriesOnBall (hr'.trans_le hRad)).hasSum
    ((Metric.eball_subset_eball hRad) hy)
  rw [zero_add] at hs
  by_cases hyzero : y = 0
  · subst y
    change HasSum _ (FormalMultilinearSeries.ofScalarsSum c (0 : ℝ)) at hs
    rw [FormalMultilinearSeries.ofScalarsSum_zero,
      show c 0 = f x by simp [c, iteratedDeriv_zero]] at hs
    simpa only [smul_eq_mul, mul_one, add_zero] using hs
  have hyR : ‖y‖ < (r : ℝ) := by
    simpa only [Metric.eball_coe, mem_ball_iff_norm, sub_zero] using hy
  have hlt : R * ‖y‖ < 1 := (mul_lt_mul_of_pos_left hyR hR).trans_le hRr
  have hx' : x + y ∈ ball x ρ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact hyR.trans_le hrρ
  have hne : x ≠ x + y := by
    intro he
    exact hyzero (by linarith)
  have hseg : uIcc x (x+y) ⊆ ball x ρ := (convex_ball x ρ).ordConnected.uIcc_subset hx hx'
  have hTaylor (n : ℕ) :
      taylorWithinEval f n (uIcc x (x+y)) x (x+y) =
        ∑ k ∈ Finset.range (n+1), p k (fun _ => y) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      ((hf.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp)) left_mem_uIcc]
    simp only [add_sub_cancel_left, p, c, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    ring
  have hErr (n : ℕ) : ‖(∑ k ∈ Finset.range (n+1), p k (fun _ => y)) - f (x+y)‖ ≤
      A * (R * ‖y‖)^(n+1) := by
    rw [← hTaylor n, norm_sub_rev]
    have hf' : ContDiffOn ℝ (↑(n+1 : ℕ)) f (uIcc x (x+y)) :=
      (hf.mono hseg).of_le (by simp)
    obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hf'
    rw [hrem, add_sub_cancel_left, norm_div, norm_mul, norm_pow, Real.norm_natCast]
    calc
      _ ≤ (A * R^(n+1) * ((n+1).factorial : ℝ)) * ‖y‖^(n+1) / ((n+1).factorial : ℝ) := by
        gcongr
        exact h (n+1) ξ (hseg (uIoo_subset_uIcc_self hξ))
      _ = _ := by
        rw [mul_pow]
        field_simp [Nat.factorial_ne_zero]
  have hzero : Tendsto (fun n : ℕ => A * (R * ‖y‖)^(n+1)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).comp
      (tendsto_add_atTop_nat 1)).const_mul A
  have hLimit : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n+1), p k (fun _ => y)) atTop
      (𝓝 (f (x+y))) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _) hErr hzero
  have hEq : p.sum y = f (x+y) := tendsto_nhds_unique
    (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) hLimit
  exact hEq ▸ hs

/-- Local factorial estimates imply analyticity in the real variable. -/
theorem heatAnalyticAt_of_factorial_derivatives {f : ℝ → ℝ} {x ρ A R : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (hA : 0 ≤ A) (hf : ContDiffOn ℝ ∞ f (ball x ρ))
    (h : ∀ n z, z ∈ ball x ρ → ‖iteratedDeriv n f z‖ ≤ A * R^n * (n.factorial : ℝ)) :
    AnalyticAt ℝ f x := by
  let r : ℝ≥0 := ⟨min ρ R⁻¹, (lt_min hρ (inv_pos.mpr hR)).le⟩
  have hr : 0 < r := NNReal.coe_pos.mp (lt_min hρ (inv_pos.mpr hR))
  have hRr : R * (r : ℝ) ≤ 1 := by
    calc
      _ ≤ R * R⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le
      _ = 1 := mul_inv_cancel₀ hR.ne'
  exact (heatPowerSeriesOnBall_of_factorial_derivatives hr (min_le_left _ _) hR hRr hA hf h).analyticAt

/-- On a sufficiently short interval, a first-derivative term in a second-order
ODE can be absorbed into a bound for the derivative itself. -/
theorem norm_deriv_le_of_short_ODE_interval {U : Set ℝ} {g : ℝ → ℝ} {l r B W F : ℝ}
    (hU : IsOpen U) (hI : Icc l r ⊆ U) (hlr : l < r)
    (hB : 0 ≤ B) (hF : 0 ≤ F) (hshort : B*(r-l) ≤ 1/2)
    (hg : ContDiffOn ℝ 2 g U) (hw : ∀ z ∈ Icc l r, ‖g z‖ ≤ W)
    (hf : ∀ z ∈ Icc l r, ‖deriv (deriv g) z‖ ≤ F + B * ‖deriv g z‖) :
    ∀ z ∈ Icc l r, ‖deriv g z‖ ≤ 4*W/(r-l) + 2*F*(r-l) := by
  have hl : l ∈ Icc l r := left_mem_Icc.mpr hlr.le
  have hr : r ∈ Icc l r := right_mem_Icc.mpr hlr.le
  have hp : 0 < r-l := sub_pos.mpr hlr
  have hdg : ContDiffOn ℝ 1 (deriv g) U := hg.deriv_of_isOpen hU (by norm_num)
  have hd : ∀ z ∈ Icc l r, DifferentiableAt ℝ (deriv g) z := fun z hz =>
    ((hdg.contDiffAt (hU.mem_nhds (hI hz))).differentiableAt (by norm_num))
  obtain ⟨c, hc, hcs⟩ := exists_deriv_eq_slope g hlr (hg.continuousOn.mono hI)
    ((hg.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans hI))
  have hc' : c ∈ Icc l r := Ioo_subset_Icc_self hc
  have hboundc : ‖deriv g c‖ ≤ 2*W/(r-l) := by
    rw [hcs, norm_div, Real.norm_eq_abs (r-l), abs_of_pos hp]
    apply div_le_div_of_nonneg_right _ hp.le
    exact (norm_sub_le _ _).trans (by linarith [hw r hr, hw l hl])
  obtain ⟨v, hv, hvmax⟩ := isCompact_Icc.exists_isMaxOn ⟨l, hl⟩
    (hdg.continuousOn.norm.mono hI)
  let M := ‖deriv g v‖
  have hM₀ : 0 ≤ M := norm_nonneg _
  have hM : ∀ z ∈ Icc l r, ‖deriv g z‖ ≤ M := fun z hz => hvmax hz
  have hDD : ∀ z ∈ Icc l r, ‖deriv (deriv g) z‖ ≤ F + B*M := fun z hz =>
    (hf z hz).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hM z hz) hB) F)
  have hdiff := Convex.norm_image_sub_le_of_norm_deriv_le hd hDD (convex_Icc l r) hc' hv
  have hdist : ‖v-c‖ ≤ r-l := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hv.1, hc'.2], by linarith [hv.2, hc'.1]⟩
  have hMf : M ≤ (F+B*M)*(r-l) + 2*W/(r-l) := by
    calc
      M = ‖(deriv g v - deriv g c) + deriv g c‖ := by simp [M]
      _ ≤ ‖deriv g v - deriv g c‖ + ‖deriv g c‖ := norm_add_le _ _
      _ ≤ _ := add_le_add
        (hdiff.trans (mul_le_mul_of_nonneg_left hdist (by positivity))) hboundc
  have hBM : (B*(r-l))*M ≤ (1/2)*M := mul_le_mul_of_nonneg_right hshort hM₀
  intro z hz
  refine (hM z hz).trans ?_
  linarith [show 4*W/(r-l) = 2*(2*W/(r-l)) by ring,
    show (F+B*M)*(r-l) = F*(r-l)+(B*(r-l))*M by ring]

/-- The spatial recurrence bootstraps simultaneous twice differentiable
profiles to smooth profiles in the open interior. -/
theorem heatProfiles_contDiffOn {U : Set ℝ} {f : ℕ → ℝ → ℝ} {α β : ℝ → ℝ}
    (hU : IsOpen U) (hf : ∀ n, ContDiffOn ℝ 2 (f n) U)
    (hα : ContDiffOn ℝ ∞ α U) (hβ : ContDiffOn ℝ ∞ β U)
    (heq : ∀ n, EqOn (iteratedDeriv 2 (f n))
      (fun x => α x * f (n+1) x + β x * deriv (f n) x) U) :
    ∀ n, ContDiffOn ℝ ∞ (f n) U := by
  have hd (n : ℕ) : DifferentiableOn ℝ (f n) U := (hf n).differentiableOn (by norm_num)
  have hdd (n : ℕ) : DifferentiableOn ℝ (deriv (f n)) U :=
    ((hf n).deriv_of_isOpen hU (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableOn (by norm_num)
  have hnat (k : ℕ) : ∀ n, ContDiffOn ℝ (↑(k+2 : ℕ)) (f n) U := by
    induction k with
    | zero => exact hf
    | succ k ih =>
      intro n
      have hα' : ContDiffOn ℝ (↑(k+1 : ℕ)) α U := hα.of_le (by simp)
      have hβ' : ContDiffOn ℝ (↑(k+1 : ℕ)) β U := hβ.of_le (by simp)
      have fS : ContDiffOn ℝ (↑(k+1 : ℕ)) (f (n+1)) U := (ih _).of_le (by norm_cast; omega)
      have Df : ContDiffOn ℝ (↑(k+1 : ℕ)) (deriv (f n)) U :=
        (ih n).deriv_of_isOpen hU (by norm_cast)
      have DDf : ContDiffOn ℝ (↑(k+1 : ℕ)) (deriv (deriv (f n))) U := by
        apply ((hα'.mul fS).add (hβ'.mul Df)).congr
        intro y hy
        simpa only [iteratedDeriv_succ', iteratedDeriv_zero] using heq n hy
      have hd' : ContDiffOn ℝ ((↑(k+1 : ℕ) : ℕ∞ω)+1) (deriv (f n)) U :=
        (contDiffOn_succ_iff_deriv_of_isOpen hU).mpr ⟨hdd n, by simp, DDf⟩
      have hr : ContDiffOn ℝ ((↑(k+1 : ℕ) : ℕ∞ω)+1+1) (f n) U :=
        (contDiffOn_succ_iff_deriv_of_isOpen hU).mpr ⟨hd n, by simp, hd'⟩
      convert hr using 1
      norm_cast
  intro n
  exact contDiffOn_infty.mpr fun k => (hnat k n).of_le (by norm_cast; omega)

/-- On a short chart, factorial bounds on the values of the time profiles
already imply the mixed factorial bounds, even when the original profiles
are only twice differentiable in space. -/
theorem heatSpatialFactorialBound_of_values_on_short_interval
    {U : Set ℝ} {f : ℕ → ℝ → ℝ} {α β : ℝ → ℝ} {l r M Cα Cβ R : ℝ}
    (hU : IsOpen U) (hI : Icc l r ⊆ U) (hlr : l < r) (hM : 0 ≤ M)
    (hα₀ : 0 ≤ Cα) (hβ₀ : 0 ≤ Cβ) (hR : 1 ≤ R) (hcoef : Cα+Cβ ≤ R)
    (hshort : Cβ*(r-l) ≤ 1/2)
    (hf : ∀ n, ContDiffOn ℝ 2 (f n) U) (hα : ContDiffOn ℝ ∞ α U)
    (hβ : ContDiffOn ℝ ∞ β U)
    (heq : ∀ n, EqOn (iteratedDeriv 2 (f n))
      (fun x => α x * f (n+1) x + β x * deriv (f n) x) U)
    (hαb : ∀ m x, x ∈ Icc l r → ‖iteratedDeriv m α x‖ ≤ Cα * R^m * (m.factorial : ℝ))
    (hβb : ∀ m x, x ∈ Icc l r → ‖iteratedDeriv m β x‖ ≤ Cβ * R^m * (m.factorial : ℝ))
    (hzero : ∀ n x, x ∈ Icc l r → ‖f n x‖ ≤ M * R^n * (n.factorial : ℝ)) :
    ∃ A ≥ 0, ∀ m n x, x ∈ Icc l r →
      ‖iteratedDeriv m (f n) x‖ ≤ A * R^(n+m) * ((n+m).factorial : ℝ) := by
  let K := 4/(r-l) + 2*Cα*(r-l)
  let A := M * max 1 K
  have hL : 0 < r-l := sub_pos.mpr hlr
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hA : 0 ≤ A := mul_nonneg hM (zero_le_one.trans (le_max_left _ _))
  have hMA : M ≤ A := by simpa [A] using mul_le_mul_of_nonneg_left (le_max_left 1 K) hM
  have hKA : M * K ≤ A := mul_le_mul_of_nonneg_left (le_max_right _ _) hM
  refine ⟨A, hA, heatSpatialFactorialBound hU hI hA hα₀ hβ₀ hR₀ hcoef
    (heatProfiles_contDiffOn hU hf hα hβ heq) hα hβ heq hαb hβb ?_ ?_⟩
  · intro n x hx
    exact (hzero n x hx).trans (by gcongr)
  · intro n x hx
    let W := M * R^n * (n.factorial : ℝ)
    let S := M * R^(n+1) * ((n+1).factorial : ℝ)
    have hS : 0 ≤ S := by dsimp [S]; positivity
    have hWS : W ≤ S := by
      dsimp only [W, S]
      gcongr <;> omega
    have hderiv := norm_deriv_le_of_short_ODE_interval hU hI hlr hβ₀
      (mul_nonneg hα₀ hS) hshort (hf n) (hzero n) (fun z hz => by
        have hαz : ‖α z‖ ≤ Cα := by simpa [iteratedDeriv_zero] using hαb 0 z hz
        have hβz : ‖β z‖ ≤ Cβ := by simpa [iteratedDeriv_zero] using hβb 0 z hz
        have hEq : deriv (deriv (f n)) z = α z * f (n+1) z + β z * deriv (f n) z := by
          simpa only [iteratedDeriv_succ', iteratedDeriv_zero] using heq n (hI hz)
        rw [hEq]
        calc
          _ ≤ ‖α z * f (n+1) z‖ + ‖β z * deriv (f n) z‖ := norm_add_le _ _
          _ ≤ _ := by
            simp only [norm_mul]
            gcongr
            exact hzero (n+1) z hz) x hx
    calc
      _ ≤ 4*W/(r-l) + 2*(Cα*S)*(r-l) := hderiv
      _ ≤ 4*S/(r-l) + 2*(Cα*S)*(r-l) := by gcongr
      _ = (M * K) * R^(n+1) * ((n+1).factorial : ℝ) := by dsimp [K, S]; ring
      _ ≤ _ := by gcongr

/-- The mixed factorial estimate supplies a Taylor series on any radius
bounded by the chart margin and the reciprocal growth constant. -/
theorem heatPowerSeriesOnBall_of_values_on_short_interval
    {U : Set ℝ} {f : ℕ → ℝ → ℝ} {α β : ℝ → ℝ} {l r x M Cα Cβ R : ℝ}
    (hU : IsOpen U) (hI : Icc l r ⊆ U) (hx : x ∈ Ioo l r) (hM : 0 ≤ M)
    (hα₀ : 0 ≤ Cα) (hβ₀ : 0 ≤ Cβ) (hR : 1 ≤ R) (hcoef : Cα+Cβ ≤ R)
    (hshort : Cβ*(r-l) ≤ 1/2)
    (hf : ∀ n, ContDiffOn ℝ 2 (f n) U) (hα : ContDiffOn ℝ ∞ α U)
    (hβ : ContDiffOn ℝ ∞ β U)
    (heq : ∀ n, EqOn (iteratedDeriv 2 (f n))
      (fun x => α x * f (n+1) x + β x * deriv (f n) x) U)
    (hαb : ∀ m x, x ∈ Icc l r → ‖iteratedDeriv m α x‖ ≤ Cα * R^m * (m.factorial : ℝ))
    (hβb : ∀ m x, x ∈ Icc l r → ‖iteratedDeriv m β x‖ ≤ Cβ * R^m * (m.factorial : ℝ))
    (hzero : ∀ n x, x ∈ Icc l r → ‖f n x‖ ≤ M * R^n * (n.factorial : ℝ)) :
    ∀ {radius : ℝ≥0}, 0 < radius → (radius : ℝ) ≤ min (x-l) (r-x) →
      R * (radius : ℝ) ≤ 1 →
      HasFPowerSeriesOnBall (f 0)
        (FormalMultilinearSeries.ofScalars ℝ (fun n => iteratedDeriv n (f 0) x / n.factorial))
        x radius := by
  intro radius hradius hradiusChart hradiusGrowth
  obtain ⟨A, hA, hderiv⟩ := heatSpatialFactorialBound_of_values_on_short_interval
    hU hI (hx.1.trans hx.2) hM hα₀ hβ₀ hR hcoef hshort hf hα hβ heq hαb hβb hzero
  let ρ := min (x-l) (r-x)
  have hs : ball x ρ ⊆ Icc l r := by
    intro y hy
    rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_lt] at hy
    exact ⟨by linarith [min_le_left (x-l) (r-x), hy.1],
      by linarith [min_le_right (x-l) (r-x), hy.2]⟩
  refine heatPowerSeriesOnBall_of_factorial_derivatives hradius hradiusChart
    (zero_lt_one.trans_le hR) hradiusGrowth hA
    ((heatProfiles_contDiffOn hU hf hα hβ heq 0).mono (hs.trans hI)) ?_
  intro n y hy
  simpa only [Nat.zero_add] using hderiv n 0 y (hs hy)

/-- Fixed-time real analyticity at an interior point of a chart on which the
backward heat profiles have uniform factorial bounds in time. -/
theorem heatAnalyticAt_of_values_on_short_interval
    {U : Set ℝ} {f : ℕ → ℝ → ℝ} {α β : ℝ → ℝ} {l r x M Cα Cβ R : ℝ}
    (hU : IsOpen U) (hI : Icc l r ⊆ U) (hx : x ∈ Ioo l r) (hM : 0 ≤ M)
    (hα₀ : 0 ≤ Cα) (hβ₀ : 0 ≤ Cβ) (hR : 1 ≤ R) (hcoef : Cα+Cβ ≤ R)
    (hshort : Cβ*(r-l) ≤ 1/2)
    (hf : ∀ n, ContDiffOn ℝ 2 (f n) U) (hα : ContDiffOn ℝ ∞ α U)
    (hβ : ContDiffOn ℝ ∞ β U)
    (heq : ∀ n, EqOn (iteratedDeriv 2 (f n))
      (fun x => α x * f (n+1) x + β x * deriv (f n) x) U)
    (hαb : ∀ m x, x ∈ Icc l r → ‖iteratedDeriv m α x‖ ≤ Cα * R^m * (m.factorial : ℝ))
    (hβb : ∀ m x, x ∈ Icc l r → ‖iteratedDeriv m β x‖ ≤ Cβ * R^m * (m.factorial : ℝ))
    (hzero : ∀ n x, x ∈ Icc l r → ‖f n x‖ ≤ M * R^n * (n.factorial : ℝ)) :
    AnalyticAt ℝ (f 0) x := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  let ρ := min (x-l) (r-x)
  have hρ : 0 < ρ := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  let radius : ℝ≥0 := ⟨min ρ R⁻¹, (lt_min hρ (inv_pos.mpr hRpos)).le⟩
  have hradius : 0 < radius := NNReal.coe_pos.mp (lt_min hρ (inv_pos.mpr hRpos))
  have hradiusGrowth : R * (radius : ℝ) ≤ 1 := by
    calc
      _ ≤ R * R⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hRpos.le
      _ = 1 := mul_inv_cancel₀ hRpos.ne'
  exact (heatPowerSeriesOnBall_of_values_on_short_interval hU hI hx hM hα₀ hβ₀
    hR hcoef hshort hf hα hβ heq hαb hβb hzero hradius (min_le_left _ _) hradiusGrowth).analyticAt

end ExactSolIPS
