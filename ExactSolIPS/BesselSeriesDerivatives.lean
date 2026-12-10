module

public import ExactSolIPS.BesselGammaSeries
public import ExactSolIPS.LeftPrimitives
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def gammaHG (a w : ℝ) : ℝ := ∑' k : ℕ, w^k / ((k.factorial : ℝ) * Real.Gamma (a+k))

private theorem summable_gammaHG (a w : ℝ) :
    Summable (fun k : ℕ => w^k / ((k.factorial : ℝ) * Real.Gamma (a+k))) := by
  have h := (Complex.regularizedHGFunSeries 0 {(a : ℂ)}).summable
    (x := (w : ℂ)) (by simp)
  apply Complex.summable_ofReal.mp
  convert h using 1
  ext k
  have hGamma : Complex.Gamma ((a : ℂ) + k) = (Real.Gamma (a+k) : ℂ) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast] using Complex.Gamma_ofReal (a+k)
  simp [Complex.regularizedHGFunSeries,
    Complex.regularizedHGFunCoeff, hGamma, div_eq_mul_inv, mul_comm]

private theorem gammaHG_eq_hypergeometric (a w : ℝ) :
    gammaHG a w = (Complex.regularizedHGFun 0 {(a : ℂ)} (w : ℂ)).re := by
  have h : Complex.regularizedHGFun 0 {(a : ℂ)} (w : ℂ) = (gammaHG a w : ℂ) := by
    change FormalMultilinearSeries.ofScalarsSum (Complex.regularizedHGFunCoeff 0 {(a : ℂ)}) (w : ℂ) = _
    rw [FormalMultilinearSeries.ofScalars_sum_eq, gammaHG, Complex.ofReal_tsum]
    apply tsum_congr
    intro k
    have hGamma : Complex.Gamma ((a : ℂ) + k) = (Real.Gamma (a+k) : ℂ) := by
      simpa only [Complex.ofReal_add, Complex.ofReal_natCast] using Complex.Gamma_ofReal (a+k)
    simp [Complex.regularizedHGFunCoeff, hGamma, div_eq_mul_inv, mul_comm]
  rw [h, Complex.ofReal_re]

private theorem gammaHG_tail (a w : ℝ) : gammaHG a w =
    1 / Real.Gamma a + ∑' k : ℕ, w^(k+1) / (((k+1).factorial : ℝ) * Real.Gamma (a+(k+1))) := by
  simpa [gammaHG] using ((summable_gammaHG a w).sum_add_tsum_nat_add 1).symm

private theorem hasDerivAt_gammaHG {a w : ℝ} (ha : 0 < a) :
    HasDerivAt (gammaHG a) (gammaHG (a+1) w) w := by
  let R := |w| + 1
  let g (k : ℕ) (z : ℝ) := z^(k+1) / (((k+1).factorial : ℝ) * Real.Gamma (a+(k+1)))
  let g' (k : ℕ) (z : ℝ) := z^k / ((k.factorial : ℝ) * Real.Gamma (a+1+k))
  let u (k : ℕ) := R^k / ((k.factorial : ℝ) * Real.Gamma (a+1+k))
  have hR : 0 < R := by dsimp [R]; positivity
  have hDen (k : ℕ) : 0 < (k.factorial : ℝ) * Real.Gamma (a+1+k) := by
    apply mul_pos (by positivity) (Real.Gamma_pos_of_pos _)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hD (k : ℕ) (z : ℝ) : HasDerivAt (g k) (g' k z) z := by
    have hh := (hasDerivAt_pow (k+1) z).div_const
      (((k+1).factorial : ℝ) * Real.Gamma (a+(k+1)))
    change HasDerivAt (fun u => u^(k+1) / (((k+1).factorial : ℝ) * Real.Gamma (a+(k+1))))
      (z^k / ((k.factorial : ℝ) * Real.Gamma (a+1+k))) z
    convert hh using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      Nat.factorial_succ, Nat.cast_mul]
    rw [show a + (k+1) = a+1+k by ring]
    field_simp
  have hBound (k : ℕ) (z : ℝ) (hz : z ∈ Ioo (-R) R) : ‖g' k z‖ ≤ u k := by
    dsimp [g',u]
    rw [abs_div, abs_of_pos (hDen k), abs_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg z)
      ((abs_lt.mpr hz).le) k) (hDen k).le
  have h := hasDerivAt_tsum_of_isPreconnected (summable_gammaHG (a+1) R)
    isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    (fun k z _ => hD k z) hBound (show (0 : ℝ) ∈ Ioo (-R) R by constructor <;> linarith)
    (show Summable (fun k => g k 0) by simp [g])
    (show w ∈ Ioo (-R) R by dsimp [R]; constructor <;> linarith [le_abs_self w, neg_abs_le w])
  have hConst := h.const_add (1 / Real.Gamma a)
  have hEq : (fun z => 1 / Real.Gamma a + ∑' k, g k z) = gammaHG a := by
    funext z
    exact (gammaHG_tail a z).symm
  rw [hEq] at hConst
  exact hConst

private theorem gammaHG_contiguous {a : ℝ} (ha : 0 < a) (w : ℝ) :
    gammaHG a w = a * gammaHG (a+1) w + w * gammaHG (a+2) w := by
  let K (k : ℕ) := (k : ℝ) * (w^k / ((k.factorial : ℝ) * Real.Gamma (a+1+k)))
  have hStep (k : ℕ) : K (k+1) = w * (w^k / ((k.factorial : ℝ) * Real.Gamma (a+2+k))) := by
    have hArg : a+1+((k+1):ℕ) = a+2+k := by push_cast; ring
    dsimp [K]
    rw [hArg, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
    field_simp
  have hK : Summable K := (summable_nat_add_iff 1).mp (by
    simpa only [hStep] using (summable_gammaHG (a+2) w).mul_left w)
  have hKSum : ∑' k, K k = w * gammaHG (a+2) w := by
    rw [← hK.sum_add_tsum_nat_add 1]
    have hZero : K 0 = 0 := by simp [K]
    simp only [Finset.sum_range_one, hZero, zero_add]
    simp_rw [hStep]
    rw [tsum_mul_left]
    rfl
  have hCoeff (k : ℕ) : w^k / ((k.factorial : ℝ) * Real.Gamma (a+k)) =
      a * (w^k / ((k.factorial : ℝ) * Real.Gamma (a+1+k))) + K k := by
    have haK : 0 < a+(k:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hGamma : Real.Gamma (a+1+k) = (a+k) * Real.Gamma (a+k) := by
      rw [show a+1+(k:ℝ) = (a+k)+1 by ring, Real.Gamma_add_one haK.ne']
    rw [hGamma]
    dsimp [K]
    rw [hGamma]
    field_simp
  unfold gammaHG
  simp_rw [hCoeff]
  rw [((summable_gammaHG (a+1) w).mul_left a).tsum_add hK, tsum_mul_left, hKSum]
  rfl

private theorem gammaHG_contDiff (a : ℝ) : ContDiff ℝ ∞ (gammaHG a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro w
  have hC := (Complex.analyticAt_regularizedHGFun_zero (b := {(a : ℂ)}) (w : ℂ)).restrictScalars (𝕜 := ℝ)
  have hReal := hC.comp (Complex.ofRealCLM.analyticAt w)
  have h := (Complex.reCLM.analyticAt _).comp hReal
  have he : (fun x : ℝ => (Complex.regularizedHGFun 0 {(a : ℂ)} (x : ℂ)).re) = gammaHG a := by
    funext x
    exact (gammaHG_eq_hypergeometric a x).symm
  change AnalyticAt ℝ (fun x : ℝ => (Complex.regularizedHGFun 0 {(a : ℂ)} (x : ℂ)).re) w at h
  rw [he] at h
  exact h.contDiffAt

private theorem besselDensitySeries_eq_gammaHG (ν t z y : ℝ) :
    besselDensitySeries ν t z y = y^ν * (Real.exp (-(z+y)/(2*t))/(2*t)^(ν+1)) *
      gammaHG (ν+1) (z*y/(2*t)^2) := by
  rw [besselDensitySeries_eq_gammaSeries]
  rfl

theorem contDiffOn_besselDensitySeries_terminal (ν t z : ℝ) :
    ContDiffOn ℝ ∞ (besselDensitySeries ν t z) (Ioi 0) := by
  have hPow : ContDiffOn ℝ ∞ (fun y : ℝ => y^ν) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne (fun y hy => ne_of_gt hy)
  have hExp : ContDiff ℝ ∞ (fun y : ℝ => Real.exp (-(z+y)/(2*t))/(2*t)^(ν+1)) := by
    fun_prop
  have hHG : ContDiff ℝ ∞ (fun y : ℝ => gammaHG (ν+1) (z*y/(2*t)^2)) :=
    (gammaHG_contDiff _).comp (by fun_prop)
  apply ((hPow.mul hExp.contDiffOn).mul hHG.contDiffOn).congr
  intro y _
  exact besselDensitySeries_eq_gammaHG ν t z y

/-- The arrival-coordinate derivative in the squared-Bessel dimension shift
used by the boundary calculation in §4.4. -/
theorem hasDerivAt_besselDensitySeries_terminal {ν t z y : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (hy : 0 < y) :
    HasDerivAt (besselDensitySeries ν t z)
      ((besselDensitySeries (ν-1) t z y - besselDensitySeries ν t z y) / (2*t)) y := by
  let R := 2*t
  let c := z/R^2
  have hR : 0 < R := by dsimp [R]; positivity
  have hHG := (hasDerivAt_gammaHG (a := ν+1) (w := c*y) (by linarith)).comp y
    ((hasDerivAt_id y).const_mul c)
  have hPow := Real.hasDerivAt_rpow_const (p := ν) (Or.inl hy.ne')
  have hExp := (((hasDerivAt_id y).const_add z).neg.div_const R).exp.div_const (R^(ν+1))
  have h := (hPow.mul hExp).mul hHG
  have he (a x : ℝ) : besselDensitySeries a t z x =
      (x^a * (Real.exp (-(z+x)/R)/R^(a+1))) * gammaHG (a+1) (c*x) := by
    rw [besselDensitySeries_eq_gammaSeries]
    rw [show c*x = z*x/(2*t)^2 by dsimp [c,R]; ring]
    rfl
  have hFun : besselDensitySeries ν t z = fun x =>
      (x^ν * (Real.exp (-(z+x)/R)/R^(ν+1))) * gammaHG (ν+1) (c*x) := funext (he ν)
  simp only [Pi.mul_apply, Pi.neg_apply, Function.comp_def, id_eq, mul_one] at h
  change HasDerivAt (fun x => (x^ν * (Real.exp (-(z+x)/R)/R^(ν+1))) * gammaHG (ν+1) (c*x))
    ((ν*y^(ν-1) * (Real.exp (-(z+y)/R)/R^(ν+1)) +
      y^ν * (Real.exp (-(z+y)/R)*(-1/R)/R^(ν+1))) * gammaHG (ν+1) (c*y) +
      (y^ν * (Real.exp (-(z+y)/R)/R^(ν+1))) * (gammaHG (ν+1+1) (c*y)*c)) y at h
  rw [hFun]
  convert h using 1
  rw [he (ν-1) y]
  dsimp only
  have hp : (ν-1)+1 = ν := by ring
  rw [hp, gammaHG_contiguous hν (c*y)]
  have hY : y^ν = y^(ν-1) * y := by
    simpa only [sub_add_cancel, Real.rpow_one] using Real.rpow_add hy (ν-1) 1
  have hTR : R^(ν+1) = R^ν * R := by rw [Real.rpow_add hR, Real.rpow_one]
  dsimp only [Function.comp_def, id_eq] at *
  rw [hY, hTR]
  dsimp [R]
  field_simp
  ring

theorem deriv_besselDensitySeries_terminal {ν t z y : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (hy : 0 < y) :
    deriv (besselDensitySeries ν t z) y =
      (besselDensitySeries (ν-1) t z y - besselDensitySeries ν t z y) / (2*t) :=
  (hasDerivAt_besselDensitySeries_terminal hν ht hy).deriv

/-- Repeated differentiation follows the scalar dimension shift on the
positive interior, with the derivative order independent of the dimension. -/
theorem iteratedDeriv_succ_besselDensitySeries_terminal {ν t z y : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (hy : 0 < y) (m : ℕ) :
    iteratedDeriv (m+1) (besselDensitySeries ν t z) y =
      (iteratedDeriv m (besselDensitySeries (ν-1) t z) y -
        iteratedDeriv m (besselDensitySeries ν t z) y)/(2*t) := by
  have he : deriv (besselDensitySeries ν t z) =ᶠ[𝓝 y]
      (fun u => (1/(2*t)) * (besselDensitySeries (ν-1) t z u - besselDensitySeries ν t z u)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with u hu
    rw [deriv_besselDensitySeries_terminal hν ht hu]
    ring
  rw [iteratedDeriv_succ', he.iteratedDeriv_eq, iteratedDeriv_const_mul_field]
  have h1 := (contDiffOn_besselDensitySeries_terminal (ν-1) t z).contDiffAt (isOpen_Ioi.mem_nhds hy)
  have h2 := (contDiffOn_besselDensitySeries_terminal ν t z).contDiffAt (isOpen_Ioi.mem_nhds hy)
  change (1/(2*t)) * iteratedDeriv m (besselDensitySeries (ν-1) t z - besselDensitySeries ν t z) y = _
  rw [iteratedDeriv_sub (h1.of_le (by simp)) (h2.of_le (by simp))]
  ring

theorem continuous_besselDensitySeries_start (ν t y : ℝ) :
    Continuous (fun z => besselDensitySeries ν t z y) := by
  have hG : Continuous (fun z => gammaHG (ν+1) (z*y/(2*t)^2)) :=
    (gammaHG_contDiff _).continuous.comp (by fun_prop)
  have hE : Continuous (fun z : ℝ => y^ν * (Real.exp (-(z+y)/(2*t))/(2*t)^(ν+1))) := by
    fun_prop
  convert hE.mul hG using 1
  funext z
  exact besselDensitySeries_eq_gammaHG ν t z y

theorem continuous_iteratedDeriv_besselDensitySeries_start {ν t y : ℝ}
    (ht : 0 < t) (hy : 0 < y) (m : ℕ) (hm : (m : ℝ) ≤ ν) :
    Continuous (fun z => iteratedDeriv m (besselDensitySeries ν t z) y) := by
  induction m generalizing ν with
  | zero => simpa only [iteratedDeriv_zero] using continuous_besselDensitySeries_start ν t y
  | succ m ih =>
    have hν : 0 < ν := by push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h1 := ih (ν := ν-1) (by push_cast at hm; linarith)
    have h2 := ih (ν := ν) (by push_cast at hm; linarith)
    convert (h1.sub h2).div_const (2*t) using 1
    funext z
    exact iteratedDeriv_succ_besselDensitySeries_terminal hν ht hy m

private theorem gammaHG_nonnegative {a w : ℝ} (ha : 0 < a) (hw : 0 ≤ w) : 0 ≤ gammaHG a w := by
  apply tsum_nonneg
  intro k
  have hGamma : 0 < Real.Gamma (a+k) := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  positivity

private theorem gammaHG_monotone {a u v : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (huv : u ≤ v) :
    gammaHG a u ≤ gammaHG a v := by
  apply Summable.tsum_le_tsum _ (summable_gammaHG a u) (summable_gammaHG a v)
  intro k
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hu huv k) (by
    exact mul_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).le)

/-- On a bounded positive arrival interval the scalar density is bounded by
its value at the upper endpoint with an explicit exponential factor. -/
theorem besselDensitySeries_terminal_le_endpoint {ν t z y A : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (hz : 0 ≤ z) (hy : 0 < y) (hyA : y ≤ A) :
    besselDensitySeries ν t z y ≤ Real.exp (A/(2*t)) * besselDensitySeries ν t z A := by
  have hA : 0 < A := lt_of_lt_of_le hy hyA
  let R := 2*t
  let c := z/R^2
  have hR : 0 < R := by dsimp [R]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpow := Real.rpow_le_rpow hy.le hyA hν
  have hHG := gammaHG_monotone (show 0 < ν+1 by linarith)
    (mul_nonneg hc hy.le) (mul_le_mul_of_nonneg_left hyA hc)
  have he (u : ℝ) : besselDensitySeries ν t z u =
      (u^ν * gammaHG (ν+1) (c*u)) * (Real.exp (-(z+u)/R)/R^(ν+1)) := by
    rw [besselDensitySeries_eq_gammaSeries]
    rw [show z*u/(2*t)^2 = c*u by dsimp [c,R]; ring]
    dsimp [gammaHG,R]
    ring
  have hProduct : y^ν * gammaHG (ν+1) (c*y) ≤ A^ν * gammaHG (ν+1) (c*A) :=
    mul_le_mul hpow hHG (gammaHG_nonnegative (by linarith) (mul_nonneg hc hy.le))
      (Real.rpow_nonneg hA.le ν)
  have hExp : Real.exp (-(z+y)/R) ≤ Real.exp (-z/R) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by linarith) hR.le
  rw [he y, he A]
  calc
    _ ≤ (A^ν * gammaHG (ν+1) (c*A)) * (Real.exp (-z/R)/R^(ν+1)) :=
      mul_le_mul hProduct (div_le_div_of_nonneg_right hExp (Real.rpow_nonneg hR.le _))
        (by positivity) (mul_nonneg (Real.rpow_nonneg hA.le _) (gammaHG_nonnegative
          (by linarith) (mul_nonneg hc hA.le)))
    _ = _ := by
      have hExpEq : Real.exp (-z/R) = Real.exp (A/R) * Real.exp (-(z+A)/R) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hExpEq]
      dsimp [R]
      ring

private theorem Gamma_add_nat_ge_factorial_mul {a : ℝ} (ha : 1 ≤ a) (k : ℕ) :
    (k.factorial : ℝ) * Real.Gamma a ≤ Real.Gamma (a+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hArg : a + ((k+1 : ℕ) : ℝ) = (a+k)+1 := by push_cast; ring
    have haK : 0 < a+(k:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [hArg, Real.Gamma_add_one haK.ne', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    calc
      _ = ((k:ℝ)+1) * ((k.factorial : ℝ) * Real.Gamma a) := by ring
      _ ≤ ((k:ℝ)+1) * Real.Gamma (a+k) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.Gamma_pos_of_pos haK).le

set_option maxHeartbeats 1200000 in
private theorem gammaHG_le_sqrtExp {a w : ℝ} (ha : 1 ≤ a) (hw : 0 ≤ w) :
    gammaHG a w ≤ (1 / Real.Gamma a) * Real.exp (2*Real.sqrt w) := by
  let f (k : ℕ) := (Real.sqrt w)^k / (k.factorial : ℝ)
  have hf : Summable f := Real.summable_pow_div_factorial _
  have hf0 (k : ℕ) : 0 ≤ f k := by dsimp [f]; positivity
  have hPair : Summable (fun k : ℕ × ℕ => f k.1 * f k.2) := hf.mul_of_nonneg hf hf0 hf0
  have hInj : Function.Injective (fun k : ℕ => (k,k)) := fun a b h => congrArg Prod.fst h
  have hDiag : Summable (fun k => f k * f k) :=
    hPair.comp_injective (i := fun k : ℕ => (k,k)) hInj
  have hCoef (k : ℕ) : w^k / ((k.factorial : ℝ) * Real.Gamma (a+k)) ≤
      (1 / Real.Gamma a) * (f k * f k) := by
    have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have hG : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha0
    calc
      _ ≤ w^k / ((k.factorial : ℝ) * ((k.factorial : ℝ) * Real.Gamma a)) :=
        div_le_div_of_nonneg_left (pow_nonneg hw k) (by positivity)
          (mul_le_mul_of_nonneg_left (Gamma_add_nat_ge_factorial_mul ha k) (Nat.cast_nonneg _))
      _ = _ := by
        dsimp [f]
        have hPow : w^k = (Real.sqrt w)^k * (Real.sqrt w)^k := by
          rw [← mul_pow, ← pow_two, Real.sq_sqrt hw]
        rw [hPow]
        ring
  have h1 := Summable.tsum_le_tsum hCoef (summable_gammaHG a w)
    (hDiag.mul_left (1 / Real.Gamma a))
  have h2 := Summable.tsum_le_tsum_of_inj (fun k : ℕ => (k,k)) hInj
    (fun k _ => mul_nonneg (hf0 k.1) (hf0 k.2)) (fun _ => le_rfl) hDiag hPair
  have hExp : ∑' k, f k = Real.exp (Real.sqrt w) := by
    simpa only [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (Real.sqrt w)).tsum_eq
  rw [tsum_mul_left] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← hf.tsum_mul_tsum hf hPair, hExp, ← Real.exp_add] at h2
  simpa only [two_mul] using h2

/-- Every compact positive arrival interval has an exponentially decaying
majorant in the source coordinate. This also controls all polynomial weights. -/
theorem besselDensitySeries_terminal_le_exp_decay {ν t z y A : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (hz : 0 ≤ z) (hy : 0 < y) (hyA : y ≤ A) :
    besselDensitySeries ν t z y ≤
      (A^ν * Real.exp (A/t) / ((2*t)^(ν+1) * Real.Gamma (ν+1))) * Real.exp (-z/(4*t)) := by
  have hA : 0 < A := hy.trans_le hyA
  let R := 2*t
  let w := z*y/R^2
  have hR : 0 < R := by dsimp [R]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hG := gammaHG_le_sqrtExp (show 1 ≤ ν+1 by linarith) hw
  have hPow := Real.rpow_le_rpow hy.le hyA hν
  have hSqrt : 2 * Real.sqrt w ≤ z/(2*R) + 2*A/R := by
    have hZY : Real.sqrt w = Real.sqrt z * Real.sqrt y / R := by
      dsimp [w]
      rw [Real.sqrt_div (mul_nonneg hz hy.le), Real.sqrt_mul hz,
        Real.sqrt_sq_eq_abs, abs_of_pos hR]
    rw [hZY]
    have hSq := sq_nonneg (Real.sqrt z - 2*Real.sqrt y)
    rw [sub_sq, Real.sq_sqrt hz, mul_pow, Real.sq_sqrt hy.le] at hSq
    have hNumer : 2*Real.sqrt z*Real.sqrt y ≤ z/2 + 2*A := by nlinarith
    have hDiv := div_le_div_of_nonneg_right hNumer hR.le
    convert hDiv using 1 <;> ring
  have hExponent : -(z+y)/R + 2*Real.sqrt w ≤ A/t + -z/(4*t) := by
    have h : -(z+y)/R ≤ -z/R := div_le_div_of_nonneg_right (by linarith) hR.le
    calc
      _ ≤ -z/R + (z/(2*R) + 2*A/R) := add_le_add h hSqrt
      _ = _ := by dsimp [R]; ring
  rw [besselDensitySeries_eq_gammaHG]
  change y^ν * (Real.exp (-(z+y)/R)/R^(ν+1)) * gammaHG (ν+1) w ≤ _
  calc
    _ ≤ A^ν * (Real.exp (-(z+y)/R)/R^(ν+1)) *
        ((1 / Real.Gamma (ν+1)) * Real.exp (2*Real.sqrt w)) := by
      apply mul_le_mul _ hG (gammaHG_nonnegative (by linarith) hw)
        (mul_nonneg (Real.rpow_nonneg hA.le _) (by positivity))
      exact mul_le_mul_of_nonneg_right hPow (by positivity)
    _ = (A^ν / (R^(ν+1) * Real.Gamma (ν+1))) *
        Real.exp (-(z+y)/R + 2*Real.sqrt w) := by rw [Real.exp_add]; ring
    _ ≤ (A^ν / (R^(ν+1) * Real.Gamma (ν+1))) *
        Real.exp (A/t + -z/(4*t)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) (by positivity)
    _ = _ := by rw [Real.exp_add]; dsimp [R]; ring

/-- The scalar constant obtained by iterating the exact dimension shift. -/
def besselSeriesDerivativeBound (ν t A : ℝ) : ℕ → ℝ
  | 0 => A^ν * Real.exp (A/t) / ((2*t)^(ν+1) * Real.Gamma (ν+1))
  | m+1 => (besselSeriesDerivativeBound (ν-1) t A m + besselSeriesDerivativeBound ν t A m)/(2*t)

theorem besselSeriesDerivativeBound_nonnegative {ν t A : ℝ} (ht : 0 < t) (hA : 0 < A)
    (m : ℕ) (hm : (m : ℝ) ≤ ν) : 0 ≤ besselSeriesDerivativeBound ν t A m := by
  induction m generalizing ν with
  | zero =>
    have hν : 0 ≤ ν := by exact_mod_cast hm
    unfold besselSeriesDerivativeBound
    positivity
  | succ m ih =>
    rw [besselSeriesDerivativeBound]
    apply div_nonneg (add_nonneg (ih (ν := ν-1) (by push_cast at hm; linarith))
      (ih (ν := ν) (by push_cast at hm; linarith)))
    positivity

/-- Every source-polynomial weight is integrable against the derivative's
common exponentially decaying envelope. -/
theorem polynomialWeightIntegrable_besselSeriesDerivativeEnvelope {ν t A : ℝ}
    (ht : 0 < t) (m : ℕ) :
    PolynomialWeightIntegrable positiveHalfLine
      (fun z => besselSeriesDerivativeBound ν t A m * Real.exp (-z/(4*t))) := by
  intro d
  rw [positiveHalfLine_carrier]
  have hd : (-1 : ℝ) < (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hT : 0 < (4*t)⁻¹ := by positivity
  have hI := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hd zero_lt_one hT
  have he (z : ℝ) : z^d * (besselSeriesDerivativeBound ν t A m * Real.exp (-z/(4*t))) =
      besselSeriesDerivativeBound ν t A m * (z^(d:ℝ) * Real.exp (-(4*t)⁻¹*z^(1:ℝ))) := by
    rw [Real.rpow_natCast, Real.rpow_one]
    rw [show -(4*t)⁻¹*z = -z/(4*t) by ring]
    ring
  exact (hI.const_mul (besselSeriesDerivativeBound ν t A m)).congr
    (Filter.Eventually.of_forall fun z => (he z).symm)

/-- The finite dimension-shift expansion gives a common bound through every
order permitted by the boundary exponent, including the integer endpoint. -/
theorem norm_iteratedDeriv_besselDensitySeries_terminal_le {ν t z y A : ℝ}
    (ht : 0 < t) (hz : 0 ≤ z) (hy : 0 < y) (hyA : y ≤ A)
    (m : ℕ) (hm : (m : ℝ) ≤ ν) :
    ‖iteratedDeriv m (besselDensitySeries ν t z) y‖ ≤
      besselSeriesDerivativeBound ν t A m * Real.exp (-z/(4*t)) := by
  induction m generalizing ν with
  | zero =>
    have hν : 0 ≤ ν := by exact_mod_cast hm
    rw [iteratedDeriv_zero, Real.norm_of_nonneg (besselDensitySeries_nonnegative (by linarith) ht hz hy)]
    exact besselDensitySeries_terminal_le_exp_decay hν ht hz hy hyA
  | succ m ih =>
    have hν : 0 < ν := by push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hT : 0 < 2*t := by positivity
    rw [iteratedDeriv_succ_besselDensitySeries_terminal hν ht hy m, norm_div,
      Real.norm_of_nonneg hT.le]
    apply (div_le_div_of_nonneg_right (norm_sub_le _ _) hT.le).trans
    have hL := ih (ν := ν-1) (by push_cast at hm; linarith)
    have hR := ih (ν := ν) (by push_cast at hm; linarith)
    apply (div_le_div_of_nonneg_right (add_le_add hL hR) hT.le).trans_eq
    rw [besselSeriesDerivativeBound]
    ring

/-- Polynomial test functions admit an integrable majorant uniform down to
the positive side of the endpoint for each derivative through order `m≤ν`. -/
theorem besselDensitySeries_weighted_derivative_majorant {ν t A : ℝ}
    (ht : 0 < t) (hA : 0 < A) (m : ℕ) (hm : (m : ℝ) ≤ ν) (q : Polynomial ℝ) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) volume ∧
      ∀ z ∈ Ioi (0 : ℝ), ∀ y ∈ Ioc (0 : ℝ) A,
        ‖q.eval z * iteratedDeriv m (besselDensitySeries ν t z) y‖ ≤ B z := by
  let E (z : ℝ) := besselSeriesDerivativeBound ν t A m * Real.exp (-z/(4*t))
  let B (z : ℝ) := ‖q.eval z * E z‖
  have hInt := (polynomialWeightIntegrable_besselSeriesDerivativeEnvelope (ν := ν) (A := A) ht m).polynomial_mul q
  rw [positiveHalfLine_carrier] at hInt
  refine ⟨B,hInt.norm,fun z hz y hy => ?_⟩
  have hB := norm_iteratedDeriv_besselDensitySeries_terminal_le ht hz.le hy.1 hy.2 m hm
  have hE : 0 ≤ E z := mul_nonneg (besselSeriesDerivativeBound_nonnegative ht hA m hm) (Real.exp_nonneg _)
  dsimp [B]
  rw [abs_mul, abs_mul, abs_of_nonneg hE]
  have hB' : |iteratedDeriv m (besselDensitySeries ν t z) y| ≤ E z := by
    simpa only [Real.norm_eq_abs] using hB
  exact mul_le_mul_of_nonneg_left hB' (abs_nonneg _)

end
end ExactSolIPS
