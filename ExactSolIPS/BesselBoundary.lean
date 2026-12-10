module

public import ExactSolIPS.QPolynomial
public import ExactSolIPS.PolynomialFlow
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The squared-Bessel kernel in §4.4 of arXiv:2210.12450v2.
The exponential walk gives (70) away from the initial tie, and the killed
density integral removes that exception. Taylor's integral remainder reduces
(22) to the lower right-hand jets. The regularized hypergeometric expression
gives the corrected boundary traces in (71), including the critical case. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Interval Topology

namespace ExactSolIPS

noncomputable section

theorem positiveHalfLine_carrier : positiveHalfLine.carrier = Ioi (0 : ℝ) := by
  ext y
  simp [positiveHalfLine, Interval.carrier]

/-- Positive-order integration on the half-line has the usual Taylor weight.
The value of the integrand at either endpoint is immaterial. -/
theorem leftIntegral_halfLine_succ (n : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    leftIntegral positiveHalfLine (n + 1) g x =
      ∫ y in Ioo 0 x, (x - y) ^ n / (n.factorial : ℝ) * g y := by
  simp only [leftIntegral, Nat.succ_ne_zero, ite_false, positiveHalfLine_carrier]
  have hfun : (fun y => leftIntegralKernel (n + 1) x y * g y) =
      (Iio x).indicator (fun y => (x - y) ^ n / (n.factorial : ℝ) * g y) := by
    funext y
    by_cases hy : y < x <;> simp [leftIntegralKernel, hy]
  rw [hfun, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    inter_comm, Ioi_inter_Iio]

/-- Taylor's integral remainder at the right boundary. `h` extends `f` from
`(0,x]`, allowing the density carrier to assign arbitrary values at zero. -/
theorem leftIntegral_iteratedDeriv_of_right_jets {d : ℕ} (hd : 0 < d)
    {f h : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (heq : EqOn h f (Ioc 0 x))
    (hreg : ContDiffOn ℝ d h (Icc 0 x))
    (hzero : ∀ k < d, iteratedDerivWithin k h (Icc 0 x) 0 = 0) :
    leftIntegral positiveHalfLine d (iteratedDeriv d f) x = f x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hTaylor := taylor_integral_remainder (x₀ := 0) (x := x) (n := n)
    (show ContDiffOn ℝ (n + 1 : ℕ) h (uIcc 0 x) by simpa only [uIcc_of_le hx.le] using hreg)
  rw [uIcc_of_le hx.le] at hTaylor
  have hpoly : taylorWithinEval h n (Icc 0 x) 0 x = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro k hk
    rw [hzero k (Finset.mem_range.mp hk), smul_zero]
  rw [hpoly, sub_zero] at hTaylor
  calc
    leftIntegral positiveHalfLine (n + 1) (iteratedDeriv (n + 1) f) x =
        ∫ y in Ioo 0 x, (x - y) ^ n / (n.factorial : ℝ) * iteratedDeriv (n + 1) f y :=
      leftIntegral_halfLine_succ _ _ _
    _ = ∫ y in Ioo 0 x, (x - y) ^ n / (n.factorial : ℝ) * iteratedDerivWithin (n + 1) h (Icc 0 x) y := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro y hy
      have hnear : h =ᶠ[𝓝 y] f := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        exact heq ⟨hz.1, hz.2.le⟩
      have hregAt := (hreg y ⟨hy.1.le, hy.2.le⟩).contDiffAt (Icc_mem_nhds hy.1 hy.2)
      apply congrArg (fun a => (x - y) ^ n / (n.factorial : ℝ) * a)
      exact (hnear.iteratedDeriv_eq (n + 1)).symm.trans
        (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx) hregAt ⟨hy.1.le, hy.2.le⟩).symm
    _ = h x := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le]
      simpa only [smul_eq_mul] using hTaylor.symm
    _ = f x := heq ⟨hx, le_rfl⟩

@[simp] theorem walkPosition_zero {N : ℕ} (u : ℝ) (steps : Fin N → ℝ) :
    walkPosition u steps 0 = u := by simp [walkPosition]

@[simp] theorem walkHitAt_zero_iff {N : ℕ} (x : Fin N → ℝ) (u : ℝ) (steps : Fin N → ℝ) :
    walkHitAt x u steps 0 ↔ particle x 1 ≤ u := by simp [walkHitAt]

/-- A first weak crossing happens at most once on a given step sequence. -/
theorem walkHitAt_unique {N : ℕ} {x : Fin N → ℝ} {u : ℝ} {steps : Fin N → ℝ} {k l : ℕ}
    (hk : walkHitAt x u steps k) (hl : walkHitAt x u steps l) : k = l := by
  rcases lt_trichotomy k l with h | h | h
  · exact False.elim ((not_lt_of_ge hk.1) (hl.2 k h))
  · exact h
  · exact False.elim ((not_lt_of_ge hl.1) (hk.2 l h))

private theorem walkPosition_succ_tail {N : ℕ} (u : ℝ) (steps : Fin (N + 1) → ℝ) (k : ℕ) :
    walkPosition u steps (k + 1) =
      walkPosition (u - steps 0) (fun i : Fin N => steps i.succ) k := by
  unfold walkPosition
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_lt_succ, ite_true, Fin.val_succ, Nat.succ_lt_succ_iff]
  ring

private theorem particle_succ_tail {N : ℕ} (x : Fin (N + 1) → ℝ) (k : ℕ) :
    particle x (k + 2) = particle (fun i : Fin N => x i.succ) (k + 1) := by
  unfold particle
  split_ifs with h h' h'
  · apply congrArg x
    apply Fin.ext
    simp
  · omega
  · omega
  · rfl

/-- After an initial miss, a first crossing at step `k + 1` is precisely the
first crossing at step `k` of the walk from its new position with the first
node removed. -/
theorem walkHitAt_succ_iff_of_initial_miss {N : ℕ} (x : Fin (N + 1) → ℝ) (u : ℝ)
    (steps : Fin (N + 1) → ℝ) (k : ℕ) (hmiss : u < particle x 1) :
    walkHitAt x u steps (k + 1) ↔
      walkHitAt (fun i : Fin N => x i.succ) (u - steps 0) (fun i => steps i.succ) k := by
  unfold walkHitAt
  rw [particle_succ_tail, walkPosition_succ_tail]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h j hj
    simpa only [walkPosition_succ_tail, particle_succ_tail] using h (j + 1) (by omega)
  · intro h j hj
    cases j with
    | zero => simpa using hmiss
    | succ l =>
      simpa only [walkPosition_succ_tail, particle_succ_tail] using h l (by omega)

/-- The pathwise sum in the stopped-walk expectation in (70), with `g d r`
the terminal polynomial of remaining degree `d` at position `r`. -/
def tiltedStoppedWalkSum {N : ℕ} (x : Fin N → ℝ) (u : ℝ) (steps : Fin N → ℝ)
    (n : ℕ) (g : ℕ → ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), if walkHitAt x u steps k then
    Real.exp (u - walkPosition u steps k) * g (n - k) (walkPosition u steps k) else 0

/-- Conditioning on a fixed first jump after an initial miss lowers the
remaining degree and leaves exactly the tilt of that jump in front. -/
theorem tiltedStoppedWalkSum_succ_of_initial_miss {N : ℕ} (x : Fin (N + 1) → ℝ) (u : ℝ)
    (steps : Fin (N + 1) → ℝ) (n : ℕ) (g : ℕ → ℝ → ℝ) (hmiss : u < particle x 1) :
    tiltedStoppedWalkSum x u steps (n + 1) g = Real.exp (steps 0) *
      tiltedStoppedWalkSum (fun i : Fin N => x i.succ) (u - steps 0) (fun i => steps i.succ) n g := by
  unfold tiltedStoppedWalkSum
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [walkHitAt_zero_iff, ite_eq_right (not_le_of_gt hmiss), add_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [walkHitAt_succ_iff_of_initial_miss x u steps k hmiss, walkPosition_succ_tail]
  split_ifs
  · rw [← mul_assoc, ← Real.exp_add, Nat.succ_sub_succ_eq_sub]
    congr 2
    ring
  · exact (mul_zero _).symm

/-- The raw finite-product expectation in (23) uses the same first-step
payoff with the backward flow applied to its terminal polynomial. -/
theorem besselHitFlow_eq_integral_tiltedStoppedWalkSum {N : ℕ} (θ t : ℝ) (x : Fin N → ℝ)
    (j : Fin N) (u y : ℝ) : besselHitFlow θ t x j u y =
      ∫ steps, tiltedStoppedWalkSum x u steps j.val (fun d r =>
        realPolynomialFlow (bessel (θ + 2 * (N : ℝ) - 2 * ((j.val : ℝ) + 1))) (-t)
          ((Polynomial.C r - Polynomial.X) ^ d) y / (d.factorial : ℝ))
      ∂(Measure.pi fun _ : Fin N => ProbabilityTheory.expMeasure 1) := by
  unfold besselHitFlow tiltedStoppedWalkSum
  apply integral_congr_ae (ae_of_all _ _)
  intro steps
  apply Finset.sum_congr rfl
  intro k _
  split_ifs
  · ring
  · rfl

/-- The exponential tilt in (70) exactly cancels the density of the first
`k` rate-one jumps on the positive orthant. -/
theorem walk_exponential_tilt_cancel {N : ℕ} (u : ℝ) (steps : Fin N → ℝ) (k : ℕ) :
    Real.exp (u - walkPosition u steps k) *
      (∏ i : Fin N, if i.val < k then Real.exp (-steps i) else 1) = 1 := by
  classical
  have hprod : (∏ i : Fin N, if i.val < k then Real.exp (-steps i) else 1) =
      Real.exp (-(∑ i : Fin N, if i.val < k then steps i else 0)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i.val < k <;> simp [hi]
  rw [hprod, ← Real.exp_add, walkPosition]
  simp

private theorem polynomialFlow_one (D : Coefficients) (t : ℂ) : polynomialFlow D t 1 = 1 := by
  have hzero (k : ℕ) : ((polynomialGenerator D)^[k + 1]) 1 = 0 := by
    induction k with
    | zero => simp [polynomialGenerator]
    | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [polynomialGenerator]
  simp only [polynomialFlow, Polynomial.natDegree_one, Nat.zero_add, Finset.sum_range_one]
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp only [hzero, Polynomial.coeff_zero, mul_zero]

private theorem realPolynomialFlow_one (D : Coefficients) (t y : ℝ) :
    realPolynomialFlow D t 1 y = 1 := by simp [realPolynomialFlow, polynomialFlow_one]

/-- At the first level the stopped observable is the weak crossing indicator,
including at the initial particle's location. -/
theorem besselHitFlow_first_level {N : ℕ} (θ t : ℝ) (x : Fin N → ℝ) (j : Fin N)
    (hj : j.val = 0) (u y : ℝ) : besselHitFlow θ t x j u y = if particle x 1 ≤ u then 1 else 0 := by
  let : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  simp [besselHitFlow, hj, realPolynomialFlow_one]

/-- At rank one (70) holds Lebesgue-a.e. with the strict kernel from (12).
At the single point `u = x₁`, the weak first-crossing payoff is one. -/
theorem besselHitFlow_first_level_ae_strict_kernel {N : ℕ} (θ t : ℝ) (x : Fin N → ℝ)
    (j : Fin N) (hj : j.val = 0) (y : ℝ) :
    (fun u => besselHitFlow θ t x j u y) =ᵐ[volume] fun u => leftIntegralKernel 1 u (particle x 1) := by
  filter_upwards [volume.ae_ne (particle x 1)] with u hu
  rw [besselHitFlow_first_level θ t x j hj]
  simp [leftIntegralKernel, le_iff_lt_or_eq, Ne.symm hu]

/-- Under an immediate hit the distinguished term in (70) is `k = 0`,
independently of every subsequent exponential jump. -/
theorem besselHitFlow_of_initial_crossing {N : ℕ} (θ t : ℝ) (x : Fin N → ℝ)
    (j : Fin N) (u y : ℝ) (hit : particle x 1 ≤ u) :
    besselHitFlow θ t x j u y = (1 / (j.val.factorial : ℝ)) *
      realPolynomialFlow (bessel (θ + 2 * (N : ℝ) - 2 * ((j.val : ℝ) + 1))) (-t)
        ((Polynomial.C u - Polynomial.X) ^ j.val) y := by
  let : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  let payoff (k : ℕ) (r : ℝ) := Real.exp (u - r) / ((j.val - k).factorial : ℝ) *
    realPolynomialFlow (bessel (θ + 2 * (N : ℝ) - 2 * ((j.val : ℝ) + 1))) (-t)
      ((Polynomial.C r - Polynomial.X) ^ (j.val - k)) y
  have hsum (steps : Fin N → ℝ) :
      (∑ k ∈ Finset.range (j.val + 1), if walkHitAt x u steps k then
        payoff k (walkPosition u steps k) else 0) = payoff 0 u := by
    have h0 := (walkHitAt_zero_iff x u steps).mpr hit
    rw [Finset.sum_eq_single 0]
    · simp [h0]
    · intro k _ hk
      exact ite_eq_right fun h => hk (walkHitAt_unique h h0)
    · simp
  change (∫ steps, (∑ k ∈ Finset.range (j.val + 1), if walkHitAt x u steps k then
    payoff k (walkPosition u steps k) else 0) ∂(Measure.pi fun _ : Fin N => ProbabilityTheory.expMeasure 1)) = _
  simp_rw [hsum]
  simp [payoff]

private theorem tilted_expMeasure_eq_halfLine (g : ℝ → ℝ) :
    (∫ s, Real.exp s * g s ∂ProbabilityTheory.expMeasure 1) = ∫ s in Ici 0, g s := by
  let ρ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (if 0 ≤ s then Real.exp (-s) else 0)
  have hmeasure : ProbabilityTheory.expMeasure 1 = volume.withDensity ρ := by
    unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
    congr 1
    funext s
    simp [ρ, ProbabilityTheory.gammaPDF, ProbabilityTheory.gammaPDFReal]
  have hm : Measurable ρ := by
    apply Measurable.ennreal_ofReal
    exact Measurable.ite measurableSet_Ici (Real.measurable_exp.comp measurable_neg) measurable_const
  rw [hmeasure, integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae (ae_of_all _ _)
  intro s
  by_cases hs : 0 ≤ s <;> simp [ρ, hs, smul_eq_mul, Real.exp_neg, ← mul_assoc, ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.exp_nonneg s))]

/-- A tilted rate-one step to the left integrates its continuation against
Lebesgue measure on the entire half-line ending at the starting point. -/
theorem tilted_exponential_first_step (u : ℝ) (g : ℝ → ℝ) :
    (∫ s, Real.exp s * g (u - s) ∂ProbabilityTheory.expMeasure 1) = ∫ v in Iic u, g v := by
  rw [tilted_expMeasure_eq_halfLine, ← integral_indicator measurableSet_Ici,
    ← integral_indicator measurableSet_Iic]
  refine Eq.trans ?_ (MeasureTheory.integral_sub_left_eq_self ((Iic u).indicator g) volume u)
  apply integral_congr_ae (ae_of_all _ _)
  intro s
  by_cases hs : 0 ≤ s <;> simp [hs]

/-- Truncating the tilted jump at `a` gives the positive part of `a`. -/
theorem tilted_exponential_step (a : ℝ) :
    (∫ s : ℝ, (if s ≤ a then Real.exp s else 0) ∂ProbabilityTheory.expMeasure 1) = max a 0 := by
  calc
    _ = ∫ s : ℝ, Real.exp s * (Iic a).indicator (fun _ => (1 : ℝ)) s ∂ProbabilityTheory.expMeasure 1 := by
      apply integral_congr_ae (ae_of_all _ _)
      intro s
      by_cases hs : s ≤ a <;> simp [hs]
    _ = ∫ s in Ici (0 : ℝ), (Iic a).indicator (fun _ => (1 : ℝ)) s := tilted_expMeasure_eq_halfLine _
    _ = _ := by
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        inter_comm, Ici_inter_Iic, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc, sub_zero]

/-- With a missed initial crossing, there is only one possible positive
hitting time at level two. Its tilted contribution is the length
`(u − x₂)₊`, independent of the later exponential jumps and of the flow. -/
theorem besselHitFlow_second_level_of_initial_miss {N : ℕ} (θ t : ℝ) (x : Fin N → ℝ)
    (j : Fin N) (hj : j.val = 1) (u y : ℝ) (hmiss : u < particle x 1) :
    besselHitFlow θ t x j u y = max (u - particle x 2) 0 := by
  let : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  let i : Fin N := ⟨0, (Nat.zero_le j.val).trans_lt j.isLt⟩
  have hpos (steps : Fin N → ℝ) : walkPosition u steps 1 = u - steps i := by
    unfold walkPosition
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro a _ hne
      have ha : ¬a.val < 1 := by
        intro hal
        exact hne (Fin.ext (show a.val = 0 by omega))
      simp [ha]
    · simp
  have hhit (steps : Fin N → ℝ) : walkHitAt x u steps 1 ↔ steps i ≤ u - particle x 2 := by
    constructor
    · intro h
      have := h.1
      rw [hpos] at this
      linarith
    · intro h
      refine ⟨?_, fun k hk => ?_⟩
      · rw [hpos]
        linarith
      · have : k = 0 := by omega
        simpa only [this, walkPosition_zero] using hmiss
  let G (r : ℝ) := if r ≤ u - particle x 2 then Real.exp r else 0
  let μ := Measure.pi fun _ : Fin N => ProbabilityTheory.expMeasure 1
  have hG : Measurable G := Measurable.ite measurableSet_Iic Real.measurable_exp measurable_const
  have hm := measurePreserving_eval (fun _ : Fin N => ProbabilityTheory.expMeasure 1) i
  calc
    besselHitFlow θ t x j u y = ∫ steps, G (steps i) ∂μ := by
      unfold besselHitFlow
      apply integral_congr_ae (ae_of_all _ _)
      intro steps
      simp [hj, Finset.sum_range_succ, not_le_of_gt hmiss, hhit, hpos, realPolynomialFlow_one, G]
    _ = ∫ r, G r ∂(μ.map (Function.eval i)) :=
      (integral_map hm.measurable.aemeasurable hG.stronglyMeasurable.aestronglyMeasurable).symm
    _ = max (u - particle x 2) 0 := by
      rw [hm.map_eq]
      exact tilted_exponential_step _

/-- The finite polynomial sum on the left of (70) in the region above all
particles. Here the strict primitive indicators are all one. -/
theorem besselHitPolynomial_expansion (x : ℕ → ℝ) (u : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), Polynomial.C ((u - x (n + 1 - k)) ^ (n - k) /
      ((n - k).factorial : ℝ)) * qPolynomial x (n + 1) k) =
      Polynomial.C (1 / (n.factorial : ℝ)) * (Polynomial.C u - Polynomial.X) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      apply polynomial_eq_of_derivative_eq_of_eval_eq _ _ (x (n + 2))
      · rw [Polynomial.derivative_sum, Finset.sum_range_succ', derivative_coincident_qPolynomial,
          ← ih, ← Finset.sum_neg_distrib]
        simp only [Nat.succ_sub_succ_eq_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
          zero_mul, zero_add, derivative_qPolynomial_succ, qPolynomial_zero, Polynomial.derivative_one,
          mul_zero, add_zero, mul_neg]
        rfl
      · rw [Polynomial.eval_finsetSum, Finset.sum_range_succ']
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, eval_qPolynomial_succ, mul_zero, Finset.sum_const_zero, zero_add,
          Nat.sub_zero, qPolynomial_zero, mul_one]
        ring

/-- Testing the polynomial variable in the strict Dirac-primitive sum (70)
by a linear functional also allows evaluation after the backward flow. -/
def testedBesselWalkExpansion (x : ℕ → ℝ) (n : ℕ) (u : ℝ) (L : Polynomial ℝ →ₗ[ℝ] ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), leftIntegralKernel (n + 1 - k) u (x (n + 1 - k)) *
    L (qPolynomial x (n + 1) k)

/-- The strict Dirac-primitive sum in (70), with `n + 1` the paper level. -/
def besselWalkExpansion (x : ℕ → ℝ) (n : ℕ) (u y : ℝ) : ℝ :=
  testedBesselWalkExpansion x n u (Polynomial.leval y)

private theorem testedBesselWalkExpansion_of_above (x : ℕ → ℝ) (n : ℕ) (u : ℝ)
    (L : Polynomial ℝ →ₗ[ℝ] ℝ) (habove : ∀ k ≤ n, x (n + 1 - k) < u) :
    testedBesselWalkExpansion x n u L = L ((Polynomial.C u - Polynomial.X) ^ n) / (n.factorial : ℝ) := by
  have h := congrArg L (besselHitPolynomial_expansion x u n)
  simp only [← Polynomial.smul_eq_C_mul, map_sum, map_smul, smul_eq_mul] at h
  rw [one_div, ← div_eq_inv_mul] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hi : n + 1 - k - 1 = n - k := by omega
  simp only [leftIntegralKernel, ite_eq_left (habove k hkn), hi]

/-- Above every initial node the first-hit polynomial agrees with the entire
finite sum in (70), including coincident initial nodes. -/
theorem besselWalkExpansion_of_above (x : ℕ → ℝ) (n : ℕ) (u y : ℝ)
    (habove : ∀ k ≤ n, x (n + 1 - k) < u) :
    besselWalkExpansion x n u y = (u - y) ^ n / (n.factorial : ℝ) := by
  simpa [besselWalkExpansion, Polynomial.leval_apply] using
    testedBesselWalkExpansion_of_above x n u (Polynomial.leval y) habove

private theorem qPolynomial_shift_node (x : ℕ → ℝ) (n k : ℕ) (hk : k ≤ n) :
    qPolynomial (fun r => x (r + 1)) n k = qPolynomial x (n + 1) k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      simp only [qPolynomial, Nat.succ_sub_one, ih n (by omega)]

private theorem leftIntegralKernel_primitive (m : ℕ) (u z : ℝ) :
    IntegrableOn (fun v => leftIntegralKernel (m + 1) v z) (Iic u) ∧
    (∫ v in Iic u, leftIntegralKernel (m + 1) v z) = leftIntegralKernel (m + 2) u z := by
  let f (v : ℝ) := (v - z) ^ m / (m.factorial : ℝ)
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hfun : (fun v => leftIntegralKernel (m + 1) v z) = (Ioi z).indicator f := by
    funext v
    by_cases hv : z < v <;> simp [leftIntegralKernel, hv, f]
  rw [hfun, IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Iic, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Iic]
  refine ⟨hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  by_cases hzu : z < u
  · let F (v : ℝ) := (v - z) ^ (m + 1) / ((m + 1).factorial : ℝ)
    have hder (v : ℝ) : HasDerivAt F (f v) v := by
      dsimp [F, f]
      apply ((((hasDerivAt_id v).sub_const z).pow (m + 1)).div_const ((m + 1).factorial : ℝ)).congr_deriv
      simp only [id_eq, Nat.add_one_sub_one, mul_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [← intervalIntegral.integral_of_le hzu.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hder v) (hcont.intervalIntegrable z u)]
    simp [F, leftIntegralKernel, hzu]
  · simp [leftIntegralKernel, hzu]

/-- After a missed initial crossing the strict finite sum in (70) takes
one unweighted integral and removes the first node. This is the deterministic
side of the first-step decomposition. -/
private theorem testedBesselWalkExpansion_succ_of_initial_miss (x : ℕ → ℝ) (n : ℕ) (u : ℝ)
    (L : Polynomial ℝ →ₗ[ℝ] ℝ) (hmiss : u ≤ x 1) :
    testedBesselWalkExpansion x (n + 1) u L =
      ∫ v in Iic u, testedBesselWalkExpansion (fun r => x (r + 1)) n v L := by
  symm
  unfold testedBesselWalkExpansion
  rw [integral_finsetSum]
  · conv_rhs => rw [Finset.sum_range_succ]
    have hend : leftIntegralKernel (n + 1 + 1 - (n + 1)) u (x (n + 1 + 1 - (n + 1))) = 0 := by
      have : n + 1 + 1 - (n + 1) = 1 := by omega
      simp only [this, leftIntegralKernel, ite_eq_right (not_lt_of_ge hmiss)]
    rw [hend, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h₁ : n + 1 - k = (n - k) + 1 := by omega
    have h₂ : n + 1 + 1 - k = (n - k) + 2 := by omega
    rw [integral_mul_const, qPolynomial_shift_node x (n + 1) k (by omega), h₁, h₂,
      (leftIntegralKernel_primitive (n - k) u _).2]
  · intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h₁ : n + 1 - k = (n - k) + 1 := by omega
    rw [h₁]
    exact (leftIntegralKernel_primitive (n - k) u _).1.mul_const _

/-- After a missed initial crossing the strict finite sum in (70) takes
one unweighted integral and removes the first node. This is the deterministic
side of the first-step decomposition. -/
theorem besselWalkExpansion_succ_of_initial_miss (x : ℕ → ℝ) (n : ℕ) (u y : ℝ)
    (hmiss : u ≤ x 1) :
    besselWalkExpansion x (n + 1) u y =
      ∫ v in Iic u, besselWalkExpansion (fun r => x (r + 1)) n v y :=
  testedBesselWalkExpansion_succ_of_initial_miss x n u (Polynomial.leval y) hmiss

/-- All ranks of the strict expansion satisfy the exponential first-step
recursion at a missed initial crossing. -/
theorem besselWalkExpansion_succ_as_exponential_step (x : ℕ → ℝ) (n : ℕ) (u y : ℝ)
    (hmiss : u < x 1) :
    besselWalkExpansion x (n + 1) u y =
      ∫ s, Real.exp s * besselWalkExpansion (fun r => x (r + 1)) n (u - s) y
        ∂ProbabilityTheory.expMeasure 1 :=
  (besselWalkExpansion_succ_of_initial_miss x n u y hmiss.le).trans
    (tilted_exponential_first_step u (fun v => besselWalkExpansion (fun r => x (r + 1)) n v y)).symm


/-- The fixed-time complex polynomial flow is linear in its polynomial input. -/
def polynomialFlowLinear (D : Coefficients) (t : ℂ) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ where
  toFun := polynomialFlow D t
  map_add' p q := by
    let n := max p.natDegree q.natDegree
    rw [polynomialFlow_eq_exp D t n _ (Polynomial.natDegree_add_le _ _),
      polynomialFlow_eq_exp D t n p (le_max_left _ _), polynomialFlow_eq_exp D t n q (le_max_right _ _)]
    simp
  map_smul' c p := by
    rw [polynomialFlow_eq_exp D t p.natDegree _ (Polynomial.natDegree_smul_le c p),
      polynomialFlow_eq_exp D t p.natDegree p le_rfl]
    simp

/-- Evaluation after the polynomial semigroup at fixed real time and space
is a real-linear functional on its polynomial input. -/
def realFlowEvaluation (D : Coefficients) (t y : ℝ) : Polynomial ℝ →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap ∘ₗ ((Polynomial.leval (y : ℂ)).restrictScalars ℝ) ∘ₗ
    ((polynomialFlowLinear D (t : ℂ)).restrictScalars ℝ) ∘ₗ
    (Polynomial.mapAlgHom (Algebra.ofId ℝ ℂ)).toLinearMap

@[simp] theorem realFlowEvaluation_apply (D : Coefficients) (t y : ℝ) (p : Polynomial ℝ) :
    realFlowEvaluation D t y p = realPolynomialFlow D t p y := rfl

private theorem continuous_normalizedPower_test (L : Polynomial ℝ →ₗ[ℝ] ℝ) (d : ℕ) :
    Continuous (fun r : ℝ => L ((Polynomial.C r - Polynomial.X) ^ d) / (d.factorial : ℝ)) := by
  have expand (r : ℝ) : L ((Polynomial.C r - Polynomial.X) ^ d) =
      ∑ k ∈ Finset.range (d + 1), r ^ k * L ((-Polynomial.X) ^ (d - k) * (d.choose k : Polynomial ℝ)) := by
    rw [sub_eq_add_neg, add_pow, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_assoc, ← map_pow, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  simp_rw [expand]
  fun_prop


private theorem expMeasure_ae_nonneg : ∀ᵐ s : ℝ ∂ProbabilityTheory.expMeasure 1, 0 ≤ s := by
  rw [ae_iff]
  simp only [not_le]
  change (volume.withDensity (ProbabilityTheory.exponentialPDF 1)) (Iio 0) = 0
  rw [withDensity_apply _ measurableSet_Iio]
  exact ProbabilityTheory.lintegral_exponentialPDF_of_nonpos le_rfl

private theorem continuous_walkPosition {N : ℕ} (u : ℝ) (k : ℕ) :
    Continuous (fun s : Fin N → ℝ => walkPosition u s k) := by
  unfold walkPosition
  refine continuous_const.sub (continuous_finsetSum _ (fun i _ => ?_))
  by_cases h : i.val < k <;> simp [h, continuous_apply, continuous_const]

private theorem measurableSet_walkHitAt {N : ℕ} (x : Fin N → ℝ) (u : ℝ) (k : ℕ) :
    MeasurableSet {s | walkHitAt x u s k} := by
  unfold walkHitAt
  refine MeasurableSet.inter (measurableSet_le measurable_const (continuous_walkPosition u k).measurable) ?_
  have he : {s : Fin N → ℝ | ∀ j < k, walkPosition u s j < particle x (j + 1)} =
      ⋂ i, ⋂ (_ : i < k), {s : Fin N → ℝ | walkPosition u s i < particle x (i + 1)} := by
    ext s
    simp
  change MeasurableSet {s : Fin N → ℝ | ∀ j < k, walkPosition u s j < particle x (j + 1)}
  rw [he]
  exact MeasurableSet.iInter fun (i : ℕ) => MeasurableSet.iInter fun (_ : i < k) =>
    measurableSet_lt (continuous_walkPosition (N := N) u i).measurable measurable_const

/-- The stopped, tilted sum is integrable at every finite rank for continuous
terminal payoffs. On a hit at `k` the walk position is in `[xₖ₊₁,u]` almost
surely, so each term is dominated by a constant. -/
theorem integrable_tiltedStoppedWalkSum {N : ℕ} (x : Fin N → ℝ) (u : ℝ) (n : ℕ)
    (g : ℕ → ℝ → ℝ) (hg : ∀ d, Continuous (g d)) :
    Integrable (fun s => tiltedStoppedWalkSum x u s n g)
      (Measure.pi fun _ : Fin N => ProbabilityTheory.expMeasure 1) := by
  let : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  have hpos : ∀ᵐ s ∂(Measure.pi fun _ : Fin N => ProbabilityTheory.expMeasure 1), ∀ i, 0 ≤ s i := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin N => ProbabilityTheory.expMeasure 1) i).quasiMeasurePreserving.ae expMeasure_ae_nonneg
  unfold tiltedStoppedWalkSum
  apply integrable_finsetSum
  intro k _
  let f (r : ℝ) := Real.exp (u - r) * g (n - k) r
  have hc : Continuous f := (continuous_const.sub continuous_id).rexp.mul (hg _)
  have hm : Measurable (fun s : Fin N → ℝ => if walkHitAt x u s k then f (walkPosition u s k) else 0) :=
    Measurable.ite (measurableSet_walkHitAt x u k) (hc.comp (continuous_walkPosition u k)).measurable measurable_const
  obtain ⟨C, hC⟩ := (isCompact_Icc.image (f := fun r => ‖f r‖) hc.norm).bddAbove
  apply (integrable_const (max C 0)).mono' hm.aestronglyMeasurable
  filter_upwards [hpos] with s hs
  by_cases h : walkHitAt x u s k
  · simp only [h, ite_true]
    refine le_trans (hC ⟨walkPosition u s k, ⟨h.1, ?_⟩, rfl⟩) (le_max_left _ _)
    unfold walkPosition
    exact sub_le_self _ (Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hs])
  · simpa only [h, ite_false, norm_zero] using (le_max_right C 0)

private theorem integral_pi_first {N : ℕ} (f : (Fin (N + 1) → ℝ) → ℝ)
    (hint : Integrable f (Measure.pi fun _ => ProbabilityTheory.expMeasure 1)) :
    (∫ s, f s ∂(Measure.pi fun _ => ProbabilityTheory.expMeasure 1)) =
      ∫ a, (∫ b, f (Fin.cons a b) ∂(Measure.pi fun _ => ProbabilityTheory.expMeasure 1))
        ∂ProbabilityTheory.expMeasure 1 := by
  let : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  let μ := fun _ : Fin (N + 1) => ProbabilityTheory.expMeasure 1
  let e := (measurePreserving_piFinSuccAbove μ 0).symm
  rw [← e.integral_comp']
  refine (integral_prod (fun z => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => ℝ) 0).symm z))
    ((e.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hint)).trans ?_
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero,
    Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq]
  rfl

private theorem tiltedStoppedWalkSum_of_initial_crossing {N : ℕ} (x : Fin N → ℝ) (u : ℝ)
    (s : Fin N → ℝ) (n : ℕ) (g : ℕ → ℝ → ℝ) (hit : particle x 1 ≤ u) :
    tiltedStoppedWalkSum x u s n g = g n u := by
  have h0 := (walkHitAt_zero_iff x u s).mpr hit
  unfold tiltedStoppedWalkSum
  rw [Finset.sum_eq_single 0]
  · simp [h0]
  · intro k _ hk
    exact ite_eq_right fun h => hk (walkHitAt_unique h h0)
  · simp

/-- Integrating the first-jump decomposition of the actual product-measure
payoff after an initial miss removes the first particle and integrates the
continuation on the half-line ending at `u`. -/
theorem integral_tiltedStoppedWalkSum_succ {N : ℕ} (x : Fin (N + 1) → ℝ) (u : ℝ)
    (n : ℕ) (g : ℕ → ℝ → ℝ) (hg : ∀ d, Continuous (g d)) (hmiss : u < particle x 1) :
    (∫ s, tiltedStoppedWalkSum x u s (n + 1) g
      ∂(Measure.pi fun _ => ProbabilityTheory.expMeasure 1)) =
      ∫ v in Iic u, ∫ s, tiltedStoppedWalkSum (fun i : Fin N => x i.succ) v s n g
        ∂(Measure.pi fun _ => ProbabilityTheory.expMeasure 1) := by
  rw [integral_pi_first _ (integrable_tiltedStoppedWalkSum x u (n + 1) g hg),
    ← tilted_exponential_first_step]
  apply integral_congr_ae (ae_of_all _ _)
  intro a
  rw [← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ _)
  intro b
  simpa only [Fin.cons_zero, Fin.cons_succ] using tiltedStoppedWalkSum_succ_of_initial_miss x u (Fin.cons a b) n g hmiss

private theorem particle_seq_one {N : ℕ} (x : ℕ → ℝ) (hN : 0 < N) :
    particle (fun i : Fin N => x (i.val + 1)) 1 = x 1 := by
  simp [particle, Nat.ne_zero_of_lt hN]

/-- The entire stopped expectation in (70) after application of any
real-linear functional to the terminal polynomial. -/
theorem testedBesselWalkExpansion_eq_stoppedWalk_of_ne {N n : ℕ} (hn : n < N) (x : ℕ → ℝ)
    (hx : AntitoneOn x (Icc 1 N)) (u : ℝ) (L : Polynomial ℝ →ₗ[ℝ] ℝ) (hu : u ≠ x 1) :
    testedBesselWalkExpansion x n u L =
      ∫ s, tiltedStoppedWalkSum (fun i : Fin N => x (i.val + 1)) u s n
        (fun d r => L ((Polynomial.C r - Polynomial.X) ^ d) / (d.factorial : ℝ))
          ∂(Measure.pi fun _ => ProbabilityTheory.expMeasure 1) := by
  let : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  induction n generalizing N x u with
  | zero =>
    simp [testedBesselWalkExpansion, tiltedStoppedWalkSum, leftIntegralKernel, particle_seq_one x hn,
      le_iff_lt_or_eq, Ne.symm hu]
  | succ n ih =>
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 from by omega)
    have h0 := particle_seq_one (N := N+1) x (by omega)
    rcases lt_or_gt_of_ne hu with hmiss | hhit
    · rw [testedBesselWalkExpansion_succ_of_initial_miss x n u L hmiss.le,
        integral_tiltedStoppedWalkSum_succ _ u n _ (continuous_normalizedPower_test L) (h0.symm ▸ hmiss)]
      have htail : AntitoneOn (fun r => x (r + 1)) (Icc 1 N) := by
        intro i hi j hj hij
        exact hx ⟨by omega, by have := hi.2; omega⟩ ⟨by omega, by have := hj.2; omega⟩ (by omega)
      apply setIntegral_congr_ae measurableSet_Iic
      filter_upwards [volume.ae_ne (x (1 + 1))] with v hv
      intro _
      exact ih (by omega) (fun r => x (r + 1)) htail v hv
    · rw [testedBesselWalkExpansion_of_above]
      · simp_rw [tiltedStoppedWalkSum_of_initial_crossing _ u _ _ _ (h0.symm ▸ hhit.le)]
        simp
      · intro k hk
        exact lt_of_le_of_lt (hx ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (by omega)) hhit

/-- Equation (70) for arbitrary rank and weakly decreasing starting nodes.
Away from the first node it identifies the strict finite expansion with the
actual product-measure first-hit expectation with its normalized polynomial
payoff. This also covers repeated starting particles. -/
theorem besselWalkExpansion_eq_stoppedWalk_of_ne {N n : ℕ} (hn : n < N) (x : ℕ → ℝ)
    (hx : AntitoneOn x (Icc 1 N)) (u y : ℝ) (hu : u ≠ x 1) :
    besselWalkExpansion x n u y =
      ∫ s, tiltedStoppedWalkSum (fun i : Fin N => x (i.val + 1)) u s n
        (fun d r => (r - y) ^ d / (d.factorial : ℝ)) ∂(Measure.pi fun _ => ProbabilityTheory.expMeasure 1) := by
  simpa only [besselWalkExpansion, Polynomial.leval_apply, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X] using testedBesselWalkExpansion_eq_stoppedWalk_of_ne hn x hx u (Polynomial.leval y) hu

/-- The version of (70) that can be inserted in a killed transition-density
integral against Lebesgue measure, including at repeated initial nodes. -/
theorem besselWalkExpansion_ae_stoppedWalk {N n : ℕ} (hn : n < N) (x : ℕ → ℝ)
    (hx : AntitoneOn x (Icc 1 N)) (y : ℝ) :
    (fun u => besselWalkExpansion x n u y) =ᵐ[volume] fun u =>
      ∫ s, tiltedStoppedWalkSum (fun i : Fin N => x (i.val + 1)) u s n
        (fun d r => (r - y) ^ d / (d.factorial : ℝ)) ∂(Measure.pi fun _ => ProbabilityTheory.expMeasure 1) := by
  filter_upwards [volume.ae_ne (x 1)] with u hu
  exact besselWalkExpansion_eq_stoppedWalk_of_ne hn x hx u y hu


/-- The killed semigroup acting on the exponential-walk first-hit observable in (21). -/
def besselHitPotential {N : ℕ} (θ : ℝ) (q : KilledBesselTransitions (4 - θ - 2 * (N : ℝ)))
    (x : Fin N → ℝ) (t : ℝ) (v : Fin N × ℝ) (y : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ), q.density t y w * besselHitFlow θ t x v.1 w v.2

private theorem particle_fin_index {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    particle x (i.val + 1) = x i := by
  simp [particle, show i.val + 1 ≤ N by omega]

private theorem antitoneOn_particle {N : ℕ} {x : Fin N → ℝ} (hx : Antitone x) :
    AntitoneOn (particle x) (Icc 1 N) := by
  intro i hi j hj hij
  have hi' : 0 < i ∧ i ≤ N := ⟨hi.1, hi.2⟩
  have hj' : 0 < j ∧ j ≤ N := ⟨hj.1, hj.2⟩
  simp only [particle, dite_eq_left hi', dite_eq_left hj']
  exact hx (show i - 1 ≤ j - 1 by omega)

/-- The actual backward-flow exponential-walk observable in (23) equals the
strict finite primitive sum with the backward flow on its `Q` polynomials.
The first node is the only excluded initial point. -/
theorem besselHitFlow_eq_sum_of_ne {N : ℕ} (θ t : ℝ) (x : Fin N → ℝ) (hx : Antitone x)
    (j : Fin N) (u y : ℝ) (hu : u ≠ particle x 1) :
    besselHitFlow θ t x j u y = ∑ k ∈ Finset.range (j.val + 1),
      leftIntegralKernel (j.val + 1 - k) u (particle x (j.val + 1 - k)) *
      realPolynomialFlow (bessel (θ + 2 * (N : ℝ) - 2 * ((j.val : ℝ) + 1))) (-t)
        (qPolynomial (particle x) (j.val + 1) k) y := by
  let D := bessel (θ + 2 * (N : ℝ) - 2 * ((j.val : ℝ) + 1))
  have h := testedBesselWalkExpansion_eq_stoppedWalk_of_ne j.isLt (particle x)
    (antitoneOn_particle hx) u (realFlowEvaluation D (-t) y) hu
  rw [besselHitFlow_eq_integral_tiltedStoppedWalkSum]
  simpa only [testedBesselWalkExpansion, particle_fin_index, realFlowEvaluation_apply, D] using h.symm

/-- The killed transition-density integral is insensitive to the value of
(70) at the initial crossing point. -/
theorem besselHitPotential_eq_integral_sum {N : ℕ} (θ : ℝ)
    (q : KilledBesselTransitions (4 - θ - 2 * (N : ℝ))) (x : Fin N → ℝ) (hx : Antitone x)
    (t : ℝ) (v : Fin N × ℝ) (z : ℝ) :
    besselHitPotential θ q x t v z = ∫ w in Ioi (0 : ℝ), q.density t z w *
      ∑ k ∈ Finset.range (v.1.val + 1),
        leftIntegralKernel (v.1.val + 1 - k) w (particle x (v.1.val + 1 - k)) *
        realPolynomialFlow (bessel (θ + 2 * (N : ℝ) - 2 * ((v.1.val : ℝ) + 1))) (-t)
          (qPolynomial (particle x) (v.1.val + 1) k) v.2 := by
  apply setIntegral_congr_ae measurableSet_Ioi
  filter_upwards [volume.ae_ne (particle x 1)] with w hw
  intro _
  rw [besselHitFlow_eq_sum_of_ne θ t x hx v.1 w v.2 hw]

/-- Separating the finite sum leaves the one-variable killed semigroup on
the strict primitive and the backward polynomial semigroup on `Q`.
The only extra hypothesis is integrability of each killed-kernel term. -/
theorem besselHitPotential_eq_sum_killed_primitives {N : ℕ} (θ : ℝ)
    (q : KilledBesselTransitions (4 - θ - 2 * (N : ℝ))) (x : Fin N → ℝ) (hx : Antitone x)
    (t : ℝ) (v : Fin N × ℝ) (z : ℝ)
    (hint : ∀ k < v.1.val + 1, IntegrableOn (fun w => q.density t z w *
      leftIntegralKernel (v.1.val + 1 - k) w (particle x (v.1.val + 1 - k))) (Ioi 0)) :
    besselHitPotential θ q x t v z = ∑ k ∈ Finset.range (v.1.val + 1),
      (∫ w in Ioi (0 : ℝ), q.density t z w *
        leftIntegralKernel (v.1.val + 1 - k) w (particle x (v.1.val + 1 - k))) *
      realPolynomialFlow (bessel (θ + 2 * (N : ℝ) - 2 * ((v.1.val : ℝ) + 1))) (-t)
        (qPolynomial (particle x) (v.1.val + 1) k) v.2 := by
  rw [besselHitPotential_eq_integral_sum θ q x hx t v z]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const]
  · intro k hk
    exact (hint k (Finset.mem_range.mp hk)).mul_const _

private theorem besselDiagonal_eq_jet {N : ℕ} (θ : ℝ) (q : KilledBesselTransitions (4 - θ - 2 * (N : ℝ)))
    (x : Fin N → ℝ) (t : ℝ) (v : Fin N × ℝ) :
    (fun y => besselKernel θ q x t (v.1, y) v) = iteratedDeriv (v.1.val + 1) (besselHitPotential θ q x t v) := by
  funext y
  simp only [besselKernel, freeKernel, lt_self_iff_false, ite_false, zero_add]
  rfl

private theorem iteratedDeriv_of_iteratedDeriv (i j : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv i (iteratedDeriv j f) = iteratedDeriv (i + j) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

/-- The differentiation branch of (22) holds for every density and hit observable. -/
theorem besselKernel_eq_viaDiagonal_of_level_le {N : ℕ} (θ : ℝ)
    (q : KilledBesselTransitions (4 - θ - 2 * (N : ℝ))) (x : Fin N → ℝ) (t : ℝ)
    (u v : Fin N × ℝ) (h : v.1 ≤ u.1) :
    besselKernel θ q x t u v = besselKernelViaDiagonal θ q x t u v := by
  rw [besselKernelViaDiagonal, besselDiagonal_eq_jet]
  change _ + iteratedDeriv (u.1.val + 1) (besselHitPotential θ q x t v) u.2 = _
  congr 1
  unfold leftDifferintegral
  split_ifs with h'
  · have he : u.1.val = v.1.val := le_antisymm h' h
    simp only [he, Nat.sub_self, leftIntegral, ite_true]
  · rw [iteratedDeriv_of_iteratedDeriv]
    have hle : v.1.val ≤ u.1.val := h
    have hind : u.1.val + 1 = (u.1.val - v.1.val) + (v.1.val + 1) := by omega
    rw [hind]

/-- The primitive branch of (22). The lower derivative of the integrated
hit observable must have a right-hand extension with vanishing lower jets.
No boundary value of the highest derivative is assumed. -/
theorem besselKernel_eq_viaDiagonal_of_right_jets {N : ℕ} (θ : ℝ)
    (q : KilledBesselTransitions (4 - θ - 2 * (N : ℝ))) (x : Fin N → ℝ) (t : ℝ)
    (u v : Fin N × ℝ) (hlevel : u.1 < v.1) (hy : 0 < u.2)
    (h : ℝ → ℝ)
    (heq : EqOn h (iteratedDeriv (u.1.val + 1) (besselHitPotential θ q x t v)) (Ioc 0 u.2))
    (hreg : ContDiffOn ℝ (v.1.val - u.1.val : ℕ) h (Icc 0 u.2))
    (hzero : ∀ k < v.1.val - u.1.val, iteratedDerivWithin k h (Icc 0 u.2) 0 = 0) :
    besselKernel θ q x t u v = besselKernelViaDiagonal θ q x t u v := by
  rw [besselKernelViaDiagonal, besselDiagonal_eq_jet]
  change _ + iteratedDeriv (u.1.val + 1) (besselHitPotential θ q x t v) u.2 = _
  congr 1
  have hl : u.1.val < v.1.val := hlevel
  rw [leftDifferintegral, ite_eq_left hl.le]
  have hdiff := leftIntegral_iteratedDeriv_of_right_jets (Nat.sub_pos_of_lt hl) hy heq hreg hzero
  rw [iteratedDeriv_of_iteratedDeriv] at hdiff
  have hind : (v.1.val - u.1.val) + (u.1.val + 1) = v.1.val + 1 := by
    omega
  simpa only [hind] using hdiff.symm

/-- For fixed `t,z`, the BESQ shift in §4.4 reads `pⱼ′ = c (pⱼ₊₁ − pⱼ)`
with `c = 1/(2t)`. Only positive arguments occur in this relation. -/
def BesselDimensionShift (N : ℕ) (c : ℝ) (p : ℕ → ℝ → ℝ) : Prop :=
  ∀ j < N, EqOn (deriv (p j)) (fun y => c * (p (j + 1) y - p j y)) (Ioi 0)

private theorem BesselDimensionShift.iterated {N : ℕ} {c : ℝ} {p : ℕ → ℝ → ℝ}
    (hshift : BesselDimensionShift N c p) (hreg : ∀ j ≤ N, ContDiffOn ℝ N (p j) (Ioi 0))
    {j k : ℕ} (hjk : j + k < N) :
    EqOn (iteratedDeriv (k + 1) (p j))
      (fun y => c * (iteratedDeriv k (p (j + 1)) y - iteratedDeriv k (p j) y)) (Ioi 0) := by
  intro y hy
  have hi (a : ℕ) (ha : a ≤ N) : ContDiffAt ℝ k (p a) y :=
    ((hreg a ha y hy).contDiffAt (isOpen_Ioi.mem_nhds hy)).of_le (by exact_mod_cast (show k ≤ N by omega))
  have hEq := (hshift j (by omega)).iteratedDeriv_of_isOpen isOpen_Ioi k hy
  rw [iteratedDeriv_succ', hEq, iteratedDeriv_const_mul_field]
  exact congrArg (c * ·) (iteratedDeriv_fun_sub (hi (j + 1) (by omega)) (hi j (by omega)))

/-- If the dimension-shifted densities have vanishing right limits below the
last row and the last limit is `L`, all lower boundary derivatives vanish.
The highest boundary derivative is exactly `c^N * L`. -/
theorem besselBoundary_jet_of_dimensionShift {N : ℕ} {c L : ℝ} {p : ℕ → ℝ → ℝ}
    (hshift : BesselDimensionShift N c p) (hreg : ∀ j ≤ N, ContDiffOn ℝ N (p j) (Ioi 0))
    (hbase : ∀ j ≤ N, Tendsto (p j) (𝓝[>] (0 : ℝ)) (𝓝 (if j = N then L else 0)))
    (j k : ℕ) (hjk : j + k ≤ N) :
    Tendsto (iteratedDeriv k (p j)) (𝓝[>] (0 : ℝ))
      (𝓝 (if j + k = N then c ^ k * L else 0)) := by
  induction k generalizing j with
  | zero => simpa only [iteratedDeriv_zero, Nat.add_zero, pow_zero, one_mul] using hbase j hjk
  | succ k ih =>
      have hleft := ih (j + 1) (by omega)
      have hright := ih j (by omega)
      have hder := hshift.iterated hreg (j := j) (k := k) (by omega)
      have heq : (fun y => c * (iteratedDeriv k (p (j + 1)) y - iteratedDeriv k (p j) y))
          =ᶠ[𝓝[>] (0 : ℝ)] iteratedDeriv (k + 1) (p j) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hder hy).symm
      have h := ((tendsto_const_nhds (x := c)).mul (hleft.sub hright)).congr' heq
      have hlt : j + k ≠ N := by omega
      have hidx : j + 1 + k = j + (k + 1) := by omega
      by_cases htop : j + (k + 1) = N <;>
        simpa only [hidx, htop, hlt, ite_true, ite_false, sub_zero, mul_zero,
          pow_succ, mul_assoc, mul_left_comm, mul_comm] using h

/-- The corrected critical value in (71). The last shifted density, in
BESQ dimension two, has right limit `exp (−z/(2t))/(2t)`. -/
theorem besselBoundary_theta_two {N : ℕ} {t z : ℝ} (ht : 0 < t) (p : ℕ → ℝ → ℝ)
    (hshift : BesselDimensionShift N (1 / (2 * t)) p)
    (hreg : ∀ j ≤ N, ContDiffOn ℝ N (p j) (Ioi 0))
    (hzero : ∀ j < N, Tendsto (p j) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htwo : Tendsto (p N) (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-z / (2 * t)) / (2 * t)))) :
    (∀ k < N, Tendsto (iteratedDeriv k (p 0)) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    Tendsto (iteratedDeriv N (p 0)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-z / (2 * t)) / (2 * t) ^ (N + 1))) ∧
    0 < Real.exp (-z / (2 * t)) / (2 * t) ^ (N + 1) := by
  have hbase (j : ℕ) (hj : j ≤ N) : Tendsto (p j) (𝓝[>] (0 : ℝ))
      (𝓝 (if j = N then Real.exp (-z / (2 * t)) / (2 * t) else 0)) := by
    rcases hj.eq_or_lt with rfl | hlt
    · simpa using htwo
    · simpa only [ite_eq_right hlt.ne] using hzero j hlt
  have hjet := besselBoundary_jet_of_dimensionShift hshift hreg hbase
  refine ⟨fun k hk => ?_, ?_, by positivity⟩
  · simpa only [Nat.zero_add, ite_eq_right hk.ne] using hjet 0 k (by omega)
  · have h := hjet 0 N (by omega)
    simpa only [Nat.zero_add, ite_true, one_div, div_eq_mul_inv, mul_pow, pow_succ,
      mul_inv_rev, inv_pow, one_pow, one_mul, mul_comm, mul_left_comm, mul_assoc] using h

/-- The analytic factor in the positive-dimensional BESQ transition formula.
The order `ν` corresponds to dimension `2(ν+1)`; the remaining factor in the
arrival coordinate is `y^ν`. The regularized function is the entire series
with coefficients `1 / (k! Γ(ν+k+1))`. -/
def besselDensityAnalyticFactor (ν t z y : ℝ) : ℝ :=
  Real.exp (-(z + y) / (2 * t)) / (2 * t) ^ (ν + 1) *
    (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} ((z * y / (2 * t)^2 : ℝ) : ℂ)).re

/-- The regularized-hypergeometric version of the positive BESQ density. -/
def besselDensitySeries (ν t z y : ℝ) : ℝ :=
  y ^ ν * besselDensityAnalyticFactor ν t z y

/-- The regularized hypergeometric factor is real at real arguments and
has the normalized gamma coefficients used in the BESQ density. -/
theorem besselHypergeometric_ofReal (ν w : ℝ) :
    Complex.regularizedHGFun 0 {(ν:ℂ)+1} (w:ℂ) =
      ((∑' k : ℕ, w^k / ((k.factorial : ℝ) * Real.Gamma (ν+1+k)) : ℝ) : ℂ) := by
  change FormalMultilinearSeries.ofScalarsSum (Complex.regularizedHGFunCoeff 0 {(ν:ℂ)+1}) (w:ℂ) = _
  rw [FormalMultilinearSeries.ofScalars_sum_eq, Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  have hΓ : Complex.Gamma ((ν:ℂ) + 1 + k) = (Real.Gamma (ν + 1 + k) : ℂ) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast] using
      Complex.Gamma_ofReal (ν + 1 + k)
  simp [Complex.regularizedHGFunCoeff, hΓ, div_eq_mul_inv, mul_comm]

/-- The real power series for the BESQ density, with the gamma function
in its normalized coefficients. -/
theorem besselDensitySeries_eq_gammaSeries (ν t z y : ℝ) :
    besselDensitySeries ν t z y = y ^ ν * (Real.exp (-(z+y)/(2*t)) / (2*t)^(ν+1)) *
      ∑' k : ℕ, (z*y/(2*t)^2)^k / ((k.factorial : ℝ) * Real.Gamma (ν + 1 + k)) := by
  let w := z*y/(2*t)^2
  unfold besselDensitySeries besselDensityAnalyticFactor
  change _ * (_ * (Complex.regularizedHGFun 0 {(ν:ℂ)+1} (w:ℂ)).re) = _
  rw [besselHypergeometric_ofReal, Complex.ofReal_re, mul_assoc]

theorem besselDensityAnalyticFactor_analytic (ν t z y : ℝ) :
    AnalyticAt ℝ (besselDensityAnalyticFactor ν t z) y := by
  have h₁ : AnalyticAt ℝ (fun w : ℝ => z * w / (2 * t)^2) y := by
    simp only [div_eq_mul_inv]
    fun_prop
  have h₂ : AnalyticAt ℝ (fun w : ℝ => ((z*w/(2*t)^2:ℝ):ℂ)) y := (Complex.ofRealCLM.analyticAt _).comp h₁
  have h₃ := (Complex.analyticAt_regularizedHGFun_zero (b := {(ν:ℂ) + 1})
    ((z * y / (2*t)^2 : ℝ):ℂ)).restrictScalars (𝕜 := ℝ)
  have hρ := h₃.comp (f := fun w : ℝ => ((z*w/(2*t)^2:ℝ):ℂ)) h₂
  have h₄ := (Complex.reCLM.analyticAt _).comp (f := fun w : ℝ =>
    Complex.regularizedHGFun 0 {(ν:ℂ) + 1} ((z*w/(2*t)^2:ℝ):ℂ)) hρ
  have h₅ : AnalyticAt ℝ (fun w : ℝ => Real.exp (-(z+w)/(2*t)) / (2*t)^(ν+1)) y := by
    simp only [div_eq_mul_inv]
    fun_prop
  exact h₅.mul h₄

private theorem besselDensityFactor_zero_nat (N : ℕ) (t z : ℝ) :
    besselDensityAnalyticFactor (N : ℝ) t z 0 =
      Real.exp (-z/(2*t)) / (2*t)^(N+1) / (N.factorial : ℝ) := by
  have hp : (2*t)^((N:ℝ)+1) = (2*t)^(N+1) := by
    rw [← Nat.cast_add_one, Real.rpow_natCast]
  have hc : Complex.regularizedHGFun 0 {((N:ℝ):ℂ) + 1} 0 = ((1 / (N.factorial:ℝ) : ℝ):ℂ) := by
    simp [Complex.regularizedHGFunCoeff, Complex.Gamma_nat_eq_factorial]
  simp only [besselDensityAnalyticFactor, add_zero, mul_zero, zero_div, Complex.ofReal_zero,
    hp, hc, Complex.ofReal_re]
  ring

/-- Every derivative of order strictly below the BESQ density's boundary
exponent tends to zero. This is computed from the explicit scalar formula,
including nonintegral dimensions. -/
theorem besselDensitySeries_jet_zero {ν : ℝ} (t z : ℝ) (k : ℕ) (hk : (k : ℝ) < ν) :
    Tendsto (iteratedDeriv k (besselDensitySeries ν t z)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let f := besselDensityAnalyticFactor ν t z
  have hf : ContDiff ℝ k f := contDiff_iff_contDiffAt.mpr fun y =>
    (besselDensityAnalyticFactor_analytic ν t z y).contDiffAt
  have hh := Real.contDiff_rpow_const_of_le hk.le
  have hrow : ContDiff ℝ k (besselDensitySeries ν t z) := hh.mul hf
  have hzero : iteratedDeriv k (besselDensitySeries ν t z) 0 = 0 := by
    change iteratedDeriv k (fun y : ℝ => y ^ ν * f y) 0 = 0
    rw [iteratedDeriv_fun_mul hh.contDiffAt hf.contDiffAt]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : (i : ℝ) < ν := lt_of_le_of_lt (by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) hk
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, Real.zero_rpow (sub_pos.mpr hi').ne']
    simp
  have ht : Tendsto (iteratedDeriv k (besselDensitySeries ν t z)) (𝓝[>] (0 : ℝ))
      (𝓝 (iteratedDeriv k (besselDensitySeries ν t z) 0)) :=
    (hrow.continuous_iteratedDeriv' k).continuousAt.continuousWithinAt
  rw [hzero] at ht
  exact ht

/-- At the critical exponent `ν=N` the top right trace is strictly positive,
with its exact coefficient for every source location and positive time. -/
theorem besselDensitySeries_critical_jet (N : ℕ) {t : ℝ} (ht : 0 < t) (z : ℝ) :
    Tendsto (iteratedDeriv N (besselDensitySeries (N : ℝ) t z)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-z/(2*t)) / (2*t)^(N+1))) ∧
      0 < Real.exp (-z/(2*t)) / (2*t)^(N+1) := by
  let f := besselDensityAnalyticFactor (N : ℝ) t z
  have hf : ContDiff ℝ N f := contDiff_iff_contDiffAt.mpr fun y =>
    (besselDensityAnalyticFactor_analytic (N : ℝ) t z y).contDiffAt
  have hnat : besselDensitySeries (N : ℝ) t z = fun y : ℝ => y ^ N * f y := by
    ext y
    simp [besselDensitySeries, f]
  have hh : ContDiff ℝ N (fun y : ℝ => y^N) := by fun_prop
  have hrow := hh.mul hf
  have hzero : iteratedDeriv N (fun y : ℝ => y^N * f y) 0 =
      Real.exp (-z/(2*t)) / (2*t)^(N+1) := by
    rw [iteratedDeriv_fun_mul hh.contDiffAt hf.contDiffAt, Finset.sum_eq_single N]
    · rw [iteratedDeriv_fun_pow_zero]
      simp [f, besselDensityFactor_zero_nat]
      field_simp
    · intro i _ hi
      rw [iteratedDeriv_fun_pow_zero]
      simp [hi]
    · simp
  refine ⟨?_, by positivity⟩
  rw [hnat, ← hzero]
  exact (hrow.continuous_iteratedDeriv' N).continuousAt.continuousWithinAt

private theorem iteratedDeriv_right_congr_of_eqOn {f g : ℝ → ℝ} (h : EqOn f g (Ioi 0)) (k : ℕ) :
    iteratedDeriv k f =ᶠ[𝓝[>] (0 : ℝ)] iteratedDeriv k g := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact h.iteratedDeriv_of_isOpen isOpen_Ioi k hy

/-- Corrected (71) for the killed, transposed BESQ density, assuming exactly
its identification with the explicit positive-dimensional scalar formula on
the interior. The endpoint `θ=2` has the nonzero top trace. For `θ>2` that
trace vanishes as well. -/
theorem besselKilledBoundary_of_transposedSeries {N : ℕ} (θ : ℝ) (hθ : 2 ≤ θ)
    (q : KilledBesselTransitions (4 - θ - 2 * (N : ℝ))) (t z : ℝ) (ht : 0 < t)
    (hrow : EqOn (fun y => q.density t y z) (besselDensitySeries ((N : ℝ) + θ/2 - 1) t z) (Ioi 0)) :
    (∀ k < N, Tendsto (iteratedDeriv k (fun y => q.density t y z)) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (θ = 2 → Tendsto (iteratedDeriv N (fun y => q.density t y z)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-z/(2*t)) / (2*t)^(N+1)))) ∧
    (2 < θ → Tendsto (iteratedDeriv N (fun y => q.density t y z)) (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  refine ⟨fun k hk => ?_, fun h => ?_, fun h => ?_⟩
  · have hk' : (k : ℝ) < N := by exact_mod_cast hk
    have hν : (k : ℝ) < (N : ℝ) + θ/2 - 1 := by linarith
    exact (besselDensitySeries_jet_zero t z k hν).congr' (iteratedDeriv_right_congr_of_eqOn hrow k).symm
  · have he : (N : ℝ) + θ/2 - 1 = N := by linarith
    rw [he] at hrow
    exact (besselDensitySeries_critical_jet N ht z).1.congr' (iteratedDeriv_right_congr_of_eqOn hrow N).symm
  · exact (besselDensitySeries_jet_zero t z N (by linarith :
      (N : ℝ) < (N : ℝ) + θ/2 - 1)).congr' (iteratedDeriv_right_congr_of_eqOn hrow N).symm


end
end ExactSolIPS
