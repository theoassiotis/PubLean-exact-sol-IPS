module

public import ExactSolIPS.ReflectedBiorthogonality

@[expose] public section

open MeasureTheory Polynomial Filter Set
open scoped BigOperators Topology

namespace ExactSolIPS
noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Equation (58), indexed by the source column `k`: its signed lower index is
`n-k`, which may be negative when the two kernel levels differ. -/
def reflectedPsi58 {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ) (n k : ℕ) (y : ℝ) : ℝ :=
  leftIntegral I (N - n)
    (fun z => iteratedDeriv (N - k) (fun u : ℝ => levelDensity p N t u z)
      (particle x k)) y

/-- Proposition 4.12, equation (62), for all source columns `k=1,…,N`.
`leftDifferintegral I n k` implements the signed order `n-k`. -/
def reflectedPsi62 {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ) (n k : ℕ) (y : ℝ) : ℝ :=
  (-1 : ℝ) ^ ((N : ℤ) - k) * Real.exp (reflectedLevelExponent C₀ N k t) *
    leftDifferintegral I n k (levelDensity p k t (particle x k)) y

/-- The remaining scalar-kernel representation theorem (62), explicitly named.
It is not an assumption of the principal theorem and is not proved
by the finite kernel algebra below. -/
def ReflectedPsi62Representation {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) : Prop :=
  ∀ (x : Fin N → ℝ), (∀ a, x a ∈ I.carrier) →
    ∀ (t : ℝ), 0 < t → ∀ (n k : ℕ),
    1 ≤ n → n ≤ N → 1 ≤ k → k ≤ N →
    ∀ y ∈ I.carrier, reflectedPsi58 p x t n k y = reflectedPsi62 p x t n k y

/-- Equation (57), with the source's signed Ψ indices and exact Φ from (63). -/
def reflectedBiorthogonalKernel {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ)
    (u v : Fin N × ℝ) : ℝ :=
  freeKernel u.1 v.1 u.2 v.2 +
    ∑ k ∈ Finset.Icc 1 (v.1.val + 1), reflectedPsi58 p x t (u.1.val + 1) k u.2 *
      reflectedPhiReal C₀ N (v.1.val + 1) (particle x) t (v.1.val + 1 - k) v.2

/-- The same finite kernel after inserting the alternative Ψ representation (62). -/
def reflectedBiorthogonalKernel62 {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ)
    (u v : Fin N × ℝ) : ℝ :=
  freeKernel u.1 v.1 u.2 v.2 +
    ∑ k ∈ Finset.Icc 1 (v.1.val + 1), reflectedPsi62 p x t (u.1.val + 1) k u.2 *
      reflectedPhiReal C₀ N (v.1.val + 1) (particle x) t (v.1.val + 1 - k) v.2

/-- The exact real scalar normalization of equation (63). -/
theorem reflectedPhiReal_eq_normalized_flow (C₀ : Coefficients) (N n : ℕ)
    (x : ℕ → ℝ) (t : ℝ) (j : ℕ) (y : ℝ) :
    reflectedPhiReal C₀ N n x t j y =
      (-1 : ℝ) ^ ((j : ℤ) + n - N) * Real.exp (-reflectedLevelExponent C₀ N n t) *
        realPolynomialFlow (C₀.atLevel N n) (-t) (qPolynomial x n j) y := by
  have hScalar : (-1 : ℂ) ^ ((j : ℤ) + n - N) *
      Complex.exp (-(reflectedLevelExponent C₀ N n t : ℂ)) =
      (((-1 : ℝ) ^ ((j : ℤ) + n - N) *
        Real.exp (-reflectedLevelExponent C₀ N n t) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_one]
  rw [reflectedPhiReal, reflectedPhi, eval_smul, smul_eq_mul, hScalar, Complex.re_ofReal_mul]
  simp only [realPolynomialFlow, Complex.ofReal_neg]

/-- The scalar factors of (62) and (63) produce exactly the exponential in (16).
There is no residual sign. -/
theorem reflected_kernel_normalization (C₀ : Coefficients) (N n k : ℕ)
    (hkn : k ≤ n) (hnN : n ≤ N) (t : ℝ) :
    ((-1 : ℝ) ^ ((N : ℤ) - k) * Real.exp (reflectedLevelExponent C₀ N k t)) *
      ((-1 : ℝ) ^ (((n - k : ℕ) : ℤ) + n - N) *
        Real.exp (-reflectedLevelExponent C₀ N n t)) =
      Real.exp (t * ∑ h ∈ Finset.Ico k n, C₀.c N h) := by
  rw [mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← Real.exp_add]
  have hsign : (N : ℤ) - k + (((n - k : ℕ) : ℤ) + n - N) =
      ((n - k : ℕ) : ℤ) + ((n - k : ℕ) : ℤ) := by omega
  rw [hsign, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  simp only [zpow_natCast]
  have hpow : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [hpow, one_mul]
  congr 1
  unfold reflectedLevelExponent
  rw [← Finset.sum_Ico_consecutive (fun h => C₀.c N h) hkn hnN]
  ring

/-- One summand of the implicit kernel after the exact Ψ/Φ normalizations cancel. -/
theorem reflectedPsi62_mul_reflectedPhiReal {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ)
    (m n k : ℕ) (hkn : k ≤ n) (hnN : n ≤ N) (y₁ y₂ : ℝ) :
    reflectedPsi62 p x t m k y₁ * reflectedPhiReal C₀ N n (particle x) t (n - k) y₂ =
      Real.exp (t * ∑ h ∈ Finset.Ico k n, C₀.c N h) *
        leftDifferintegral I m k (levelDensity p k t (particle x k)) y₁ *
        realPolynomialFlow (C₀.atLevel N n) (-t) (qPolynomial (particle x) n (n - k)) y₂ := by
  rw [reflectedPsi62, reflectedPhiReal_eq_normalized_flow]
  calc
    _ = (((-1 : ℝ) ^ ((N : ℤ) - k) * Real.exp (reflectedLevelExponent C₀ N k t)) *
        ((-1 : ℝ) ^ (((n - k : ℕ) : ℤ) + n - N) *
          Real.exp (-reflectedLevelExponent C₀ N n t))) *
        leftDifferintegral I m k (levelDensity p k t (particle x k)) y₁ *
        realPolynomialFlow (C₀.atLevel N n) (-t) (qPolynomial (particle x) n (n - k)) y₂ := by ring
    _ = _ := by rw [reflected_kernel_normalization C₀ N n k hkn hnN t]

/-- The local fundamental-theorem-of-calculus input for successive left primitives.
In applications it follows from continuity and the weighted integrability of the
scalar transition density. It imposes no derivative/integral cancellation conclusion. -/
def LeftPrimitiveDerivativeTower (I : Interval) (f : ℝ → ℝ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ y ∈ I.carrier,
    HasDerivAt (leftIntegral I k f) (leftIntegral I (k - 1) f y) y

/-- A nonnegative signed order is exactly an ordinary iterated derivative. -/
theorem leftDifferintegral_of_le {I : Interval} (f : ℝ → ℝ) (m k : ℕ) (hkm : k ≤ m) :
    leftDifferintegral I m k f = iteratedDeriv (m - k) f := by
  funext y
  by_cases hmk : m ≤ k
  · have he : m = k := by omega
    simp [leftDifferintegral, he, leftIntegral]
  · simp [leftDifferintegral, hmk]

/-- Local cancellation of arbitrary derivatives against left antiderivatives,
including the derivative-dominated case `k<m`. No unproved boundary cancellation
of an integral of a derivative is used. -/
theorem iteratedDeriv_leftIntegral {I : Interval} (f : ℝ → ℝ)
    (hTower : LeftPrimitiveDerivativeTower I f) (m k : ℕ) (y : ℝ)
    (hy : y ∈ I.carrier) :
    iteratedDeriv m (leftIntegral I k f) y = leftDifferintegral I m k f y := by
  induction m generalizing y with
  | zero => simp [leftDifferintegral]
  | succ m ih =>
    by_cases hmk : m < k
    · have hEq : iteratedDeriv m (leftIntegral I k f) =ᶠ[𝓝 y]
          leftIntegral I (k - m) f := by
        filter_upwards [I.isOpen_carrier.mem_nhds hy] with z hz
        rw [ih z hz]
        simp [leftDifferintegral, Nat.le_of_lt hmk]
      rw [iteratedDeriv_succ, hEq.deriv_eq,
        (hTower (k - m) (by omega) y hy).deriv]
      have hs : k - m - 1 = k - (m + 1) := by omega
      simp [leftDifferintegral, show m + 1 ≤ k by omega, hs]
    · have hkm : k ≤ m := by omega
      have hEq : iteratedDeriv m (leftIntegral I k f) =ᶠ[𝓝 y]
          iteratedDeriv (m - k) f := by
        filter_upwards [I.isOpen_carrier.mem_nhds hy] with z hz
        rw [ih z hz, leftDifferintegral_of_le f m k hkm]
      rw [iteratedDeriv_succ, hEq.deriv_eq,
        leftDifferintegral_of_le f (m + 1) k (by omega)]
      have hs : m + 1 - k = m - k + 1 := by omega
      rw [hs, iteratedDeriv_succ]

/-- Finite derivative linearity and local primitive cancellation identify the
kernel with (62) inserted with the expanded formula (15)–(17). -/
theorem reflectedBiorthogonalKernel62_eq_reflectedKernel
    {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ)
    (u v : Fin N × ℝ) (hu : u.2 ∈ I.carrier)
    (hTower : ∀ k ∈ Finset.Icc 1 (v.1.val + 1),
      LeftPrimitiveDerivativeTower I (levelDensity p k t (particle x k)))
    (hSmooth : ∀ k ∈ Finset.Icc 1 (v.1.val + 1),
      ContDiffAt ℝ (u.1.val + 1 : ℕ)
        (leftIntegral I k (levelDensity p k t (particle x k))) u.2) :
    reflectedBiorthogonalKernel62 p x t u v = reflectedKernel p x t u v := by
  have hnN : v.1.val + 1 ≤ N := by omega
  have hTerms : ∀ k ∈ Finset.Icc 1 (v.1.val + 1),
      ContDiffAt ℝ (u.1.val + 1 : ℕ) (fun y₁ : ℝ =>
        Real.exp (t * ∑ h ∈ Finset.Ico k (v.1.val + 1), C₀.c N h) *
          leftIntegral I k (levelDensity p k t (particle x k)) y₁ *
          realPolynomialFlow (C₀.atLevel N (v.1.val + 1)) (-t)
            (qPolynomial (particle x) (v.1.val + 1) (v.1.val + 1 - k)) v.2) u.2 := by
    intro k hk
    exact (contDiffAt_const.mul (hSmooth k hk)).mul contDiffAt_const
  unfold reflectedBiorthogonalKernel62 reflectedKernel
  rw [iteratedDeriv_fun_sum hTerms]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [reflectedPsi62_mul_reflectedPhiReal p x t _ _ _ (Finset.mem_Icc.mp hk).2 hnN,
    iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_leftIntegral _ (hTower k hk) _ _ _ hu]

/-- Inserting the named Proposition 4.12 representation input into (57). -/
theorem reflectedBiorthogonalKernel_eq_62 {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (hRepresentation : ReflectedPsi62Representation p)
    (x : Fin N → ℝ) (hNodes : ∀ a, x a ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (u v : Fin N × ℝ) (hu : u.2 ∈ I.carrier) :
    reflectedBiorthogonalKernel p x t u v = reflectedBiorthogonalKernel62 p x t u v := by
  unfold reflectedBiorthogonalKernel reflectedBiorthogonalKernel62
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [hRepresentation x hNodes t ht (u.1.val + 1) k (by omega) (by omega)
    (Finset.mem_Icc.mp hk).1 (by have := (Finset.mem_Icc.mp hk).2; omega) u.2 hu]

/-- The source §4.2 kernel identification, with all outstanding scalar analytic
inputs explicit. No Fredholm or stochastic law conclusion is assumed or asserted. -/
theorem reflectedBiorthogonalKernel_eq_reflectedKernel
    {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (hRepresentation : ReflectedPsi62Representation p)
    (x : Fin N → ℝ) (hNodes : ∀ a, x a ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (u v : Fin N × ℝ) (hu : u.2 ∈ I.carrier)
    (hTower : ∀ k ∈ Finset.Icc 1 (v.1.val + 1),
      LeftPrimitiveDerivativeTower I (levelDensity p k t (particle x k)))
    (hSmooth : ∀ k ∈ Finset.Icc 1 (v.1.val + 1),
      ContDiffAt ℝ (u.1.val + 1 : ℕ)
        (leftIntegral I k (levelDensity p k t (particle x k))) u.2) :
    reflectedBiorthogonalKernel p x t u v = reflectedKernel p x t u v := by
  rw [reflectedBiorthogonalKernel_eq_62 p hRepresentation x hNodes t ht u v hu]
  exact reflectedBiorthogonalKernel62_eq_reflectedKernel p x t u v hu hTower hSmooth

end
end ExactSolIPS
