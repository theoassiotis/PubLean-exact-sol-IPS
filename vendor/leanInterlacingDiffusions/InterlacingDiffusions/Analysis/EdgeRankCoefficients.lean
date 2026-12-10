module

public import InterlacingDiffusions.Analysis.EdgeScalarConjugacy

/-! The rank-dependent coefficients of equations (51) and (52) in §4. -/

@[expose] public section
noncomputable section

open Set

namespace InterlacingDiffusions

/-- The quadratic diffusion coefficient common to the edge ranks. -/
def edgeQuadraticDiffusion (a₀ a₁ a₂ x : ℝ) : ℝ := a₀ + a₁*x + a₂*x^2

/-- The affine drift at source rank `k` in an `n`-level array. -/
def edgeRankDrift (a₁ a₂ b₀ b₁ : ℝ) (n k : ℕ) (x : ℝ) : ℝ :=
  b₀ + ((n : ℝ) - k)*a₁ + (b₁ + 2*((n : ℝ) - k)*a₂)*x

/-- The constant in (54), obtained by differentiating rank `k+1`. -/
def edgeAdjacentDriftSlope (a₂ b₁ : ℝ) (n k : ℕ) : ℝ :=
  b₁ + 2*((n : ℝ) - (k : ℝ) - 1)*a₂

theorem hasDerivAt_edgeQuadraticDiffusion (a₀ a₁ a₂ x : ℝ) :
    HasDerivAt (edgeQuadraticDiffusion a₀ a₁ a₂) (a₁ + 2*a₂*x) x := by
  have h := ((hasDerivAt_const x a₀).add ((hasDerivAt_id x).const_mul a₁)).add
    (((hasDerivAt_id x).pow 2).const_mul a₂)
  convert h using 1
  · rfl
  · simp
    ring

theorem hasDerivAt_edgeRankDrift_succ (a₁ a₂ b₀ b₁ : ℝ) (n k : ℕ) (x : ℝ) :
    HasDerivAt (edgeRankDrift a₁ a₂ b₀ b₁ n (k+1))
      (edgeAdjacentDriftSlope a₂ b₁ n k) x := by
  have h := (hasDerivAt_const x (b₀ + ((n : ℝ) - ((k+1 : ℕ) : ℝ))*a₁)).add
    ((hasDerivAt_id x).const_mul (b₁ + 2*((n : ℝ) - ((k+1 : ℕ) : ℝ))*a₂))
  convert h using 1
  · rfl
  · simp only [edgeAdjacentDriftSlope,Nat.cast_add,Nat.cast_one,zero_add,mul_one]
    ring

/-- The lower rank is precisely the generator shift used in the actual
scalar conjugacy, with the same quadratic diffusion function. -/
theorem edgeRankDrift_eq_edgeShift (a₀ a₁ a₂ b₀ b₁ : ℝ) (n k : ℕ) :
    edgeRankDrift a₁ a₂ b₀ b₁ n k =
      fun x => deriv (edgeQuadraticDiffusion a₀ a₁ a₂) x + edgeRankDrift a₁ a₂ b₀ b₁ n (k+1) x := by
  funext x
  rw [(hasDerivAt_edgeQuadraticDiffusion a₀ a₁ a₂ x).deriv]
  simp only [edgeRankDrift,Nat.cast_add,Nat.cast_one]
  ring

end InterlacingDiffusions
