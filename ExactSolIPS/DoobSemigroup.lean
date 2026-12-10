module

public import ExactSolIPS.ContinuousChainContraction

/-!
# Positive-time Chapman--Kolmogorov for the strict-start Doob density

Scalar convolution is an explicit pointwise statement for the selected density
version. It is not inferred merely from a measure-level transition identity.
The determinant contraction and all its integrability are proved using actual
ordered continuous Andréief. Positivity, killed-law identification, collision
boundary values, and confluent initial extensions remain separate obligations.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Positive-time pointwise scalar density convolution, with integrability and
the precise selected density version both explicit. -/
def ScalarDensityChapmanKolmogorov (I : Interval) (p : ScalarDensity) : Prop :=
  ∀ s > 0, ∀ t > 0, ∀ a ∈ I.carrier, ∀ b ∈ I.carrier,
    IntegrableOn (fun u => p s a u * p t u b) I.carrier volume ∧
      (∫ u in I.carrier, p s a u * p t u b) = p (s + t) a b

/-- The scalar determinant product contracts on the actual ordered chamber,
with normalization exactly one and absolute integrability proved by Andréief. -/
theorem scalarTransitionDeterminant_convolution {N : ℕ} (I : Interval) (p : ScalarDensity)
    (hCK : ScalarDensityChapmanKolmogorov I p) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (x z : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (hz : ∀ j, z j ∈ I.carrier) :
    IntegrableOn (fun y => scalarTransitionDeterminant p s x y *
      scalarTransitionDeterminant p t y z) {y | strictChamber I y}
      (Measure.pi fun _ : Fin N => volume) ∧
    (∫ y in {y | strictChamber I y}, scalarTransitionDeterminant p s x y *
      scalarTransitionDeterminant p t y z ∂Measure.pi fun _ : Fin N => volume) =
        scalarTransitionDeterminant p (s + t) x z := by
  have h := ordered_boundary_link_contraction I (fun i u => p s (x i) u)
    (p t) z (fun i j => (hCK s hs t ht (x i) (hx i) (z j) (hz j)).1)
  have heq : (fun y => (Matrix.of (fun i j => p s (x i) (y j))).det *
      fixedRowLinkDeterminant (p t) y z) = fun y =>
      scalarTransitionDeterminant p s x y * scalarTransitionDeterminant p t y z := rfl
  rw [heq] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hm : (Matrix.of (fun i j => ∫ u in I.carrier, p s (x i) u * p t u (z j))) =
      Matrix.of (fun i j => p (s + t) (x i) (z j)) := by
    ext i j
    exact (hCK s hs t ht (x i) (hx i) (z j) (hz j)).2
  rw [hm]
  rfl

/-- On a collision-free intermediate row, the Vandermonde and time factors
cancel exactly before integration. This is finite algebra, with no stochastic
or Poisson representation involved. -/
theorem doobDensity_product_factor {N : ℕ} (C₀ : Coefficients) (p : ScalarDensity)
    (s t : ℝ) (x y z : Fin N → ℝ) (hy : Function.Injective y) :
    doobDensity C₀ p s x y * doobDensity C₀ p t y z =
      (Real.exp (-(s + t) * vandermondeEigenvalue C₀ N) * vandermonde z / vandermonde x) *
        (scalarTransitionDeterminant p s x y * scalarTransitionDeterminant p t y z) := by
  have hv : vandermonde y ≠ 0 := vandermonde_ne_zero_of_injective y hy
  have hexp : Real.exp (-s * vandermondeEigenvalue C₀ N) *
      Real.exp (-t * vandermondeEigenvalue C₀ N) =
      Real.exp (-(s + t) * vandermondeEigenvalue C₀ N) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hratio : (vandermonde y / vandermonde x) *
      (vandermonde z / vandermonde y) = vandermonde z / vandermonde x := by
    field_simp
  calc
    _ = (Real.exp (-s * vandermondeEigenvalue C₀ N) *
          Real.exp (-t * vandermondeEigenvalue C₀ N)) *
        ((vandermonde y / vandermonde x) * (vandermonde z / vandermonde y)) *
        (scalarTransitionDeterminant p s x y * scalarTransitionDeterminant p t y z) := by
      unfold doobDensity scalarTransitionDeterminant
      ring
    _ = _ := by rw [hexp, hratio]; ring

/-- Positive-time Chapman--Kolmogorov for the strict-start Doob
density, on the actual strict ordered chamber. The only scalar input is the
explicit pointwise CK contract for the selected scalar density version. -/
theorem doobDensity_chapmanKolmogorov_of_density {N : ℕ} (I : Interval) (C₀ : Coefficients)
    (p : ScalarDensity) (hCK : ScalarDensityChapmanKolmogorov I p)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x z : Fin N → ℝ)
    (hx : strictChamber I x) (hz : strictChamber I z) :
    IntegrableOn (fun y => doobDensity C₀ p s x y * doobDensity C₀ p t y z)
      {y | strictChamber I y} (Measure.pi fun _ : Fin N => volume) ∧
    (∫ y in {y | strictChamber I y},
      doobDensity C₀ p s x y * doobDensity C₀ p t y z
      ∂Measure.pi fun _ : Fin N => volume) = doobDensity C₀ p (s + t) x z := by
  let c := Real.exp (-(s + t) * vandermondeEigenvalue C₀ N) * vandermonde z / vandermonde x
  have hdet := scalarTransitionDeterminant_convolution I p hCK s t hs ht x z hx.1 hz.1
  have hae : (fun y => doobDensity C₀ p s x y * doobDensity C₀ p t y z) =ᵐ[
      (Measure.pi fun _ : Fin N => (volume : Measure ℝ)).restrict {y | strictChamber I y}]
      (fun y => c * (scalarTransitionDeterminant p s x y *
        scalarTransitionDeterminant p t y z)) := by
    filter_upwards [ae_restrict_mem (measurableSet_strictChamber I N)
      (μ := Measure.pi fun _ : Fin N => (volume : Measure ℝ))] with y hy
    exact doobDensity_product_factor C₀ p s t x y z hy.2.injective
  refine ⟨(hdet.1.const_mul c).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_const_mul, hdet.2]
  unfold c doobDensity scalarTransitionDeterminant
  ring

/-- Positive-time Doob composition for the scalar transition package. -/
theorem doobDensity_chapmanKolmogorov {N : ℕ} (I : Interval) (C₀ : Coefficients)
    (p : ScalarTransitions I C₀) (hCK : ScalarDensityChapmanKolmogorov I p.density)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x z : Fin N → ℝ)
    (hx : strictChamber I x) (hz : strictChamber I z) :
    IntegrableOn (fun y => doobDensity C₀ p.density s x y * doobDensity C₀ p.density t y z)
      {y | strictChamber I y} (Measure.pi fun _ : Fin N => volume) ∧
    (∫ y in {y | strictChamber I y},
      doobDensity C₀ p.density s x y * doobDensity C₀ p.density t y z
      ∂Measure.pi fun _ : Fin N => volume) = doobDensity C₀ p.density (s + t) x z :=
  doobDensity_chapmanKolmogorov_of_density I C₀ p.density hCK s t hs ht x z hx hz

end
end ExactSolIPS
