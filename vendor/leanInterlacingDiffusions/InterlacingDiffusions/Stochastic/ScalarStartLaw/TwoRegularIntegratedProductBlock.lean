module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSiegmundCDFJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularProductBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityTime

/-! Actual compact terminal tests for the two-wall diffusion block. The
real scalar time argument is the remaining time. -/

@[expose] public section
noncomputable section

open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Interval

namespace InterlacingDiffusions

/-- Changing anchor on the physical closed interval multiplies the scale
density by a single constant, including at both regular walls. -/
theorem ScalarTwoRegularExtension.scaleDensity_change_anchor
    {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u)
    {c₀ c x : ℝ} (hc₀ : c₀ ∈ Icc l u) (hc : c ∈ Icc l u) (hx : x ∈ Icc l u) :
    scalarScaleDensity a b c₀ 1 x =
      scalarScaleDensity a b c₀ 1 c * scalarScaleDensity a b c 1 x := by
  rw [← E.scaleDensity_eq hc₀ hx, ← E.scaleDensity_eq hc₀ hc, ← E.scaleDensity_eq hc hx]
  have hCont : Continuous (fun z => E.drift z / E.diffusion z) :=
    continuousOn_univ.mp E.regular.ratio_continuousOn
  simp only [scalarScaleDensity, one_mul]
  rw [← Real.exp_add, ← neg_add, intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable c₀ c) (hCont.intervalIntegrable c x)]

/-- A constant change in the scale normalization multiplies lower columns
and lower rows by reciprocal factors, leaving the source determinant fixed. -/
theorem diffusionBlockDensity_scale_normalization {nx ny : ℕ}
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (p cdf phat : ℝ → ℝ → ℝ)
    (m : ℝ → ℝ) {d : ℝ} (hd : d ≠ 0)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ) :
    diffusionBlockDensity rank p cdf phat (fun z => d * m z) x xp y yp =
      diffusionBlockDensity rank p cdf phat m x xp y yp := by
  let M := diffusionBlockMatrix rank p cdf phat m x xp y yp
  let C : Fin nx ⊕ Fin ny → ℝ := Sum.elim (fun _ => 1) (fun _ => d)
  let L : Fin nx ⊕ Fin ny → ℝ := Sum.elim (fun _ => 1) (fun _ => d⁻¹)
  have hMatrix : diffusionBlockMatrix rank p cdf phat (fun z => d * m z) x xp y yp =
      Matrix.of (fun i j => L i * (Matrix.of (fun k q => C q * M k q)) i j) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change p (x i) (xp j) = 1 * (1 * p (x i) (xp j))
        simp only [one_mul]
      | inr j =>
        change (d * m (yp j)) * (cdf (x i) (yp j) - rank i j) =
          1 * (d * (m (yp j) * (cdf (x i) (yp j) - rank i j)))
        rw [one_mul,mul_assoc]
    | inr i =>
      cases j with
      | inl j =>
        change -(d * m (y i))⁻¹ * deriv (fun v => p v (xp j)) (y i) =
          d⁻¹ * (1 * (-(m (y i))⁻¹ * deriv (fun v => p v (xp j)) (y i)))
        rw [one_mul,_root_.mul_inv_rev]
        ring
      | inr j =>
        change phat (y i) (yp j) = d⁻¹ * (d * phat (y i) (yp j))
        rw [inv_mul_cancel_left₀ hd]
  unfold diffusionBlockDensity
  rw [hMatrix, Matrix.det_mul_column, Matrix.det_mul_row]
  simp only [Fintype.prod_sum_type, L, C, Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one,
    one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hd, one_pow, one_mul]

end InterlacingDiffusions

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u)

/-- Literal terminal block against the actual two-wall scalar laws, with
original primal scale at the midpoint and the actual killed dual density. -/
def actualTwoRegularProductBlockTest {nx ny : ℕ}
    (μ : Measure (Fin nx ⊕ Fin ny → ℝ)) (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (f : (Fin nx ⊕ Fin ny → ℝ) → ℝ) (t : ℝ) (z : Fin nx ⊕ Fin ny → ℝ) : ℝ :=
  productBlockTest μ rank
    (fun r => F.reflectedLebesgueDensity hlu hNull Lb hb R r.toNNReal)
    (fun r => F.reflectedClosedRealCDF hlu r.toNNReal)
    (actualLifetimeRegularDensityReal G (dualInteriorRegular (E := E)) hNull hc
      (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)))
    (scalarScaleDensity a b ((l+u)/2) 1) f t z

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
