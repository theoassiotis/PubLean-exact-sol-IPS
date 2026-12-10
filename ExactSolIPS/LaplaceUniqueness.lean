module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Set MeasureTheory Polynomial

namespace ExactSolIPS

noncomputable section

private def continuousMapIntegral {S : Set ℝ} [CompactSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] : C(S, ℝ) →L[ℝ] ℝ := by
  have hInt (f : C(S, ℝ)) : Integrable f μ :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall f.norm_coe_le_norm)
  let T : C(S, ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x, f x ∂μ
    map_add' := fun f g => integral_add (hInt f) (hInt g)
    map_smul' := fun r f => integral_smul r f }
  exact T.mkContinuous (μ.real univ) fun f => by
    simpa [T, mul_comm] using
      (norm_integral_le_of_norm_le_const (μ := μ) (C := ‖f‖)
        (Filter.Eventually.of_forall f.norm_coe_le_norm))

private theorem ext_compact_measure_of_moments {S : Set ℝ} [CompactSpace S]
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ x : S, x.val ^ n ∂μ) = ∫ x : S, x.val ^ n ∂ν) : μ = ν := by
  let E : Set C(S, ℝ) := {f | continuousMapIntegral μ f = continuousMapIntegral ν f}
  have hClosed : IsClosed E := isClosed_eq (continuousMapIntegral μ).continuous
    (continuousMapIntegral ν).continuous
  have hPoly : closure (polynomialFunctions S : Set C(S, ℝ)) ⊆ E := by
    apply closure_minimal _ hClosed
    rw [polynomialFunctions_coe]
    rintro _ ⟨p, rfl⟩
    change continuousMapIntegral μ ((toContinuousMapOnAlgHom S) p) =
      continuousMapIntegral ν ((toContinuousMapOnAlgHom S) p)
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      change (∫ x : S, (monomial n a).eval x.val ∂μ) = ∫ x : S, (monomial n a).eval x.val ∂ν
      simp only [eval_monomial, integral_const_mul, h n]
  rw [← Subalgebra.topologicalClosure_coe, polynomialFunctions.topologicalClosure] at hPoly
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact hPoly (show f.toContinuousMap ∈ (⊤ : Subalgebra ℝ C(S, ℝ)) from trivial)

/-- The nonnegative integer Laplace tests determine a finite measure on the
nonnegative half-line. The pushforward by `e⁻ˣ` has the same moments on `[0,1]`. -/
theorem eq_of_laplace_nat_of_nonnegative {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : 0 ≤ᵐ[μ] id) (hν : 0 ≤ᵐ[ν] id)
    (hLaplace : ∀ n : ℕ, (∫ x, Real.exp (-(n : ℝ) * x) ∂μ) =
      ∫ x, Real.exp (-(n : ℝ) * x) ∂ν) : μ = ν := by
  let S := Icc (0 : ℝ) 1
  let e (x : ℝ) : S := ⟨Real.exp (-max x 0), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right x 0))⟩
  let f (y : S) : ℝ := -Real.log y.val
  have he : Measurable e := ((Real.continuous_exp.comp ((continuous_id.max continuous_const).neg)).subtype_mk _).measurable
  have hf : Measurable f := (Real.measurable_log.comp measurable_subtype_coe).neg
  have hInv {ρ : Measure ℝ} (hρ : 0 ≤ᵐ[ρ] id) : (ρ.map e).map f = ρ := by
    rw [Measure.map_map hf he]
    calc
      ρ.map (f ∘ e) = ρ.map id := by
        apply Measure.map_congr
        filter_upwards [hρ] with x hx
        change 0 ≤ x at hx
        change -Real.log (Real.exp (-max x 0)) = x
        rw [Real.log_exp, max_eq_left hx, neg_neg]
      _ = ρ := Measure.map_id
  have hPush (ρ : Measure ℝ) (hρ : 0 ≤ᵐ[ρ] id) (n : ℕ) :
      (∫ y : S, y.val ^ n ∂(ρ.map e)) = ∫ x, Real.exp (-(n : ℝ) * x) ∂ρ := by
    rw [integral_map he.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [hρ] with x hx
    change 0 ≤ x at hx
    change Real.exp (-max x 0) ^ n = Real.exp (-(n : ℝ) * x)
    rw [max_eq_left hx, ← Real.exp_nat_mul, mul_neg, neg_mul]
  have hEq : μ.map e = ν.map e := by
    have : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
    apply ext_compact_measure_of_moments
    intro n
    rw [hPush μ hμ n, hPush ν hν n, hLaplace n]
  exact (hInv hμ).symm.trans ((congrArg (Measure.map f) hEq).trans (hInv hν))

end
end ExactSolIPS
