module

public import ExactSolIPS.MixedEntranceMoments
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace ExactSolIPS

noncomputable section

/-- An invertible limiting family of linear polynomial readouts determines
the limit of the ordered row, also when some limiting roots coincide. -/
theorem tendsto_ordered_row_of_rootReadout {N : ℕ} {A : Type*} {l : Filter A}
    (x : Fin N → ℝ) (hx : Monotone x) (Y : A → Fin N → ℝ)
    (hOrder : ∀ᶠ s in l, Monotone (Y s))
    (B : A → Matrix (Fin (N+1)) (Fin (N+1)) ℝ)
    (B₀ : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hB₀ : B₀.det ≠ 0)
    (hB : Tendsto B l (𝓝 B₀))
    (hY : Tendsto (fun s => B s *ᵥ particleRootCoordinates (Y s)) l
      (𝓝 (B₀ *ᵥ particleRootCoordinates x))) :
    Tendsto Y l (𝓝 x) := by
  have hAdj := (continuous_id.matrix_adjugate.continuousAt (x := B₀)).tendsto.comp hB
  have hDet := (continuous_id.matrix_det.continuousAt (x := B₀)).tendsto.comp hB
  have hInvD := (continuousAt_inv₀ hB₀).tendsto.comp hDet
  have hMul : Continuous (fun z : Matrix (Fin (N+1)) (Fin (N+1)) ℝ × (Fin (N+1) → ℝ) =>
      z.1 *ᵥ z.2) := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hScale : Continuous (fun z : ℝ × (Fin (N+1) → ℝ) => z.1 • z.2) := by fun_prop
  have hCombined := hScale.continuousAt.tendsto.comp
    (hInvD.prodMk_nhds (hMul.continuousAt.tendsto.comp (hAdj.prodMk_nhds hY)))
  have hEq (D : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hD : D.det ≠ 0)
      (c : Fin (N+1) → ℝ) :
      D.det⁻¹ • (D.adjugate *ᵥ (D *ᵥ c)) = c := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul, inv_mul_cancel₀ hD, one_smul]
  have hCoord : Tendsto (fun s => particleRootCoordinates (Y s)) l
      (𝓝 (particleRootCoordinates x)) := by
    change Tendsto (fun s => (B s).det⁻¹ • ((B s).adjugate *ᵥ
      ((B s) *ᵥ particleRootCoordinates (Y s)))) l
      (𝓝 (B₀.det⁻¹ • (B₀.adjugate *ᵥ (B₀ *ᵥ particleRootCoordinates x)))) at hCombined
    rw [hEq B₀ hB₀] at hCombined
    apply hCombined.congr'
    filter_upwards [hDet.eventually_ne hB₀] with s hs
    exact hEq (B s) hs _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hLoc⟩ := ordered_rootCoordinates_local_inverse x hx hε
  filter_upwards [hOrder, Metric.tendsto_nhds.mp hCoord δ hδ] with s hs hNear
  exact hLoc (Y s) hs hNear

private theorem integrable_abs_of_integrable_square {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f ν) (h₂ : Integrable (fun ω => (f ω)^2) ν) :
    Integrable (fun ω => |f ω|) ν := by
  apply ((integrable_const (1 : ℝ)).add h₂).mono'
    (by simpa only [Real.norm_eq_abs] using hf.norm)
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    change |f ω| ≤ 1 + (f ω)^2
    nlinarith [sq_abs (f ω), sq_nonneg (|f ω|-1)]

private theorem integral_abs_le_const_add_square {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f ν) (h₂ : Integrable (fun ω => (f ω)^2) ν) {r : ℝ} (hr : 0 < r) :
    (∫ ω, |f ω| ∂ν) ≤ r + (∫ ω, (f ω)^2 ∂ν) / r := by
  have h := integral_mono (integrable_abs_of_integrable_square hf h₂)
    ((integrable_const r).add (h₂.div_const r)) (show ∀ ω, |f ω| ≤ r + (f ω)^2/r from by
      intro ω
      have he : r^2/r = r := by field_simp
      calc
        |f ω| ≤ (r^2+(f ω)^2)/r := (le_div_iff₀ hr).mpr (by
          nlinarith [sq_nonneg (|f ω|-r),sq_abs (f ω)])
        _ = _ := by rw [add_div,he])
  simpa [integral_add (integrable_const r) (h₂.div_const r), integral_div] using h

private theorem tendsto_integral_abs_of_integral_square {A Ω : Type*} [MeasurableSpace Ω]
    {l : Filter A} (ν : A → Measure Ω) (hν : ∀ a, IsProbabilityMeasure (ν a)) (f : Ω → ℝ)
    (hf : StronglyMeasurable f) (h₂ : ∀ a, Integrable (fun ω => (f ω)^2) (ν a))
    (hSq : Tendsto (fun a => ∫ ω, (f ω)^2 ∂ν a) l (𝓝 0)) :
    Tendsto (fun a => ∫ ω, |f ω| ∂ν a) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := ε/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hNear : ∀ᶠ a in l, (∫ ω, (f ω)^2 ∂ν a) < r*r :=
    hSq.eventually (Iio_mem_nhds (mul_pos hr hr))
  filter_upwards [hNear] with a ha
  let : IsProbabilityMeasure (ν a) := hν a
  have hI := integral_abs_le_const_add_square hf.aestronglyMeasurable (h₂ a) hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hd : (∫ ω, (f ω)^2 ∂ν a) / r < r := (div_lt_iff₀ hr).mpr ha
  dsimp [r] at hI hd
  linarith

/-- Each root coefficient has first-moment concentration in the actual
weak-start entrance. This supplies the small-time expectation bound for
backward characteristic-polynomial martingales. -/
theorem NoncollidingSemigroup.rootCoefficient_absMoment_zero
    {I : Interval} {C₀ : Coefficients} {N : ℕ} {p : ScalarTransitions I C₀}
    (Q : NoncollidingSemigroup I C₀ N p) (h : ScalarStartDerivativeLocalL1 p)
    (hMoment : PolynomialDensityAgreement I C₀ p) (hN : 0 < N)
    (hKM : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) (i : Fin (N+1)) :
    (∀ t : ℝ≥0, Integrable (fun y => |particleRootCoordinates y i - particleRootCoordinates x i|)
      (Q.transition t x)) ∧
    Tendsto (fun t : ℝ≥0 => ∫ y, |particleRootCoordinates y i-particleRootCoordinates x i|
      ∂Q.transition t x) (𝓝 0) (𝓝 0) := by
  let nodes (k : Fin (N+1)) := (k.val : ℝ)
  have hInj : Function.Injective nodes := fun _ _ he => Fin.ext (Nat.cast_injective he)
  let g (y : Fin N → ℝ) := particleRootCoordinates y i - particleRootCoordinates x i
  have hgm : StronglyMeasurable g :=
    (((continuous_apply i).comp (continuous_particleRootCoordinates N)).sub continuous_const).stronglyMeasurable
  let ν (t : ℝ≥0) := Q.transition t x
  obtain ⟨K,hK,hBound⟩ := rootCoefficientSquareDistance_le_evaluations nodes hInj
  let e (k : Fin (N+1)) (y : Fin N → ℝ) :=
    ((particleRootPolynomial y).eval (nodes k) - (particleRootPolynomial x).eval (nodes k))^2
  have hE (k : Fin (N+1)) := Q.rootEvaluation_secondMoment_zero h hMoment hN hKM x hx (nodes k)
  have hSum (t : ℝ≥0) : Integrable (rootEvaluationSquareDistance nodes x) (ν t) :=
    integrable_finsetSum _ fun k _ => (hE k).1 t
  have hL : Tendsto (fun t : ℝ≥0 => ∫ y, rootEvaluationSquareDistance nodes x y ∂ν t)
      (𝓝 0) (𝓝 0) := by
    have heq (t : ℝ≥0) : (∫ y, rootEvaluationSquareDistance nodes x y ∂ν t) =
        ∑ k : Fin (N+1), ∫ y, e k y ∂ν t := by
      unfold rootEvaluationSquareDistance
      rw [integral_finsetSum _ (fun k _ => (hE k).1 t)]
    simp_rw [heq]
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (f := fun k t => ∫ y, e k y ∂ν t) (fun k _ => (hE k).2)
  have hPointwise (y : Fin N → ℝ) : (g y)^2 ≤ K * rootEvaluationSquareDistance nodes x y := by
    refine (Finset.single_le_sum (f := fun k =>
      (particleRootCoordinates y k - particleRootCoordinates x k)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (hBound x y)
  have hInt (t : ℝ≥0) : Integrable (fun y => (g y)^2) (ν t) := by
    apply ((hSum t).const_mul K).mono' (hgm.measurable.pow_const 2).aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hPointwise y
  have hLe (t : ℝ≥0) : (∫ y, (g y)^2 ∂ν t) ≤
      K * (∫ y, rootEvaluationSquareDistance nodes x y ∂ν t) := by
    rw [← integral_const_mul]
    exact integral_mono (hInt t) ((hSum t).const_mul K) hPointwise
  have hLimit : Tendsto (fun t : ℝ≥0 => ∫ y, (g y)^2 ∂ν t) (𝓝 0) (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hLe
      (by simpa only [mul_zero] using hL.const_mul K)
  exact ⟨fun t => by
    let : IsProbabilityMeasure (ν t) := Q.probability t x hx
    exact integrable_abs_of_integrable_square hgm.aestronglyMeasurable (hInt t),
    tendsto_integral_abs_of_integral_square ν (fun t => Q.probability t x hx) g hgm hInt hLimit⟩

/-- Continuous, time-dependent linear combinations of the characteristic
coefficients concentrate in first absolute moment at the same initial row. -/
theorem NoncollidingSemigroup.linearRootReadout_absMoment_zero
    {I : Interval} {C₀ : Coefficients} {N : ℕ} {p : ScalarTransitions I C₀}
    (Q : NoncollidingSemigroup I C₀ N p) (h : ScalarStartDerivativeLocalL1 p)
    (hMoment : PolynomialDensityAgreement I C₀ p) (hN : 0 < N)
    (hKM : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x)
    (a : ℝ≥0 → Fin (N+1) → ℝ) (ha : ContinuousAt a 0) :
    Tendsto (fun t : ℝ≥0 => ∫ y, |dotProduct (a t) (particleRootCoordinates y) -
      dotProduct (a 0) (particleRootCoordinates x)| ∂Q.transition t x) (𝓝 0) (𝓝 0) := by
  let c := particleRootCoordinates x
  let ν (t : ℝ≥0) := Q.transition t x
  let w (t : ℝ≥0) (y : Fin N → ℝ) :=
    dotProduct (a t) (particleRootCoordinates y) - dotProduct (a 0) c
  let d (k : Fin (N+1)) (y : Fin N → ℝ) := particleRootCoordinates y k - c k
  let b (t : ℝ≥0) (k : Fin (N+1)) (y : Fin N → ℝ) :=
    |a t k| * |d k y| + |a t k - a 0 k| * |c k|
  have hC (k : Fin (N+1)) := Q.rootCoefficient_absMoment_zero h hMoment hN hKM x hx k
  have hI (t : ℝ≥0) (k : Fin (N+1)) : Integrable (b t k) (ν t) := by
    let : IsProbabilityMeasure (ν t) := Q.probability t x hx
    exact (((hC k).1 t).const_mul _).add (integrable_const _)
  have hIntSum (t : ℝ≥0) : Integrable (fun y => ∑ k : Fin (N+1), b t k y) (ν t) :=
    integrable_finsetSum _ fun k _ => hI t k
  have hBound (t : ℝ≥0) (y : Fin N → ℝ) : |w t y| ≤ ∑ k : Fin (N+1), b t k y := by
    have he (k : Fin (N+1)) : a t k * particleRootCoordinates y k - a 0 k * c k =
        a t k * d k y + (a t k - a 0 k) * c k := by dsimp [d]; ring
    simp only [w,dotProduct,← Finset.sum_sub_distrib,he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro k _
    simpa only [b,abs_mul] using (abs_add_le (a t k * d k y) ((a t k - a 0 k) * c k))
  have hAbs (t : ℝ≥0) : Integrable (fun y => |w t y|) (ν t) := by
    have hom : Continuous (fun y => |w t y|) := by
      have hD := continuous_particleRootCoordinates N
      unfold w dotProduct
      fun_prop
    apply (hIntSum t).mono' hom.aestronglyMeasurable
    exact Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs, abs_abs] using hBound t y
  have hMean (t : ℝ≥0) (k : Fin (N+1)) : (∫ y, b t k y ∂ν t) =
      |a t k| * (∫ y, |d k y| ∂ν t) + |a t k - a 0 k| * |c k| := by
    let : IsProbabilityMeasure (ν t) := Q.probability t x hx
    have hI₁ : Integrable (fun y => |a t k| * |d k y|) (ν t) := ((hC k).1 t).const_mul _
    have hI₂ : Integrable (fun _ : Fin N → ℝ => |a t k - a 0 k| * |c k|) (ν t) := integrable_const _
    unfold b
    rw [integral_add hI₁ hI₂, integral_const_mul, integral_const, Measure.real,
      measure_univ,ENNReal.toReal_one,one_smul]
  have hTerm (k : Fin (N+1)) : Tendsto (fun t : ℝ≥0 => ∫ y, b t k y ∂ν t) (𝓝 0) (𝓝 0) := by
    have hA : Tendsto (fun t : ℝ≥0 => a t k) (𝓝 0) (𝓝 (a 0 k)) :=
      ((continuous_apply k).continuousAt.comp ha).tendsto
    have ht := (hA.abs.mul (hC k).2).add ((hA.sub_const (a 0 k)).abs.mul_const |c k|)
    simpa only [hMean,mul_zero,sub_self,abs_zero,zero_mul,add_zero] using ht
  have hSumLimit : Tendsto (fun t : ℝ≥0 => ∫ y, ∑ k : Fin (N+1), b t k y ∂ν t)
      (𝓝 0) (𝓝 0) := by
    have he (t : ℝ≥0) : (∫ y, ∑ k : Fin (N+1), b t k y ∂ν t) =
        ∑ k : Fin (N+1), ∫ y, b t k y ∂ν t :=
      integral_finsetSum _ (fun k _ => hI t k)
    simp_rw [he]
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => hTerm k)
  exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun t => integral_mono (hAbs t) (hIntSum t) (hBound t)) hSumLimit

end
end ExactSolIPS
