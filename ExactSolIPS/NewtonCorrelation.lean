module

public import ExactSolIPS.CorrelationSlices
public import ExactSolIPS.NewtonBiorthogonality
public import ExactSolIPS.DoobSemigroup
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Classical NNReal

namespace ExactSolIPS

noncomputable section

/-- The forward density part of Lemma 5.5 follows by applying pointwise
scalar Chapman--Kolmogorov to each term of the Newton divided difference. -/
theorem newton_density_forward_propagation {I : Interval} {N : ℕ}
    (p : ScalarDensity) (hCK : ScalarDensityChapmanKolmogorov I p)
    (s t : ℝ) (hs : 0 < s) (hst : s < t)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (i : Fin N)
    (v : ℝ) (hv : v ∈ I.carrier) :
    IntegrableOn (fun u => newtonDividedDifferenceDensity p s x i u * p (t - s) u v)
      I.carrier volume ∧
    (∫ u in I.carrier, newtonDividedDifferenceDensity p s x i u * p (t - s) u v) =
      newtonDividedDifferenceDensity p t x i v := by
  classical
  let D (a : Fin N) := ∏ b ∈ Finset.univ.filter (fun b : Fin N => b ≤ i ∧ b ≠ a),
    (x a - x b)
  let A := Finset.univ.filter (fun a : Fin N => a ≤ i)
  let f (a : Fin N) (u : ℝ) := p s (x a) u * p (t - s) u v / D a
  have hck (a : Fin N) := hCK s hs (t-s) (sub_pos.mpr hst) (x a) (hx a) v hv
  have hf (a : Fin N) : IntegrableOn (f a) I.carrier volume ∧
      (∫ u in I.carrier, f a u) = p t (x a) v / D a := by
    refine ⟨(hck a).1.div_const _, ?_⟩
    dsimp only [f]
    rw [integral_div, (hck a).2, show s + (t - s) = t by ring]
  have he : (fun u => newtonDividedDifferenceDensity p s x i u * p (t - s) u v) =
      fun u => ∑ a ∈ A, f a u := by
    funext u
    simp only [newtonDividedDifferenceDensity, newtonPrefixEvaluation, A, f, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [he]
  refine ⟨integrable_finsetSum _ (fun a _ => (hf a).1), ?_⟩
  rw [integral_finsetSum _ (fun a _ => (hf a).1)]
  exact Finset.sum_congr rfl fun a _ => (hf a).2

/-- Equation (89) with the prescribed initial Newton density rows.
The transition term is present exactly for a strictly earlier column time. -/
def newtonSpaceTimeKernelWithRows {I : Interval} {C₀ : Coefficients} {N M : ℕ}
    (p : ScalarTransitions I C₀) (x : Fin N → ℝ) (times : Fin M → ℝ)
    (F : Fin M → Fin N → ℝ → ℝ) (u v : Fin M × ℝ) : ℝ :=
  if u.2 ∈ I.carrier ∧ v.2 ∈ I.carrier then
    (∑ i : Fin N, F u.1 i u.2 *
      realPolynomialFlow C₀ (-times v.1) (realNewtonTerminalPolynomial x i) v.2) -
      (if v.1 < u.1 then p.density (times u.1 - times v.1) v.2 u.2 else 0)
  else 0

/-- The ordinary density rows of Proposition 5.3 at distinct starts. -/
def newtonSpaceTimeKernel {I : Interval} {C₀ : Coefficients} {N M : ℕ}
    (p : ScalarTransitions I C₀) (x : Fin N → ℝ) (times : Fin M → ℝ)
    (u v : Fin M × ℝ) : ℝ :=
  if u.2 ∈ I.carrier ∧ v.2 ∈ I.carrier then
    (∑ i : Fin N, newtonDividedDifferenceDensity p.density (times u.1) x i u.2 *
      realPolynomialFlow C₀ (-times v.1) (realNewtonTerminalPolynomial x i) v.2) -
      (if v.1 < u.1 then p.density (times u.1 - times v.1) v.2 u.2 else 0)
  else 0

theorem measurable_newtonSpaceTimeKernelWithRows {I : Interval} {C₀ : Coefficients} {N M : ℕ}
    (p : ScalarTransitions I C₀) (x : Fin N → ℝ)
    (times : Fin M → ℝ) (ht : StrictMono times) (F : Fin M → Fin N → ℝ → ℝ)
    (hF : ∀ a i, ContinuousOn (F a i) I.carrier) :
    Measurable (Function.uncurry (newtonSpaceTimeKernelWithRows p x times F)) := by
  let S := I.carrier ×ˢ I.carrier
  let G (a b : Fin M) (z : ℝ × ℝ) :=
    (∑ i : Fin N, F a i z.1 *
      realPolynomialFlow C₀ (-times b) (realNewtonTerminalPolynomial x i) z.2) -
      (if b < a then p.density (times a - times b) z.2 z.1 else 0)
  let H (a b : Fin M) (z : ℝ × ℝ) := if z ∈ S then G a b z else 0
  have hH (a b : Fin M) : Measurable (H a b) := by
    have hG : ContinuousOn (G a b) S := by
      unfold G
      apply ContinuousOn.sub
      · apply continuousOn_finsetSum
        intro i _
        apply ContinuousOn.mul
        · exact (hF a i).comp continuous_fst.continuousOn (fun _ hz => hz.1)
        · exact (Complex.continuous_re.comp
            ((polynomialFlow C₀ ((-times b : ℝ) : ℂ)
              ((realNewtonTerminalPolynomial x i).map (algebraMap ℝ ℂ))).continuous.comp
                (Complex.continuous_ofReal.comp continuous_snd))).continuousOn
      · by_cases hb : b < a
        · simp only [ite_eq_left hb]
          exact (p.smooth _ (sub_pos.mpr (ht hb))).continuousOn.comp
            (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hz => ⟨hz.2, hz.1⟩)
        · simp only [ite_eq_right hb]
          exact continuousOn_const
    exact hG.measurable_piecewise continuousOn_const
      (I.measurableSet_carrier.prod I.measurableSet_carrier)
  let J (u : (Fin M × ℝ) × (Fin M × ℝ)) := newtonSpaceTimeKernelWithRows p x times F u.1 u.2
  have hJ (u : (Fin M × ℝ) × (Fin M × ℝ)) :
      J u = ∑ ab : Fin M × Fin M,
        if ab = (u.1.1, u.2.1) then H ab.1 ab.2 (u.1.2, u.2.2) else 0 := by
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    rfl
  change Measurable J
  rw [show J = _ from funext hJ]
  apply Finset.measurable_sum
  intro ab _
  apply Measurable.ite
  · exact measurableSet_eq_fun measurable_const ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))
  · exact (hH ab.1 ab.2).comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))
  · exact measurable_const

/-- The real kernel is jointly Borel. The smooth density version is only
used on the physical interval at strictly positive scalar times. -/
theorem measurable_newtonSpaceTimeKernel {I : Interval} {C₀ : Coefficients} {N M : ℕ}
    (p : ScalarTransitions I C₀) (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier)
    (times : Fin M → ℝ) (ht : StrictMono times) (hpos : ∀ i, 0 < times i) :
    Measurable (Function.uncurry (newtonSpaceTimeKernel p x times)) := by
  apply measurable_newtonSpaceTimeKernelWithRows p x times ht
    (fun a i => newtonDividedDifferenceDensity p.density (times a) x i)
  intro a i
  change ContinuousOn (fun y => newtonDividedDifferenceDensity p.density (times a) x i y) I.carrier
  simp only [newtonDividedDifferenceDensity, newtonPrefixEvaluation]
  apply continuousOn_finsetSum
  intro j _
  apply ContinuousOn.div_const
  exact (p.smooth _ (hpos a)).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx j, hy⟩)

/-- Correlations depend only on the kernel on the physical interval. -/
theorem HasDeterminantalCorrelations.congr_on_carrier
    {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} {I : Interval} {P : Process Ω N}
    {times : Fin M → ℝ≥0}
    {K L : (Fin M × ℝ) → (Fin M × ℝ) → ℂ}
    (h : HasDeterminantalCorrelations I P times K)
    (hKL : ∀ u v : Fin M × ℝ, u.2 ∈ I.carrier → v.2 ∈ I.carrier → K u v = L u v) :
    HasDeterminantalCorrelations I P times L := by
  intro k hk f hf
  let : SigmaFinite (spaceMeasure I M) := by unfold spaceMeasure; infer_instance
  have hν : ∀ᵐ u : Fin M × ℝ ∂spaceMeasure I M, u.2 ∈ I.carrier := by
    change ∀ᵐ u : Fin M × ℝ ∂Measure.count.prod (volume.restrict I.carrier),
      u.2 ∈ I.carrier
    exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem I.measurableSet_carrier)
  have hprod : ∀ᵐ u : Fin k → Fin M × ℝ ∂Measure.pi (fun _ : Fin k => spaceMeasure I M),
      ∀ i, (u i).2 ∈ I.carrier := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => spaceMeasure I M) i).ae hν
  have heq : (fun u : Fin k → Fin M × ℝ =>
      f u * (Matrix.of fun i j => K (u i) (u j)).det) =ᵐ[
        Measure.pi (fun _ : Fin k => spaceMeasure I M)]
      fun u => f u * (Matrix.of fun i j => L (u i) (u j)).det := by
    filter_upwards [hprod] with u hu
    simp only [hKL (u _) (u _) (hu _) (hu _)]
  obtain ⟨hi, hp, he⟩ := h k hk f hf
  exact ⟨hi.congr heq, hp, (integral_congr_ae heq).symm.trans he⟩

end
end ExactSolIPS
