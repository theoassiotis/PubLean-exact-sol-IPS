module

public import ExactSolIPS.BackwardMartingale
public import ExactSolIPS.PolynomialFlow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory Polynomial Set
open scoped BigOperators Interval NNReal Topology

namespace ExactSolIPS

noncomputable section

/-- A moment of the actual scalar transition law. The nonnegative time
projection is used when treating the moment as a real-time function. -/
def transitionMoment {I : Interval} {C₀ : Coefficients} (p : ScalarTransitions I C₀)
    (x t : ℝ) (f : Polynomial ℂ) : ℂ :=
  ∫ y : Fin 1 → ℝ, f.eval (y 0 : ℂ) ∂(p.transition t.toNNReal (fun _ => x))

/-- The stochastic input to Lemma 3.3. The forward moment equation comes from
localized Itô with polynomial moment bounds. No backward-flow identity is a premise. -/
def PolynomialDynkinLaw {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) : Prop :=
  ∀ x ∈ I.carrier, ∀ f : Polynomial ℂ,
    (∀ t : ℝ≥0, Integrable (fun y : Fin 1 → ℝ => f.eval (y 0 : ℂ))
      (p.transition t (fun _ => x))) ∧
    Continuous (fun t : ℝ => transitionMoment p x t f) ∧
    ∀ t : ℝ, 0 ≤ t →
      transitionMoment p x t f = f.eval (x : ℂ) +
        ∫ s in (0 : ℝ)..t, transitionMoment p x s (polynomialGenerator C₀ f)

theorem transitionMoment_zero {I : Interval} {C₀ : Coefficients} (p : ScalarTransitions I C₀)
    (x : ℝ) (hx : x ∈ I.carrier) (f : Polynomial ℂ) :
    transitionMoment p x 0 f = f.eval (x : ℂ) := by
  simp [transitionMoment, p.transitionZero x hx]

private def transitionMomentLinear {I : Interval} {C₀ : Coefficients} (p : ScalarTransitions I C₀)
    (hDynkin : PolynomialDynkinLaw p) (x : ℝ) (hx : x ∈ I.carrier) (t : ℝ) :
    Polynomial ℂ →ₗ[ℂ] ℂ where
  toFun := transitionMoment p x t
  map_add' a b := by
    have ha := (hDynkin x hx a).1 t.toNNReal
    have hb := (hDynkin x hx b).1 t.toNNReal
    simp only [transitionMoment, eval_add]
    exact integral_add ha hb
  map_smul' c f := by
    simp only [transitionMoment, eval_smul, RingHom.id_apply]
    exact integral_smul c _

private theorem polynomialReconstruction_eq_sum_smul (n : ℕ) (v : Fin (n + 1) → ℂ) :
    polynomialReconstruction n v = ∑ i : Fin (n + 1), v i • (X : Polynomial ℂ) ^ (i : ℕ) := by
  change (∑ i : Fin (n + 1), monomial (i : ℕ) (v i)) = _
  simp [smul_eq_C_mul, C_mul_X_pow_eq_monomial]

private theorem polynomialMoment_reconstruction_linear (F : Polynomial ℂ →ₗ[ℂ] ℂ)
    (n : ℕ) (v : Fin (n + 1) → ℂ) (L : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ) :
    F (L (polynomialReconstruction n v)) =
      ∑ i : Fin (n + 1), v i * F (L ((X : Polynomial ℂ) ^ (i : ℕ))) := by
  rw [polynomialReconstruction_eq_sum_smul, map_sum, map_sum]
  simp [smul_eq_mul]

private theorem polynomialMoment_hasDerivWithinAt {C₀ : Coefficients} {x : ℝ}
    (m : ℝ → Polynomial ℂ →ₗ[ℂ] ℂ)
    (hCont : ∀ f, Continuous (fun t : ℝ => m t f))
    (hForward : ∀ (f : Polynomial ℂ) (t : ℝ), 0 ≤ t →
      m t f = f.eval (x : ℂ) + ∫ s in (0 : ℝ)..t, m s (polynomialGenerator C₀ f))
    (f : Polynomial ℂ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => m s f) (m t (polynomialGenerator C₀ f)) (Ici t) t := by
  let g : ℝ → ℂ := fun s => m s (polynomialGenerator C₀ f)
  have hg : Continuous g := hCont (polynomialGenerator C₀ f)
  have hderiv := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hD : HasDerivAt (fun u : ℝ => f.eval (x : ℂ) + ∫ s in (0 : ℝ)..u, g s) (g t) t :=
    hderiv.const_add _
  exact hD.hasDerivWithinAt.congr (fun u hu => hForward f u (ht.trans hu)) (hForward f t ht)

theorem PolynomialDynkinLaw.hasDerivWithinAt_moment
    {I : Interval} {C₀ : Coefficients} {p : ScalarTransitions I C₀}
    (hDynkin : PolynomialDynkinLaw p) (x : ℝ) (hx : x ∈ I.carrier)
    (f : Polynomial ℂ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => transitionMoment p x s f)
      (transitionMoment p x t (polynomialGenerator C₀ f)) (Ici t) t :=
  polynomialMoment_hasDerivWithinAt (transitionMomentLinear p hDynkin x hx)
    (fun g => (hDynkin x hx g).2.1) (fun g => (hDynkin x hx g).2.2) f ht

private theorem reconstruction_generator (C₀ : Coefficients) (n : ℕ) (v : Fin (n + 1) → ℂ) :
    polynomialReconstruction n (polynomialGeneratorEndomorphism C₀ n v) =
      polynomialGenerator C₀ (polynomialReconstruction n v) := by
  have h := polynomialGeneratorEndomorphism_coordinates C₀ n (polynomialReconstruction n v)
    (polynomialReconstruction_natDegree_le n v)
  rw [polynomialCoordinates_reconstruction] at h
  rw [h, polynomialReconstruction_coordinates]
  exact (polynomialGenerator_natDegree_le _ _).trans (polynomialReconstruction_natDegree_le n v)

private theorem backward_pairing_constant
    {C₀ : Coefficients} {x : ℝ} (m : ℝ → Polynomial ℂ →ₗ[ℂ] ℂ)
    (hmCont : ∀ f, Continuous (fun t : ℝ => m t f))
    (hForward : ∀ (f : Polynomial ℂ) (t : ℝ), 0 ≤ t →
      m t f = f.eval (x : ℂ) + ∫ s in (0 : ℝ)..t, m s (polynomialGenerator C₀ f))
    {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (v : ℝ → (Fin (n + 1) → ℂ))
    (hv : ∀ (s : ℝ) (i : Fin (n + 1)), HasDerivAt (fun r => v r i)
      (-(polynomialGeneratorEndomorphism C₀ n (v s)) i) s) :
    m T (polynomialReconstruction n (v T)) = m 0 (polynomialReconstruction n (v 0)) := by
  let b : Fin (n + 1) → Polynomial ℂ := fun i => X ^ (i : ℕ)
  let A := polynomialGeneratorEndomorphism C₀ n
  let φ : ℝ → ℂ := fun s => ∑ i : Fin (n + 1), v s i * m s (b i)
  have hPair (s : ℝ) (w : Fin (n + 1) → ℂ) :
      m s (polynomialReconstruction n w) = ∑ i, w i * m s (b i) := by
    simpa only [LinearMap.id_apply] using
      polynomialMoment_reconstruction_linear (m s) n w LinearMap.id
  have hV (i : Fin (n + 1)) : Differentiable ℝ (fun s => v s i) :=
    fun s => (hv s i).differentiableAt
  have hCont : Continuous φ :=
    continuous_finsetSum _ fun i _ => (hV i).continuous.mul (hmCont (b i))
  have hDeriv (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivWithinAt φ 0 (Ici s) s := by
    have h := HasDerivWithinAt.sum (u := Finset.univ) (fun i _ =>
      (hv s i).hasDerivWithinAt.mul (polynomialMoment_hasDerivWithinAt m hmCont hForward (b i) hs.1))
    have hSum : (∑ i : Fin (n + 1), ((-(A (v s)) i) * m s (b i) +
        v s i * m s (polynomialGenerator C₀ (b i)))) = 0 := by
      rw [Finset.sum_add_distrib]
      simp only [neg_mul, Finset.sum_neg_distrib]
      rw [← hPair]
      have hL := polynomialMoment_reconstruction_linear (m s) n (v s)
        (polynomialGeneratorLinear C₀)
      simp only [polynomialGeneratorLinear_apply] at hL
      rw [← hL, reconstruction_generator]
      exact neg_add_cancel _
    rw [← hSum]
    convert h using 1
    funext u
    simp [φ, Finset.sum_apply, Pi.mul_apply]
  have hφ := constant_of_has_deriv_right_zero hCont.continuousOn hDeriv T ⟨hT, le_rfl⟩
  change m T (polynomialReconstruction n (v T)) = m 0 (polynomialReconstruction n (v 0))
  rw [hPair, hPair]
  exact hφ

/-- The backward polynomial transported along the forward moment equation has
constant expectation. This is the cancellation in the proof of Lemma 3.3,
independently of a choice of density version for the transition law. -/
theorem polynomialMoment_eq_polynomialFlow (C₀ : Coefficients) (x : ℝ)
    (m : ℝ → Polynomial ℂ →ₗ[ℂ] ℂ)
    (hCont : ∀ f, Continuous (fun t : ℝ => m t f))
    (hForward : ∀ (f : Polynomial ℂ) (t : ℝ), 0 ≤ t →
      m t f = f.eval (x : ℂ) + ∫ s in (0 : ℝ)..t, m s (polynomialGenerator C₀ f))
    (f : Polynomial ℂ) {T : ℝ} (hT : 0 ≤ T) :
    m T f = (polynomialFlow C₀ (T : ℂ) f).eval (x : ℂ) := by
  let n := f.natDegree
  let A := polynomialGeneratorEndomorphism C₀ n
  let f₀ := polynomialCoordinates n f
  let v : ℝ → Fin (n + 1) → ℂ := fun s => (NormedSpace.exp (((T - s : ℝ) : ℂ) • A)) f₀
  have hv (s : ℝ) : HasDerivAt v (-(A (v s))) s := by
    have hTime : HasDerivAt (fun r : ℝ => T - r) (-1) s :=
      (hasDerivAt_const s T).sub (hasDerivAt_id s) |>.congr_deriv (by simp)
    have h := (polynomialGeneratorEndomorphism_exp_real_hasDerivAt C₀ n f₀ (T - s)).scomp s hTime
    simpa [v, A, Function.comp_def] using h
  have hCoord (s : ℝ) (i : Fin (n + 1)) :
      HasDerivAt (fun r => v r i) (-(A (v s)) i) s := by
    let L : (Fin (n + 1) → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
    have hProj : HasFDerivAt L L (v s) := L.hasFDerivAt
    simpa [L, Function.comp_def] using hProj.comp_hasDerivAt s (hv s)
  have h := backward_pairing_constant m hCont hForward hT n v hCoord
  have hEnd : polynomialReconstruction n (v T) = f := by
    have hvT : v T = f₀ := by
      change (NormedSpace.exp (((T - T : ℝ) : ℂ) • A)) f₀ = f₀
      rw [sub_self, Complex.ofReal_zero, zero_smul ℂ A, NormedSpace.exp_zero]
      rfl
    rw [hvT]
    exact polynomialReconstruction_coordinates n f le_rfl
  have hStart : polynomialReconstruction n (v 0) = polynomialFlow C₀ (T : ℂ) f := by
    simpa [v, A, f₀] using (polynomialFlow_eq_exp C₀ (T : ℂ) n f le_rfl).symm
  have hZero (g : Polynomial ℂ) : m 0 g = g.eval (x : ℂ) := by
    simpa only [intervalIntegral.integral_same, add_zero] using hForward g 0 le_rfl
  rw [hEnd, hStart, hZero] at h
  exact h

/-- The forward equation determines the moments of the scalar transition law. -/
theorem transitionMoment_eq_polynomialFlow
    {I : Interval} {C₀ : Coefficients} (p : ScalarTransitions I C₀)
    (hDynkin : PolynomialDynkinLaw p) (x : ℝ) (hx : x ∈ I.carrier)
    (f : Polynomial ℂ) {T : ℝ} (hT : 0 ≤ T) :
    transitionMoment p x T f = (polynomialFlow C₀ (T : ℂ) f).eval (x : ℂ) :=
  polynomialMoment_eq_polynomialFlow C₀ x (transitionMomentLinear p hDynkin x hx)
    (fun g => (hDynkin x hx g).2.1) (fun g => (hDynkin x hx g).2.2) f hT

/-- Lemma 3.3, conditional on the actual scalar law's forward Dynkin equation
and polynomial moment regularity. -/
theorem polynomialDensityAgreement_of_dynkin
    {I : Interval} {C₀ : Coefficients} (p : ScalarTransitions I C₀)
    (hDynkin : PolynomialDynkinLaw p) : PolynomialDensityAgreement I C₀ p := by
  intro f t ht x hx
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hCoerce : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  have hPair := p.polynomial_integral_eq_density t.toNNReal ht' x hx f
  simp only [hCoerce] at hPair
  refine ⟨hPair.1.mp ((hDynkin x hx f).1 t.toNNReal), ?_⟩
  exact (transitionMoment_eq_polynomialFlow p hDynkin x hx f ht.le).symm.trans hPair.2

/-- Proposition 3.5 for the canonical law, with the stochastic input needed
for Lemma 3.3 stated explicitly. -/
theorem ScalarTransitions.backwardFlow_martingale_of_dynkin
    {I : Interval} {C₀ : Coefficients} (p : ScalarTransitions I C₀)
    (hDynkin : PolynomialDynkinLaw p) (x : ℝ) (hx : x ∈ I.carrier) (f : Polynomial ℂ) :
    Martingale (fun (t : ℝ≥0) ω =>
      (polynomialFlow C₀ (-(t : ℝ) : ℂ) f).eval ((p.law x).path t ω 0 : ℂ))
      (p.law x).naturalFiltration (p.law x).law :=
  p.backwardFlow_martingale (polynomialDensityAgreement_of_dynkin p hDynkin)
    (polynomialFlow_composition C₀) x hx f

universe u

/-- The exact Proposition 3.5 conclusion for arbitrary scalar realizations.
The law-identification obligation supplies the deterministic-time Markov
property on the realization's filtration. -/
theorem backwardFlowMartingale_of_dynkin_and_law
    {I : Interval} {C₀ : Coefficients} (p : ScalarTransitions I C₀)
    (hDynkin : PolynomialDynkinLaw p)
    (hLaw : ∀ {Ω : Type u} [MeasurableSpace Ω] {x : ℝ}, x ∈ I.carrier →
      ∀ (P : Process Ω 1), IsScalarDiffusion I C₀ x P → HasTransitions P p.transition) :
    BackwardFlowMartingale.{u} I C₀ := by
  intro Ω _ f x hx P hP
  exact backwardFlow_martingale_of_transitions p (polynomialDensityAgreement_of_dynkin p hDynkin)
    (polynomialFlow_composition C₀) hx hP.2 (hLaw hx P hP) f

end
end ExactSolIPS
