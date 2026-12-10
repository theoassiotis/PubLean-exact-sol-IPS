import ExactSolIPS.DoobTilt
import CanonicalPolynomialDensityConsumer
import ActualLifetimeKMConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularDensity

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal

noncomputable section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {L : ℕ} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}

/-- The actual canonical strict-start Doob row has unit density integral.
This is the continuous Andréief and Vandermonde argument using the exact
polynomial moments at the chosen level of Definition 1.1. -/
theorem actualDoobDensity_normalization {N : ℕ} (h : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t)
    (x : Fin N → ℝ) (hx : ExactSolIPS.strictChamber I x) :
    let D := C.atLevel L (i.val + 1)
    let R := scalarRegularOfPositive I D h.1
    let p : ScalarDensity := fun s => actualLifetimeRegularDensity H R hNull hc hk s.toNNReal
    IntegrableOn (doobDensity D p t x) {y | ExactSolIPS.strictChamber I y}
      (Measure.pi fun _ : Fin N => volume) ∧
    (∫ y in {y | ExactSolIPS.strictChamber I y}, doobDensity D p t x y
      ∂Measure.pi fun _ : Fin N => volume) = 1 := by
  let D := C.atLevel L (i.val + 1)
  let R := scalarRegularOfPositive I D h.1
  let p : ScalarDensity := fun s => actualLifetimeRegularDensity H R hNull hc hk s.toNNReal
  have hm (r j : Fin N) :
      IntegrableOn (fun u => (p t (x r) u : ℂ) * (u : ℂ) ^ j.val) I.carrier volume ∧
      (∫ u in I.carrier, (p t (x r) u : ℂ) * (u : ℂ) ^ j.val) =
        (polynomialFlow D (t : ℂ) (Polynomial.X ^ j.val)).eval (x r : ℂ) := by
    have hj := canonicalPolynomialDensityMoment_of_standing h i H hNull hc hk ht
      ⟨x r, hx.1 r⟩ (Polynomial.X ^ j.val)
    exact ⟨by simpa only [p, D, R, Real.toNNReal_coe, eval_pow, eval_X] using hj.1,
      by simpa only [p, D, R, Real.toNNReal_coe, eval_pow, eval_X] using hj.2.symm⟩
  have hA : HasOrderedAndreiefMonomialIdentity I p t x := by
    apply hasOrderedAndreiefMonomialIdentity_of_integrable
    intro r j
    have hInt := (hm r j).1.re
    simpa only [RCLike.re_eq_complex_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re] using hInt
  exact doobDensity_integral_eq_one_of_monomial_moments I D p t x hx.2 (fun r j => (hm r j).2) hA

/-- For actual independent coordinate sources, the normalized strict-start
Doob density is a probability measure. Karlin–McGregor supplies its sign. -/
theorem actualDoobProbability {n : ℕ} (h : Standing I C L) (j : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (j.val + 1)).a
      (C.atLevel L (j.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    {Ξ : Type} [mΞ : MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {B₁ : Fin n → ℝ≥0 → Ξ → ℝ} {G : Filtration ℝ≥0 mΞ}
    {hB₁ : ∀ i, IsBrownianReal (B₁ i) ν} {hBa₁ : ∀ i, StronglyAdapted G (B₁ i)}
    {hind₁ : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B₁ i t ω - B₁ i s ω) inferInstance) (G s) ν}
    (hNull₁ : ∀ U : Set Ξ, ν U = 0 → MeasurableSet[G 0] U)
    (hPaths : iIndepFun (fun i ω r => B₁ i r ω) ν)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B₁ i t ω - B₁ i s ω) inferInstance) (G s) ν)
    (x : Fin n → I.carrier) (hx : StrictMono (fun i => (x i).val)) {t : ℝ≥0} (ht : 0 < t)
    (A : ∀ i, ScalarInteriorExhaustion I.carrier (x i).val)
    (K : ∀ i, ScalarInteriorFamily ν (B₁ i) (hB₁ i) G (hBa₁ i) (hind₁ i)
      (C.atLevel L (j.val + 1)).a (C.atLevel L (j.val + 1)).b (A i)) :
    let D := C.atLevel L (j.val + 1)
    let R := scalarRegularOfPositive I D h.1
    let p : ScalarDensity := fun s => actualLifetimeRegularDensity H R hNull hc hk s.toNNReal
    let X := fun i => (x i).val
    let kill := lifetimeCollisionKilledLaw ν (fun r ω i => (K i).path r ω)
      (fun i => (K i).lifetime) t
    let row := (chamberLebesgue I n).withDensity (fun y => ENNReal.ofReal (doobDensity D p t X y))
    IsProbabilityMeasure row ∧ row = kill.withDensity
      (fun y => ENNReal.ofReal (vandermondeDoobWeight D t X y)) := by
  let D := C.atLevel L (j.val + 1)
  let R := scalarRegularOfPositive I D h.1
  let p : ScalarDensity := fun s => actualLifetimeRegularDensity H R hNull hc hk s.toNNReal
  let X := fun i => (x i).val
  have hNorm := actualDoobDensity_normalization h j H hNull hc hk ht X ⟨fun i => (x i).property, hx⟩
  have hSource := actualKilledLaw_eq_IPS_chamberDensity H R hNull hc hk hNull₁ hPaths hVector
    x hx.monotone t ht A K
  have hMeasRow (i : Fin n) : Measurable (p t (x i).val) := by
    simpa only [p, Real.toNNReal_coe, Function.comp_def] using
      (actualLifetimeRegularDensity_measurable H R hNull hc hk).comp
        (measurable_const.prodMk measurable_id :
          Measurable (fun y : ℝ => ((x i, (⟨t, ht⟩ : {s : ℝ≥0 // 0 < s})), y)))
  have hMeasMatrix : Measurable (fun y : Fin n → ℝ =>
      Matrix.of (fun i j => p t (x i).val (y j))) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (hMeasRow i).comp (measurable_pi_apply j)
  have hDet : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := continuous_id.matrix_det
  have hMeas : Measurable (scalarTransitionDeterminant p t X) := hDet.measurable.comp hMeasMatrix
  exact ⟨isProbabilityMeasure_doobDensity_of_normalization I D p t X hx hNorm hSource.1,
    withDensity_doobDensity_eq_tilted_killed I D p t X ⟨fun i => (x i).property, hx⟩ _
      hSource.2 hMeas.aemeasurable⟩

#print axioms actualDoobDensity_normalization
#print axioms actualDoobProbability
