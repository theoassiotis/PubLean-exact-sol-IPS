import ExactSolIPS.DoobSemigroup
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularDensityComposition

open Set MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal

noncomputable section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}
  (H : LifetimeScalarKernelFamily C.a C.b E hB F hBa hind)
  (R : ScalarDiffusionRegularOn C.a C.b I.carrier)
  (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
  (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)

/-- Pointwise scalar convolution for the same canonical density used by
Karlin–McGregor and the polynomial moment check. The support in the second
space variable turns the full-line integral into the paper's interval integral. -/
theorem actualDensity_satisfies_IPS_convolution :
    ScalarDensityChapmanKolmogorov I
      (fun s => actualLifetimeRegularDensity H R hNull hc hk s.toNNReal) := by
  intro s hs t ht x hx y hy
  let p := actualLifetimeRegularDensity H R hNull hc hk
  have h := actualLifetimeRegularDensity_chapman_kolmogorov H R hNull hc hk
    (Real.toNNReal_pos.mpr hs) (Real.toNNReal_pos.mpr ht) ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨h.1.integrableOn, ?_⟩
  change (∫ z in I.carrier, p s.toNNReal x z * p t.toNNReal z y) = p (s + t).toNNReal x y
  have hEq : p (s.toNNReal + t.toNNReal) x y = ∫ z, p s.toNNReal x z * p t.toNNReal z y := h.2
  rw [Real.toNNReal_add hs.le ht.le, hEq]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hz' : p s.toNNReal x z = 0 := by
    simp [p, actualLifetimeRegularDensity, lifetimeHalfTimeLebesgueDensity, scalarSpeedWeight, hz]
  rw [hz', zero_mul]

/-- Genuine strict-start Doob density composition for the selected
canonical scalar density. Intermediate states are restricted to the strict
chamber and no separate convolution regularity is needed here. -/
theorem actualDoobDensity_chapmanKolmogorov {N : ℕ} (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (x z : Fin N → ℝ) (hx : ExactSolIPS.strictChamber I x) (hz : ExactSolIPS.strictChamber I z) :
    let p : ScalarDensity := fun r => actualLifetimeRegularDensity H R hNull hc hk r.toNNReal
    IntegrableOn (fun y => doobDensity C p s x y * doobDensity C p t y z)
      {y | ExactSolIPS.strictChamber I y} (Measure.pi fun _ : Fin N => volume) ∧
    (∫ y in {y | ExactSolIPS.strictChamber I y}, doobDensity C p s x y * doobDensity C p t y z
      ∂Measure.pi fun _ : Fin N => volume) = doobDensity C p (s + t) x z :=
  doobDensity_chapmanKolmogorov_of_density I C _
    (actualDensity_satisfies_IPS_convolution H R hNull hc hk) s t hs ht x z hx hz

#print axioms actualDensity_satisfies_IPS_convolution
#print axioms actualDoobDensity_chapmanKolmogorov
