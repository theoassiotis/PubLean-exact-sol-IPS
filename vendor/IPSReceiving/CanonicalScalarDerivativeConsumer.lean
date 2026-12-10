import CanonicalNewtonInputsConsumer
import CanonicalPositiveReferenceConsumer
import ExactSolIPS.ScalarDerivativeDeterminant

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}

/-- The canonical scalar kernel has compact-uniform start derivative moments
at every order. The receiving hypothesis identifies the transition measures. -/
theorem canonicalScalar_startDerivativeLocalL1_of_coordinateLaw {L : ℕ} (h : Standing I C L)
    (i : Fin L) (p : ScalarTransitions I (C.atLevel L (i.val + 1)))
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (hLaw : ∀ (t : ℝ≥0), 0 < t → ∀ x : I.carrier, p.coordinateKernel t x.val =
      H.kernel (scalarRegularOfPositive I (C.atLevel L (i.val + 1)) h.1) (x,t)) :
    ScalarStartDerivativeLocalL1 p := by
  have hInput (N : ℕ) := canonicalScalar_newtonInputs_of_coordinateLaw (N := N) h i p H hNull hc hk hLaw
  apply scalarStartDerivativeLocalL1_of_km_of_reference p (hInput 1).2.1
    (fun t ht n z hz => (hInput n).1 t ht z hz)
  intro t ht x hx n hn
  let R := scalarRegularOfPositive I (C.atLevel L (i.val + 1)) h.1
  let q := actualLifetimeRegularDensity H R hNull hc hk t.toNNReal
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  obtain ⟨w,hw,hPos⟩ := CanonicalCommonEntrance.exists_positive_canonical_normalizedJet_reference
    hn h i H hNull hc hk x hx ht'
  refine ⟨w,hw,?_⟩
  have he (j : Fin n) : (fun u => p.density t u (w j)) =ᶠ[𝓝 x] (fun u => q u (w j)) := by
    filter_upwards [I.isOpen_carrier.mem_nhds hx] with u hu
    simpa only [R, q, Real.coe_toNNReal t ht.le] using
      scalarDensity_eq_canonical_of_coordinateLaw p H R hNull hc hk hLaw t.toNNReal ht' u
        (w j) hu (hw.1 j)
  unfold scalarReferenceJetDeterminant scalarStartJet
  have hMatrix : (Matrix.of (fun i j : Fin n =>
      iteratedDeriv i.val (fun u => p.density t u (w j)) x / (i.val.factorial : ℝ))) =
      (Matrix.of (fun i j : Fin n =>
        iteratedDeriv i.val (fun u => q u (w j)) x / (i.val.factorial : ℝ))) := by
    ext i j
    simp only [Matrix.of_apply, (he j).iteratedDeriv_eq]
  rw [hMatrix]
  exact hPos

#print axioms canonicalScalar_startDerivativeLocalL1_of_coordinateLaw
