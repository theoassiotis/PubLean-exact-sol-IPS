import CanonicalNewtonInputsConsumer
import CanonicalCommonEntranceConsumer
import CanonicalScalarDerivativeConsumer
import NewtonGridConsumer
import ExactSolIPS.MixedEntranceEstimates

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal Topology ProbabilityTheory

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace CanonicalMixedEntrance

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {L : ℕ} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}

/-- The actual strict Vandermonde continuation, read on the ambient particle
space, with an exterior Dirac extension. -/
def canonicalStrictAmbientKernel {N : ℕ}
    (h : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) (t : ℝ≥0) :
    Kernel (Fin N → ℝ) (Fin N → ℝ) :=
  ambientContinuationKernel (isOpen_interiorStrictChamber I.isOpen_carrier N).measurableSet
    (actualFellerKMDoobKernel H (scalarRegularOfPositive I (C.atLevel L (i.val + 1)) h.1)
      hNull hc hk t (fellerDoobEigenvalue (vandermondeEigenvalue (C.atLevel L (i.val + 1)) N) t)
      (fun y : interiorStrictChamber I.carrier N => ENNReal.ofReal (ExactSolIPS.vandermonde y.val)))

/-- The actual strict continuation is conservative and composes on the
ambient carrier used by the IPS statements. -/
theorem canonicalStrictAmbientKernel_semigroup {N : ℕ}
    (h : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) :
    let K := canonicalStrictAmbientKernel (N := N) h i H hNull hc hk
    (∀ t, IsMarkovKernel (K t)) ∧ ∀ s t, K (s+t) = K t ∘ₖ K s := by
  intro K
  let D := C.atLevel L (i.val + 1)
  let R := scalarRegularOfPositive I D h.1
  let Q (t : ℝ≥0) := actualFellerKMDoobKernel H R hNull hc hk t
    (fellerDoobEigenvalue (vandermondeEigenvalue D N) t)
    (fun y : interiorStrictChamber I.carrier N => ENNReal.ofReal (ExactSolIPS.vandermonde y.val))
  have hSem := CanonicalCommonEntrance.canonicalVandermondeDoob_semigroup (n := N) h i H hNull hc hk
  have hMark (t : ℝ≥0) : IsMarkovKernel (Q t) := hSem.2.1 t
  let (t : ℝ≥0) : IsMarkovKernel (Q t) := hMark t
  constructor
  · intro t
    change IsMarkovKernel (ambientContinuationKernel _ (Q t))
    infer_instance
  intro s t
  change ambientContinuationKernel _ (Q (s+t)) = _
  rw [show Q (s+t) = Q t ∘ₖ Q s from hSem.2.2 s t,ambientContinuationKernel_comp]
  rfl

/-- The scalar coordinate-measure comparison identifies each
actual strict continuation row with the paper's exact density (24). -/
theorem canonicalStrictAmbientKernel_density {N : ℕ}
    (h : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (p : ScalarTransitions I (C.atLevel L (i.val + 1)))
    (hLaw : ∀ (t : ℝ≥0), 0 < t → ∀ x : I.carrier, p.coordinateKernel t x.val =
      H.kernel (scalarRegularOfPositive I (C.atLevel L (i.val + 1)) h.1) (x,t))
    {t : ℝ≥0} (ht : 0 < t) {x : Fin N → ℝ} (hx : ExactSolIPS.strictChamber I x) :
    canonicalStrictAmbientKernel h i H hNull hc hk t x =
      (chamberLebesgue I N).withDensity
        (fun y => ENNReal.ofReal (doobDensity (C.atLevel L (i.val + 1)) p.density t x y)) := by
  let z : interiorStrictChamber I.carrier N := ⟨x,hx.2,hx.1⟩
  change ambientContinuationKernel _ _ z.val = _
  rw [ambientContinuationKernel_apply,
    CanonicalCommonEntrance.actualVandermondeDoob_map_eq_ips h i H hNull hc hk ht z]
  apply CanonicalCommonEntrance.doobRows_eq_of_scalar_versions
  intro r
  filter_upwards [ae_restrict_mem (μ := volume) I.measurableSet_carrier] with y hy
  simpa only [Real.toNNReal_coe,z] using
    (scalarDensity_eq_canonical_of_coordinateLaw p H _ hNull hc hk hLaw
      t ht (x r) y (hx.1 r) hy).symm

/-- Every weakly ordered interior start has a consistent probability entrance
into the actual strict Vandermonde semigroup, including partial collisions.
The scalar estimates follow from the actual law and the coordinate comparison. -/
theorem canonicalMixedStart_positiveTime_entrance {N : ℕ}
    (h : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (p : ScalarTransitions I (C.atLevel L (i.val + 1)))
    (hLaw : ∀ (t : ℝ≥0), 0 < t → ∀ x : I.carrier, p.coordinateKernel t x.val =
      H.kernel (scalarRegularOfPositive I (C.atLevel L (i.val + 1)) h.1) (x,t))
    (hN : 0 < N)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) :
    let K := canonicalStrictAmbientKernel (N := N) h i H hNull hc hk
    ∃ ν : ℝ≥0 → Measure (Fin N → ℝ), ν 0 = Measure.dirac x ∧
      (∀ t, IsProbabilityMeasure (ν t)) ∧
      (∀ t, 0 < t → ∀ᵐ y ∂ν t, ExactSolIPS.strictChamber I y) ∧
      (∀ s t, 0 < s → 0 < t → ν (s+t) = (ν s).bind (K t)) ∧
      ∀ t, 0 < t → ∀ f : (Fin N → ℝ) → ℝ, Measurable f → (∀ y, ‖f y‖ ≤ 1) →
        Tendsto (fun z => ∫ y, f y ∂K t z) (𝓝[{z | ExactSolIPS.strictChamber I z}] x)
          (𝓝 (∫ y, f y ∂ν t)) := by
  intro K
  have hInput := canonicalScalar_newtonInputs_of_coordinateLaw (N := N) h i p H hNull hc hk hLaw
  have hSem := canonicalStrictAmbientKernel_semigroup (N := N) h i H hNull hc hk
  let (t : ℝ≥0) : IsMarkovKernel (K t) := hSem.1 t
  have hL1 := canonicalScalar_startDerivativeLocalL1_of_coordinateLaw h i p H hNull hc hk hLaw
  exact hL1.exists_positiveTime_entrance hInput.2.1 hN hInput.1 K
    (fun t ht z hz => canonicalStrictAmbientKernel_density h i H hNull hc hk p hLaw ht hz)
    (fun s t _ _ => hSem.2 s t) x hx


/-- The actual strict Vandermonde semigroup has the full weak-start extension
required by the IPS definition, with every collision pattern allowed. -/
theorem canonical_noncollidingSemigroup {N : ℕ}
    (h : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (p : ScalarTransitions I (C.atLevel L (i.val + 1)))
    (hLaw : ∀ (t : ℝ≥0), 0 < t → ∀ x : I.carrier, p.coordinateKernel t x.val =
      H.kernel (scalarRegularOfPositive I (C.atLevel L (i.val + 1)) h.1) (x,t))
    (hN : 0 < N) :
    ∃ Q : NoncollidingSemigroup I (C.atLevel L (i.val + 1)) N p,
      ∀ (t : ℝ≥0), 0 < t → ∀ x, ExactSolIPS.strictChamber I x →
        Q.transition t x = canonicalStrictAmbientKernel h i H hNull hc hk t x := by
  let K := canonicalStrictAmbientKernel (N := N) h i H hNull hc hk
  have hInput := canonicalScalar_newtonInputs_of_coordinateLaw (N := N) h i p H hNull hc hk hLaw
  have hSem := canonicalStrictAmbientKernel_semigroup (N := N) h i H hNull hc hk
  let (t : ℝ≥0) : IsMarkovKernel (K t) := hSem.1 t
  have hL1 := canonicalScalar_startDerivativeLocalL1_of_coordinateLaw h i p H hNull hc hk hLaw
  exact hL1.exists_noncollidingSemigroup hInput.2.1 hN hInput.1 K
    (fun t ht z hz => canonicalStrictAmbientKernel_density h i H hNull hc hk p hLaw ht hz)
    (fun s t _ _ => hSem.2 s t)


/-- The exact real space-time kernel (89) gives the correlation measures of
all finite grids of the constructed semigroup, from every weak interior row. -/
theorem canonical_noncollidingGridCorrelations {N : ℕ}
    (h : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (p : ScalarTransitions I (C.atLevel L (i.val + 1)))
    (hLaw : ∀ (t : ℝ≥0), 0 < t → ∀ x : I.carrier, p.coordinateKernel t x.val =
      H.kernel (scalarRegularOfPositive I (C.atLevel L (i.val + 1)) h.1) (x,t))
    (hN : 0 < N) :
    ∃ Q : NoncollidingSemigroup I (C.atLevel L (i.val + 1)) N p,
      (∀ (t : ℝ≥0), 0 < t → ∀ x, ExactSolIPS.strictChamber I x →
        Q.transition t x = canonicalStrictAmbientKernel h i H hNull hc hk t x) ∧
      ∀ x, Direction.up.chamber I x → ∀ (m : ℕ) (times : Fin (m+1) → ℝ≥0),
        StrictMono times → (∀ a, 0 < times a) →
        ∃ F, HasConfluentNewtonRows p x (fun a => (times a : ℝ)) F ∧
          HasGridCorrelations I (Q.entranceObservationLaw (finiteObservationSchedule times) x (m+1))
            (fun u v => (newtonSpaceTimeKernelWithRows p x (fun a => (times a : ℝ)) F u v : ℂ)) := by
  obtain ⟨Q,hQ⟩ := canonical_noncollidingSemigroup h i H hNull hc hk p hLaw hN
  refine ⟨Q,hQ,fun x hx m times ht hpos => ?_⟩
  have hInput := canonicalScalar_newtonInputs_of_coordinateLaw (N := N) h i p H hNull hc hk hLaw
  obtain ⟨F,hF⟩ := p.exists_confluentNewtonRows x hx.1 (fun a => (times a : ℝ))
    (fun a => by exact_mod_cast hpos a)
  refine ⟨F,hF,?_⟩
  apply Q.hasGridCorrelations_confluentNewton hN (Nat.succ_pos m) x hx times ht hpos F hF
  intro z hz
  exact Q.hasNewtonGridCorrelations z hz times ht hpos hInput.1 hInput.2.1 hInput.2.2

#print axioms canonicalStrictAmbientKernel_semigroup
#print axioms canonicalStrictAmbientKernel_density
#print axioms canonicalMixedStart_positiveTime_entrance
#print axioms canonical_noncollidingSemigroup
#print axioms canonical_noncollidingGridCorrelations

end CanonicalMixedEntrance
