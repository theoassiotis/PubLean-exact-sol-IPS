import CanonicalCommonEntranceConsumer

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open CanonicalCommonEntrance
open scoped NNReal ENNReal Topology BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CanonicalCommonEntrance

/-- A probability density has at least one strictly positive value.
This only asserts existence, and needs no pointwise strict-positivity theorem. -/
theorem exists_pos_density_of_probability {A : Type*} [MeasurableSpace A]
    (σ : Measure A) (f : A → ℝ≥0∞) (hProb : IsProbabilityMeasure (σ.withDensity f)) :
    ∃ y, 0 < f y := by
  by_contra h
  push Not at h
  have hf : f = fun _ => 0 := by
    funext y
    exact le_antisymm (h y) bot_le
  let := hProb
  have hmass : (σ.withDensity f) univ = 1 := measure_univ
  rw [hf] at hmass
  change (σ.withDensity (0 : A → ℝ≥0∞)) univ = 1 at hmass
  rw [withDensity_zero] at hmass
  simp at hmass

/-- Dividing each starting-derivative row by its factorial gives exactly
the Wronskian divided by the coalescence factorial product. -/
theorem normalizedJet_det_eq {n : ℕ} (f : Fin n → ℝ → ℝ) (x : ℝ) :
    (Matrix.of (fun i j : Fin n => iteratedDeriv i.val (f j) x / (i.val.factorial : ℝ))).det =
      derivativeDeterminant f x / coalescenceFactorials n := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => iteratedDeriv i.val (f j) x)
  have hscale : (Matrix.of (fun i j : Fin n => iteratedDeriv i.val (f j) x / (i.val.factorial : ℝ))) =
      Matrix.of (fun i j => (i.val.factorial : ℝ)⁻¹ * A i j) := by
    funext i j
    simp only [Matrix.of_apply, A, div_eq_mul_inv, mul_comm]
  rw [hscale, Matrix.det_mul_column, Finset.prod_inv_distrib]
  change (coalescenceFactorials n)⁻¹ * derivativeDeterminant f x =
    derivativeDeterminant f x / coalescenceFactorials n
  rw [div_eq_mul_inv, mul_comm]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {L : ℕ} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}

/-- For every fixed interior start and positive time, some strictly ordered
interior terminal reference tuple has a positive normalized starting jet
Wronskian. The tuple may depend on the start and time. -/
theorem exists_positive_canonicalJet_reference {n : ℕ} (hn : 0 < n)
    (hStanding : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (x : ℝ) (hx : x ∈ I.carrier) {t : ℝ≥0} (ht : 0 < t) :
    let D := C.atLevel L (i.val + 1)
    let R := scalarRegularOfPositive I D hStanding.1
    let d := actualLifetimeRegularDensity H R hNull hc hk
    ∃ y : Fin n → ℝ, ExactSolIPS.strictChamber I y ∧
      0 < derivativeDeterminant (fun j r => d t r (y j)) x / coalescenceFactorials n := by
  cases n with
  | zero => omega
  | succ N =>
    intro D R d
    obtain ⟨hν, _, _⟩ := canonicalCommonStart_entranceLaw hStanding i H hNull hc hk (N := N) x hx
    let σ := interiorChamberReferenceMeasure (n := N + 1) volume I.carrier
    let f := confluentDoobDeterminantDensity (I := I.carrier) d (monomials (N + 1))
      (vandermondeEigenvalue D (N + 1)) x t
    have hProb : IsProbabilityMeasure (σ.withDensity f) := hν t ht
    obtain ⟨y, hy⟩ := exists_pos_density_of_probability σ f hProb
    change 0 < confluentDoobDeterminantDensity (I := I.carrier) d (monomials (N + 1))
      (vandermondeEigenvalue D (N + 1)) x t y at hy
    rw [commonDensity_eq_ips d D x ht y] at hy
    have hprod := ENNReal.ofReal_pos.mp hy
    have hfactor : 0 < Real.exp (-(vandermondeEigenvalue D (N + 1)) * (t : ℝ)) *
        ExactSolIPS.vandermonde y.val :=
      mul_pos (Real.exp_pos _) (ExactSolIPS.vandermonde_pos_of_strictMono y.property.1)
    refine ⟨y.val, ⟨y.property.2, y.property.1⟩, ?_⟩
    exact (mul_pos_iff_of_pos_left hfactor).mp hprod

/-- Exact matrix version of the positive reference tuple, with the source
factorial normalization appearing in each derivative row. -/
theorem exists_positive_canonical_normalizedJet_reference {n : ℕ} (hn : 0 < n)
    (hStanding : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (x : ℝ) (hx : x ∈ I.carrier) {t : ℝ≥0} (ht : 0 < t) :
    let D := C.atLevel L (i.val + 1)
    let R := scalarRegularOfPositive I D hStanding.1
    let d := actualLifetimeRegularDensity H R hNull hc hk
    ∃ w : Fin n → ℝ, ExactSolIPS.strictChamber I w ∧
      0 < (Matrix.of (fun i j : Fin n =>
        iteratedDeriv i.val (fun u => d t u (w j)) x / (i.val.factorial : ℝ))).det := by
  intro D R d
  obtain ⟨w, hw, hpos⟩ := exists_positive_canonicalJet_reference hn hStanding i H hNull hc hk x hx ht
  refine ⟨w, hw, ?_⟩
  rw [normalizedJet_det_eq]
  exact hpos

#print axioms normalizedJet_det_eq
#print axioms exists_positive_canonical_normalizedJet_reference

#print axioms exists_positive_canonicalJet_reference

end CanonicalCommonEntrance
