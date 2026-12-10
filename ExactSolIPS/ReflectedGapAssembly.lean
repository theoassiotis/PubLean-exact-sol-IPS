module

public import ExactSolIPS.ReflectedArrayMarginal
public import ExactSolIPS.ReflectedArrayMirrorMarginal

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Changing a finite-rank kernel off the physical carrier does not change
any signed-array cutoff factorial identity, including its absolute integrability. -/
theorem HasReflectedCutoffFactorialIdentities.congr_on_carrier
    {N M : ℕ} {I : Interval} {d : Direction} {n : Fin M ↪o Fin N} {z : Fin M → ℝ}
    {μ : Measure (ReflectedArray N)} {ρ : ReflectedArray N → ℝ}
    {K L : (Fin N × ℝ) → (Fin N × ℝ) → ℝ}
    (h : HasReflectedCutoffFactorialIdentities I d n z μ ρ K)
    (hEq : ∀ u v, u.2 ∈ I.carrier → v.2 ∈ I.carrier → K u v = L u v) :
    HasReflectedCutoffFactorialIdentities I d n z μ ρ L := by
  intro k
  let : SigmaFinite (spaceMeasure I M) := by unfold spaceMeasure; infer_instance
  have hI : ∀ᵐ v : Fin M × ℝ ∂spaceMeasure I M, v.2 ∈ I.carrier := by
    change ∀ᵐ v : Fin M × ℝ ∂Measure.count.prod (volume.restrict I.carrier), v.2 ∈ I.carrier
    exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem I.measurableSet_carrier)
  have hv : ∀ᵐ v : Fin k → Fin M × ℝ ∂Measure.pi (fun _ : Fin k => spaceMeasure I M),
      ∀ i, (v i).2 ∈ I.carrier := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => spaceMeasure I M) i).ae hI
  have hae : fredholmMinor (cutoffKernel d n z K) k =ᵐ[Measure.pi (fun _ : Fin k => spaceMeasure I M)]
      fredholmMinor (cutoffKernel d n z L) k := by
    filter_upwards [hv] with v hV
    simp only [fredholmMinor, cutoffKernel, hEq (n (v _).1, (v _).2) (n (v _).1, (v _).2)
      (hV _) (hV _)]
  exact ⟨(h k).1.congr hae, (integral_congr_ae hae.symm).trans (h k).2⟩

/-- Theorem 1.3 at the actual signed array density. The only inputs beyond
the scalar adjacent identity and local bounds are the actual reflected
transition law and signed-array cutoff correlations in the biorthogonal form. -/
theorem hasFredholmValue_reflectedUp_of_cutoffCorrelations
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C₀ : Coefficients} {N M : ℕ}
    (p : LevelTransitions I C₀ N) (hAdjacent : ReflectedAdjacentKernelIdentity p)
    (hBounds : ReflectedStartDerivativeBounds p) (hLocal : ReflectedLeftIntegralLocalDomination p)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (P : Process Ω N)
    (t : ℝ≥0) (ht : 0 < t) (hLaw : HasReflectedDeterminantLaw .up p x P t)
    (n : Fin M ↪o Fin N) (z : Fin M → ℝ)
    (hFactorial : HasReflectedCutoffFactorialIdentities I .up n z
      (reflectedArrayReference I N) (reflectedArrayDensity p x t) (reflectedBiorthogonalKernel p x t)) :
    HasFredholmValue I (cutoffKernel .up n z (reflectedKernel p x t)) (eventProbability .up P t n z) := by
  apply hasFredholmValue_reflectedEvent_of_array I .up P t n z (reflectedKernel p x t)
    (reflectedArrayReference I N) (reflectedArrayDensity p x t)
    (reflectedArrayDensity_supported p x t)
    (hasReflectedEdgeMarginal_up_of_localDomination p hAdjacent hBounds hLocal x hx P t ht hLaw)
  apply hFactorial.congr_on_carrier
  intro u v hu _
  exact reflectedBiorthogonalKernel_eq_reflectedKernel_of_adjacentIdentity p hAdjacent hBounds
    hLocal x hx t (by exact_mod_cast ht) u v hu

/-- Theorem 1.5 with the same signed triangular array. The additional
polynomial exchange supplies centering for the right primitives. -/
theorem hasFredholmValue_reflectedDown_of_cutoffCorrelations
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C₀ : Coefficients} {N M : ℕ}
    (p : LevelTransitions I C₀ N) (hAdjacent : ReflectedAdjacentKernelIdentity p)
    (hBounds : ReflectedStartDerivativeBounds p) (hLocal : ReflectedLeftIntegralLocalDomination p)
    (hExchange : ∀ i : Fin N, PolynomialDensityDerivativeExchange I (C₀.atLevel N (i.val+1)) (p i))
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (P : Process Ω N)
    (t : ℝ≥0) (ht : 0 < t) (hLaw : HasReflectedDeterminantLaw .down p x P t)
    (n : Fin M ↪o Fin N) (z : Fin M → ℝ)
    (hFactorial : HasReflectedCutoffFactorialIdentities I .down n z
      (reflectedArrayReference I N) (reflectedArrayDensity p x t) (reflectedBiorthogonalKernel p x t)) :
    HasFredholmValue I (cutoffKernel .down n z (reflectedKernel p x t)) (eventProbability .down P t n z) := by
  apply hasFredholmValue_reflectedEvent_of_array I .down P t n z (reflectedKernel p x t)
    (reflectedArrayReference I N) (reflectedArrayDensity p x t)
    (reflectedArrayDensity_supported p x t)
    (hasReflectedEdgeMarginal_down_of_localDomination p hAdjacent hBounds hLocal hExchange x hx P t ht hLaw)
  apply hFactorial.congr_on_carrier
  intro u v hu _
  exact reflectedBiorthogonalKernel_eq_reflectedKernel_of_adjacentIdentity p hAdjacent hBounds
    hLocal x hx t (by exact_mod_cast ht) u v hu

end
end ExactSolIPS
