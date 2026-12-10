import IntrinsicReflectedEndpointsConsumer
import CanonicalBesselTheoremConsumer

/-! The universal BESQ endpoint after the two intrinsic law comparisons.
The killed comparison is on the positive restriction of the literal
absorbed process. -/

open MeasureTheory Set
open scoped NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace ExactSolIPS

universe u

/-- The only absorbed dimensions used in Theorem 1.6 are nonpositive. -/
def IntrinsicKilledBesselCoordinateLawGoal : Prop :=
  ∀ {δ : ℝ}, δ ≤ 0 → ∀ q : KilledBesselTransitions δ,
    ∀ (t : ℝ≥0), 0 < t → ∀ x : positiveHalfLine.carrier,
      (Measure.map (fun ω => (q.law x.val).path t ω 0) (q.law x.val).law).restrict (Ioi 0) =
        (canonicalKilledBesselKernel δ t x).restrict (Ioi 0)

/-- The exact universal Theorem 1.6 follows from its reflected and killed
law-comparison obligations. The boundary calculation includes `θ = 2`. -/
theorem theorem1_6_of_intrinsicLawComparisons
    (hReflected : IntrinsicReflectedLampertiDriverGoal.{u})
    (hKilled : IntrinsicKilledBesselCoordinateLawGoal) : Theorem1_6.{u} := by
  intro Ω mΩ N hN θ hθ x hx P hP q t ht
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let h := bessel_standing θ hθ (n+1)
  let p := ipsEdge_constructedLevelTransitions h
  have hp := intrinsicLevelTransitions_coordinateKernel h p
  have hPositive := ipsEdge_constructed_besselDensity_of_coordinateLaw hθ p
    (fun i r _ y => hp i r y) t ht
  have hδ : 4-θ-2*((n+1:ℕ):ℝ) ≤ 0 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hQ (y : ℝ) (hy : y ∈ positiveHalfLine.carrier) :
      EqOn (q.density t y) (fun z => besselDensitySeries (θ/2+((n+1:ℕ):ℝ)-1) t z y)
        positiveHalfLine.carrier := by
    have he : (4-(4-θ-2*((n+1:ℕ):ℝ)))/2-1 = θ/2+((n+1:ℕ):ℝ)-1 := by ring
    simpa only [positiveHalfLine_carrier,he] using
      killedBesselDensity_eq_series_of_canonicalCoordinateLaw (hδ.trans (by norm_num)) q t ht
        ⟨y,hy⟩ (hKilled hδ q t ht ⟨y,hy⟩)
  constructor
  · intro M _ sel z _
    exact besselFredholm_of_reflected_and_densityVersions hθ q p t ht hPositive hQ x hx P sel z
      (reflectedFredholm_of_completedLampertiDriver h p .down x hx P
        (hReflected h .down x hx P hP) t ht sel z)
  · intro u v hu _
    exact besselKernel_eq_viaDiagonal_of_transposedSeries hθ (by exact_mod_cast ht) q x hx.2 u v
      (positiveHalfLine_mem_iff.mp hu) (fun y hy z hz =>
        hQ y (positiveHalfLine_mem_iff.mpr hy) (positiveHalfLine_mem_iff.mpr hz))

#print axioms theorem1_6_of_intrinsicLawComparisons

end ExactSolIPS
