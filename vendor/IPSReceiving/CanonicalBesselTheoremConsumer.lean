import ActualConstructedReflectedConsumer
import BesselReflectedConsumer
import CanonicalAbsorbedBesselConsumer
import ExactSolIPS.BesselHitJets

open Filter MeasureTheory ProbabilityTheory Set
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] constructedBrownianDriverMeasure_probability

private theorem one_mem_besselCarrier : (1 : ℝ) ∈ positiveHalfLine.carrier :=
  positiveHalfLine_mem_iff.mpr zero_lt_one

private def besselLifetimeExhaustion : ScalarInteriorExhaustion positiveHalfLine.carrier 1 :=
  Classical.choice (exists_scalarInteriorExhaustion positiveHalfLine.isOpen_carrier
    (scalarRegularOfPositive positiveHalfLine (bessel 2) (bessel_standing 2 le_rfl 1).1).ordConnected
    one_mem_besselCarrier)

private theorem besselMiddleRegular (δ : ℝ) :
    ScalarDiffusionRegularOn (bessel (δ-2)).a (bessel (δ-2)).b positiveHalfLine.carrier :=
  scalarRegularOfPositive positiveHalfLine (bessel (δ-2))
    (fun z hz => bessel_diffusion_positive (δ-2) z (positiveHalfLine_mem_iff.mp hz))

local notation "drivers" => constructedBrownianDrivers_contract Unit
local notation "besselFiltration" => constructedBrownianDriverFiltration Unit

private def besselKilledFamily (δ : ℝ) : LifetimeScalarKernelFamily (bessel (δ-2)).a
    (fun z => deriv (bessel (δ-2)).a z + (bessel (δ-2)).b z)
    besselLifetimeExhaustion (drivers.1 ()) besselFiltration (drivers.2.1 ()) (drivers.2.2.1 ()) :=
  Classical.choice (exists_lifetimeScalarKernelFamily_of_regular (drivers.1 ()) besselFiltration
    (drivers.2.1 ()) (drivers.2.2.1 ()) (fun U _ hU => drivers.2.2.2.2.2 U hU)
    (besselMiddleRegular δ).edgeShift one_mem_besselCarrier besselLifetimeExhaustion)

private def besselDualFamily (δ : ℝ) : LifetimeScalarKernelFamily (bessel (δ-2)).a
    (fun z => deriv (bessel (δ-2)).a z - (bessel (δ-2)).b z)
    besselLifetimeExhaustion (drivers.1 ()) besselFiltration (drivers.2.1 ()) (drivers.2.2.1 ()) :=
  Classical.choice (exists_lifetimeScalarKernelFamily_of_regular (drivers.1 ()) besselFiltration
    (drivers.2.1 ()) (drivers.2.2.1 ()) (fun U _ hU => drivers.2.2.2.2.2 U hU)
    (besselMiddleRegular δ).dual one_mem_besselCarrier besselLifetimeExhaustion)

/-- Canonical killed coordinate measure at positive time, prior to any
identification of a receiving absorbed path. -/
def canonicalKilledBesselKernel (δ : ℝ) (t : ℝ≥0) (x : positiveHalfLine.carrier) : Measure ℝ :=
  (besselKilledFamily δ).kernel (besselMiddleRegular δ).edgeShift (x,t)

private theorem besselEdgeShift_eq_original (δ : ℝ) :
    (fun z => deriv (bessel (δ-2)).a z + (bessel (δ-2)).b z) = (bessel δ).b := by
  have ha : (bessel (δ-2)).a = fun z => 2*z := funext (bessel_a _)
  funext z
  rw [ha, deriv_const_mul_id, bessel_b, bessel_b]
  ring

private def killedBesselTransitionsOfShiftedFamily {δ : ℝ} {b : ℝ → ℝ}
    (hb : b = (bessel δ).b)
    (H : LifetimeScalarKernelFamily (bessel δ).a b besselLifetimeExhaustion
      (drivers.1 ()) besselFiltration (drivers.2.1 ()) (drivers.2.2.1 ()))
    (R : ScalarDiffusionRegularOn (bessel δ).a b positiveHalfLine.carrier) :
    KilledBesselTransitions δ := by
  subst b
  exact killedBesselTransitionsOfFamily H R drivers.2.2.2.2.2 one_mem_besselCarrier one_pos

private theorem killedBesselTransitionsOfShiftedFamily_coordinateLaw {δ : ℝ} {b : ℝ → ℝ}
    (hb : b = (bessel δ).b)
    (H : LifetimeScalarKernelFamily (bessel δ).a b besselLifetimeExhaustion
      (drivers.1 ()) besselFiltration (drivers.2.1 ()) (drivers.2.2.1 ()))
    (R : ScalarDiffusionRegularOn (bessel δ).a b positiveHalfLine.carrier)
    (t : ℝ≥0) (x : positiveHalfLine.carrier) :
    let q := killedBesselTransitionsOfShiftedFamily hb H R
    (Measure.map (fun z => (q.law x.val).path t z 0) (q.law x.val).law).restrict (Ioi 0) =
      (H.kernel R (x,t)).restrict (Ioi 0) := by
  subst b
  exact killedBesselTransitionsOfFamily_coordinateLaw H R drivers.2.2.2.2.2
    one_mem_besselCarrier one_pos t x

/-- The full killed transition contract, on the same interior
family used for the transposed BESQ identity. -/
def canonicalKilledBesselTransitions (δ : ℝ) : KilledBesselTransitions δ :=
  killedBesselTransitionsOfShiftedFamily (besselEdgeShift_eq_original δ)
    (besselKilledFamily δ) (besselMiddleRegular δ).edgeShift

theorem canonicalKilledBesselTransitions_coordinateLaw (δ : ℝ) (t : ℝ≥0)
    (x : positiveHalfLine.carrier) :
    let q := canonicalKilledBesselTransitions δ
    (Measure.map (fun z => (q.law x.val).path t z 0) (q.law x.val).law).restrict (Ioi 0) =
      (canonicalKilledBesselKernel δ t x).restrict (Ioi 0) :=
  killedBesselTransitionsOfShiftedFamily_coordinateLaw (besselEdgeShift_eq_original δ)
    (besselKilledFamily δ) (besselMiddleRegular δ).edgeShift t x

/-- On the BESQ carrier the canonical kernel is the killed law of a reference
family with the original coefficients and exact original start. -/
theorem exists_canonicalKilledBesselInteriorFamily (δ : ℝ) (x : positiveHalfLine.carrier) :
    ∃ E : ScalarInteriorExhaustion positiveHalfLine.carrier x.val,
      ∃ S : ScalarInteriorFamily (constructedBrownianDriverMeasure Unit) (constructedBrownianDriver Unit ())
        (drivers.1 ()) besselFiltration (drivers.2.1 ()) (drivers.2.2.1 ()) (bessel δ).a (bessel δ).b E,
        ∀ t, S.killedLaw t = canonicalKilledBesselKernel δ t x := by
  have lift (b : ℝ → ℝ) (hb : b = (bessel δ).b)
      (H : LifetimeScalarKernelFamily (bessel δ).a b besselLifetimeExhaustion
        (drivers.1 ()) besselFiltration (drivers.2.1 ()) (drivers.2.2.1 ()))
      (R : ScalarDiffusionRegularOn (bessel δ).a b positiveHalfLine.carrier) :
      ∃ E : ScalarInteriorExhaustion positiveHalfLine.carrier x.val,
        ∃ S : ScalarInteriorFamily _ _ (drivers.1 ()) besselFiltration (drivers.2.1 ())
          (drivers.2.2.1 ()) (bessel δ).a (bessel δ).b E,
          ∀ t, S.killedLaw t = H.kernel R (x,t) := by
    subst b
    exact ⟨_, H.interior x, fun t => (H.kernel_apply R x t).symm⟩
  exact lift _ (besselEdgeShift_eq_original δ) (besselKilledFamily δ) (besselMiddleRegular δ).edgeShift

theorem killedBesselDensity_eq_series_of_canonicalCoordinateLaw {δ : ℝ} (hδ : δ ≤ 2)
    (q : KilledBesselTransitions δ) (t : ℝ≥0) (ht : 0 < t) (x : positiveHalfLine.carrier)
    (hLaw : (Measure.map (fun ω => (q.law x.val).path t ω 0) (q.law x.val).law).restrict (Ioi 0) =
      (canonicalKilledBesselKernel δ t x).restrict (Ioi 0)) :
    EqOn (q.density t x.val) (fun y => besselDensitySeries ((4-δ)/2-1) t y x.val) (Ioi 0) :=
  killedBesselDensity_eq_transposedSeries_of_coordinateLaw hδ q (besselMiddleRegular δ)
    (besselKilledFamily δ) (besselDualFamily δ) drivers.2.2.2.2.2 one_mem_besselCarrier
    one_pos t ht x hLaw

private theorem canonicalBesselDensity_eq_series_of_coefficients {Ω : Type}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted F B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
    {θ c : ℝ} (hθ : 2 ≤ θ) {C : Coefficients} (he : C = bessel θ)
    {E : ScalarInteriorExhaustion positiveHalfLine.carrier c}
    (H : LifetimeScalarKernelFamily C.a C.b E hB F hBa hind)
    (R : ScalarDiffusionRegularOn C.a C.b positiveHalfLine.carrier)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ positiveHalfLine.carrier) (x : positiveHalfLine.carrier) (t : ℝ≥0) (ht : 0 < t) :
    EqOn (actualLifetimeRegularDensity H R hNull hc one_pos t x.val)
      (besselDensitySeries (θ/2-1) t x.val) positiveHalfLine.carrier := by
  subst C
  intro y hy
  exact canonicalBessel_density_eq_series hθ H hNull hc one_pos x t ht
    (positiveHalfLine_mem_iff.mp hy)

set_option maxHeartbeats 1000000 in
/-- Positive BESQ density version of the same scalar transitions used by
the actual reflected determinants, at all paper levels. -/
theorem ipsEdge_constructed_besselDensity_of_coordinateLaw {n : ℕ} {θ : ℝ} (hθ : 2 ≤ θ)
    (p : LevelTransitions positiveHalfLine (bessel θ) (n+1))
    (hLaw : let D := ipsEdgeSourceData_of_standing (bessel_standing θ hθ (n+1))
      ∀ i (t : ℝ≥0), 0 < t → ∀ x : positiveHalfLine.carrier,
        (p i).coordinateKernel t x.val = (D.families i).kernel (D.regular i) (x,t))
    (t : ℝ≥0) (ht : 0 < t) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n+1 → ∀ x ∈ positiveHalfLine.carrier,
      EqOn (levelDensity p k t x) (besselDensitySeries ((θ+2*(((n+1:ℕ):ℝ)-k))/2-1) t x)
        positiveHalfLine.carrier := by
  let h := bessel_standing θ hθ (n+1)
  let D := ipsEdgeSourceData_of_standing h
  intro k hk hkn x hx y hy
  let i : Fin (n+1) := ⟨k-1,by omega⟩
  let H := constructedRankFamily D i
  let C := (bessel θ).atLevel (n+1) (i.val+1)
  let R := scalarRegularOfPositive positiveHalfLine C h.1
  have hIndex : i.val+1 = k := by dsimp [i]; omega
  have hK (s : ℝ≥0) (hs : 0 < s) (z : positiveHalfLine.carrier) :
      (p i).coordinateKernel s z.val = H.kernel R (z,s) :=
    (hLaw i s hs z).trans (constructedRankFamily_kernel D h i (z,s)).symm
  have hC : C = bessel (θ+2*(((n+1:ℕ):ℝ)-k)) := by
    change (bessel θ).atLevel (n+1) (i.val+1) = _
    rw [hIndex, bessel_atLevel]
  have hD := canonicalBesselDensity_eq_series_of_coefficients
    (bessel_level_dimension_ge_two θ hθ hkn) hC H R (constructedBrownianDrivers_contract (Fin (n+1))).2.2.2.2.2
    D.anchor_mem ⟨x,hx⟩ t ht hy
  have hp := scalarDensity_eq_canonical_of_coordinateLaw (p i) H R
    (constructedBrownianDrivers_contract (Fin (n+1))).2.2.2.2.2 D.anchor_mem one_pos hK t ht x y hx hy
  simpa only [levelDensity, dite_eq_left (show 0 < k ∧ k ≤ n+1 from ⟨by omega,hkn⟩)] using hp.trans hD

set_option maxHeartbeats 1050000 in
/-- Both parts of Theorem 1.6 for the actual descending reflected solution.
The two named coordinate comparisons concern the prescribed receiving
positive rows and the prescribed absorbed BESQ path. -/
theorem theorem1_6_constructed_of_coordinateLaws {n : ℕ} {θ : ℝ} (hθ : 2 ≤ θ)
    (p : LevelTransitions positiveHalfLine (bessel θ) (n+1))
    (hLaw : let D := ipsEdgeSourceData_of_standing (bessel_standing θ hθ (n+1))
      ∀ i (t : ℝ≥0), 0 < t → ∀ x : positiveHalfLine.carrier,
        (p i).coordinateKernel t x.val = (D.families i).kernel (D.regular i) (x,t))
    (q : KilledBesselTransitions (4-θ-2*((n+1:ℕ):ℝ)))
    (hKilled : ∀ (t : ℝ≥0), 0 < t → ∀ x : positiveHalfLine.carrier,
      (Measure.map (fun ω => (q.law x.val).path t ω 0) (q.law x.val).law).restrict (Ioi 0) =
        (canonicalKilledBesselKernel (4-θ-2*((n+1:ℕ):ℝ)) t x).restrict (Ioi 0))
    (x : Fin (n+1) → ℝ) (hx : Direction.down.chamber positiveHalfLine x) :
    ∃ P : Process (ConstructedBrownianDriverSpace (Fin (n+1))) (n+1),
      IsReflected .down positiveHalfLine (bessel θ) x P ∧
      ∀ (t : ℝ≥0), 0 < t →
      (∀ {M : ℕ}, 0 < M → ∀ (sel : Fin M ↪o Fin (n+1)) (z : Fin M → ℝ),
        (∀ j, z j ∈ positiveHalfLine.carrier) →
        HasFredholmValue positiveHalfLine (cutoffKernel .down sel z (besselKernel θ q x t))
          (eventProbability .down P t sel z)) ∧
      ∀ (u v : Fin (n+1) × ℝ), u.2 ∈ positiveHalfLine.carrier → v.2 ∈ positiveHalfLine.carrier →
        besselKernel θ q x t u v = besselKernelViaDiagonal θ q x t u v := by
  obtain ⟨P,hP,_,_,hFredholm⟩ := ipsEdge_constructed_isReflected_determinantLaw_fredholm
    (bessel_standing θ hθ (n+1)) p hLaw .down x hx
  refine ⟨P,hP,fun t ht => ?_⟩
  have hPositive := ipsEdge_constructed_besselDensity_of_coordinateLaw hθ p hLaw t ht
  have hδ : 4-θ-2*((n+1:ℕ):ℝ) ≤ 2 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hQ (y : ℝ) (hy : y ∈ positiveHalfLine.carrier) :
      EqOn (q.density t y) (fun z => besselDensitySeries (θ/2+((n+1:ℕ):ℝ)-1) t z y)
        positiveHalfLine.carrier := by
    have he : (4-(4-θ-2*((n+1:ℕ):ℝ)))/2-1 = θ/2+((n+1:ℕ):ℝ)-1 := by ring
    simpa only [positiveHalfLine_carrier, he] using
      killedBesselDensity_eq_series_of_canonicalCoordinateLaw hδ q t ht ⟨y,hy⟩ (hKilled t ht ⟨y,hy⟩)
  constructor
  · intro M _ sel z _
    exact besselFredholm_of_reflected_and_densityVersions hθ q p t ht hPositive hQ x hx P sel z
      (hFredholm t ht sel z)
  · intro u v hu _
    exact besselKernel_eq_viaDiagonal_of_transposedSeries hθ (by exact_mod_cast ht) q x hx.2 u v
      (positiveHalfLine_mem_iff.mp hu) (fun y hy z hz =>
        hQ y (positiveHalfLine_mem_iff.mpr hy) (positiveHalfLine_mem_iff.mpr hz))

#print axioms canonicalKilledBesselTransitions
#print axioms canonicalKilledBesselTransitions_coordinateLaw
#print axioms exists_canonicalKilledBesselInteriorFamily
#print axioms killedBesselDensity_eq_series_of_canonicalCoordinateLaw
#print axioms ipsEdge_constructed_besselDensity_of_coordinateLaw
#print axioms theorem1_6_constructed_of_coordinateLaws
