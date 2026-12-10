import IntrinsicAbsorbedBesselCompactDriverConsumer
import IntrinsicAbsorbedBesselExhaustionConsumer
import IntrinsicReflectedLawClosureConsumer
import InterlacingDiffusions.Stochastic.ScalarWeakLaw.RegularStoppedWeakLaw

/-! Identify the literal killed coordinate law used at (68) for any supplied
intrinsic absorbed BESQ process, then discharge the exact Theorem 1.6. -/

open Set Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarWeakLaw
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] constructedBrownianDriverMeasure_probability

namespace ExactSolIPS

universe u

/-- The positive marginal of any supplied intrinsic absorbed BESQ process
is the original canonical killed law. Every compact comparison uses only
the stopped Lamperti equation and the exact physical exit. -/
theorem intrinsicKilledBessel_coordinateLaw : IntrinsicKilledBesselCoordinateLawGoal := by
  intro δ _ q t _ x
  let P := q.law x.val
  let Q := P.onCompletedNullAugmentation
  let : IsProbabilityMeasure Q.law := Q.probabilityLaw
  let a := (bessel δ).a
  let b := (bessel δ).b
  have hx : 0 < x.val := positiveHalfLine_mem_iff.mp x.property
  let R := scalarRegularOfPositive positiveHalfLine (bessel δ)
    (fun z hz => bessel_diffusion_positive δ z (positiveHalfLine_mem_iff.mp hz))
  have hb : LipschitzOnWith 0 b positiveHalfLine.carrier := by
    have he : b = fun _ => δ := funext (bessel_b δ)
    rw [he]
    exact (LipschitzWith.const _).lipschitzOnWith
  have hd : LipschitzOnWith 0 (fun z => deriv a z - b z) positiveHalfLine.carrier := by
    have ha : a = fun z => 2*z := funext (bessel_a δ)
    have he : (fun z => deriv a z - b z) = fun _ => 2-δ := by
      funext z
      rw [ha,deriv_const_mul_id]
      exact congrArg (2 - ·) (bessel_b δ z)
    rw [he]
    exact (LipschitzWith.const _).lipschitzOnWith
  obtain ⟨E,S,hS⟩ := exists_canonicalKilledBesselInteriorFamily δ x
  obtain ⟨X,hXa,hXc,hX0,hXY,_,hM⟩ := exists_absorbedBessel_intrinsic_compactLamperti_stops hx q
  apply killedBessel_coordinateLaw_of_compact_reference q x t S (hS t) hXa hXY
  intro n
  let l := E.lower n
  let r := E.upper n
  let T := scalarInteriorHorizon n
  have hl : 0 < l := positiveHalfLine_mem_iff.mp (E.inside n ⟨le_rfl,
    ((E.lower_initial n).trans (E.upper_initial n)).le⟩)
  have hlx : l < x.val := E.lower_initial n
  have hxr : x.val < r := E.upper_initial n
  have hT : 0 < T := scalarInteriorHorizon_pos n
  by_cases ht : t < T
  · let ν := brownianExtensionMeasure Q.law
    let F := completedBrownianExtensionFiltration Q.law Q.filtration
    let : IsProbabilityMeasure ν := brownianExtensionMeasure_probability Q.law
    let drivers := constructedBrownianDrivers_contract Unit
    let G := constructedBrownianDriverFiltration Unit
    have hNull : ∀ U, MeasurableSet U → ν U=0 → MeasurableSet[F 0] U :=
      fun U _ hU => completedBrownianExtensionFiltration_null_initial Q.law Q.filtration U hU
    obtain ⟨B,hB,hBa,hBi,hEq⟩ := exists_compactBesselLamperti_brownian_extension
      (μ := Q.law) (δ := δ) hx hl hlx hxr T hT X hXa hXc hX0 (hM hl hlx hxr T hT)
    obtain ⟨A,C,hAl,hrC,hAC⟩ := E.outer_margin R.isOpen R.ordConnected n
    obtain ⟨V,D,hD⟩ := exists_scalar_stopped_diffusion_bounded_of_regular hB F hBa hBi hNull
      R A l x.val r C hAl hlx hxr hrC hAC T hT
    have hXm (s : ℝ≥0) : Measurable (X s) := ((hXa s).mono (Q.filtration.le s)).measurable
    have hV := compactKilledLaw_eq_of_extendedLamperti X hXm (ae_of_all _ hXc)
      _ (measurePreserving_brownianExtension_fst Q.law) R hb hd x.property hlx hxr (E.inside n)
      hT V D hD (ae_of_all _ hX0) (ae_of_all _ hEq) t ht
    exact hV.trans (regular_bounded_stopped_killedLaw_eq hB (drivers.1 ()) F G hBa
      (drivers.2.1 ()) hBi (drivers.2.2.1 ()) hNull (fun U _ hU => drivers.2.2.2.2.2 U hU)
      R A l x.val r C hAl hlx hxr hrC hAC T hT V (S.prefix_data n) D (S.noise_cap n)
      hD (S.noise_bound n) t)
  · have hEmpty {Ω : Type} (Y : ℝ≥0 → Ω → ℝ) : {ω | t < scalarInteriorExit Y l r T ω} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      exact ht (hω.trans_le (boundedClosedExitTime_le _ _ _))
    change Measure.map (X t) (Q.law.restrict {ω | t < scalarInteriorExit X l r T ω}) =
      Measure.map ((S.prefix_data n).path t)
        ((constructedBrownianDriverMeasure Unit).restrict
          {ω | t < scalarInteriorExit (S.prefix_data n).path l r T ω})
    rw [hEmpty X,hEmpty (S.prefix_data n).path,Measure.restrict_empty,Measure.restrict_empty,Measure.map_zero,
      Measure.map_zero]

/-- The order-`N` critical right trace in (71) for every supplied killed
kernel at `θ = 2`. Only lower-order vanishing is used in (22). -/
theorem intrinsicKilledBessel_critical_hitPotential_jet {N : ℕ} (hN : 0 < N)
    {t : ℝ≥0} (ht : 0 < t) (q : KilledBesselTransitions (4-2-2*(N:ℝ)))
    (x : Fin N → ℝ) (hx : Antitone x) (v : Fin N × ℝ) :
    Tendsto (iteratedDeriv N (besselHitPotential 2 q x t v)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z in Ioi (0:ℝ), besselHitFlow 2 t x v.1 z v.2 *
        (Real.exp (-z/(2*t))/(2*t)^(N+1)))) := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let δ : ℝ := 4-2-2*(N:ℝ)
  have hδ : δ ≤ 0 := by dsimp [δ]; linarith
  have hn : (4-δ)/2-1 = (N : ℝ) := by dsimp [δ]; ring
  apply besselHitPotential_critical_jet_of_transposedSeries (by exact_mod_cast ht) q x hx v
  intro y hy z hz
  let w : positiveHalfLine.carrier := ⟨y,positiveHalfLine_mem_iff.mpr hy⟩
  have hd := killedBesselDensity_eq_series_of_canonicalCoordinateLaw
    (hδ.trans (by norm_num : (0 : ℝ) ≤ 2)) q t ht w
    (intrinsicKilledBessel_coordinateLaw hδ q t ht w)
  exact (hd hz).trans (congrArg (fun ν => besselDensitySeries ν t z y) hn)

/-- Both identities of Theorem 1.6 for every supplied process
and killed density version, including `θ = 2`. -/
theorem theorem1_6_intrinsic : Theorem1_6.{u} :=
  theorem1_6_of_killedCoordinateLaw intrinsicKilledBessel_coordinateLaw

#print axioms intrinsicKilledBessel_coordinateLaw
#print axioms intrinsicKilledBessel_critical_hitPotential_jet
#print axioms theorem1_6_intrinsic

end ExactSolIPS
