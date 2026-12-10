import VandermondeZeroDynamicsAssemblyConsumer
import VandermondeZeroDynamicsFullMeasureConsumer
import VandermondeOccupationDriftConsumer

open Filter MeasureTheory ProbabilityTheory Set
open MatrixBougerol.CanonicalItoTimeShift
open InterlacingDiffusions
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

/-- Exact intrinsic dynamics for the weak-start process. The canonical
measure is kept through a measure-preserving inclusion of a measurable
full-measure set. The two Dynkin inputs are the original stopped test
martingales and their expected increments. -/
theorem exists_isNoncolliding_on_fullMeasure_of_chart_dynkin
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (x : Fin N → ℝ) (P : Process Ω N)
    (hOpen : IsOpen I.carrier) (hConn : OrdConnected I.carrier)
    (hA : ∀ z ∈ I.carrier, 0 < C.a z) {c : ℝ} (hc : c ∈ I.carrier)
    (hx : Direction.up.chamber I x) (hXc : ∀ ω, Continuous (fun t => P.path t ω))
    (hLive : ∀ᵐ ω ∂P.law, P.path 0 ω = x ∧ ∀ t > 0, strictChamber I (P.path t ω))
    (hTransitions : HasTransitions P Q.transition)
    (hShifted : ∀ {l u : ℝ}, l < u → Icc l u ⊆ I.carrier → (∀ i, x i ∈ Ioo l u) →
      ∀ T : ℝ≥0, HasVandermondeShiftedChartDynkin P.law P.filtration C P.path l u T)
    (hMean : ∀ {l u : ℝ}, l < u → Icc l u ⊆ I.carrier → (∀ i, x i ∈ Ioo l u) →
      ∀ T : ℝ≥0, HasVandermondeChartDynkin P.law C P.path l u T) :
    ∃ S : Set Ω, ∃ hS : MeasurableSet S, ∃ hFull : ∀ᵐ ω ∂P.law, ω ∈ S,
      IsNoncolliding Q x (P.vandermondeFullMeasureSubtype S hS hFull) := by
  let := P.probabilityLaw
  have hPosStrict : ∀ᵐ ω ∂P.law, ∀ t > 0, StrictMono (P.path t ω) :=
    hLive.mono fun _ h t ht => (h.2 t ht).2
  have hAllI : ∀ᵐ ω ∂P.law, ∀ (t : ℝ≥0) (i : Fin N), P.path t ω i ∈ I.carrier := by
    filter_upwards [hLive] with ω hω t i
    rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with h | h
    · subst t
      rw [hω.1]
      exact hx.1 i
    · exact (hω.2 t h).1 i
  have hI := vandermonde_repulsiveDrift_intervalIntegrable_of_chartDynkin P.law C I.carrier hOpen
    hConn hA hc P.path P.adapted hXc hPosStrict hAllI x hx.1 (hLive.mono fun _ h => h.1) hMean
  have hGood : ∀ᵐ ω ∂P.law, (P.path 0 ω = x ∧ ∀ t > 0, strictChamber I (P.path t ω)) ∧
      (∀ t i, P.path t ω i ∈ I.carrier) ∧
      (∀ i (t : ℝ≥0), IntervalIntegrable (fun r : ℝ => repulsiveDrift C i (P.path r.toNNReal ω))
        volume 0 (t : ℝ)) := by
    filter_upwards [hLive,hAllI,hI] with ω hω hIω hDrift
    exact ⟨hω,hIω,hDrift⟩
  obtain ⟨S,hFull,hS,hGoodS⟩ := hGood.exists_measurable_mem
  let P' := P.vandermondeFullMeasureSubtype S hS hFull
  have hInit' (ω : S) : P'.path 0 ω = x := (hGoodS ω ω.property).1.1
  have hPos' (ω : S) (t : ℝ≥0) (ht : 0 < t) : strictChamber I (P'.path t ω) :=
    (hGoodS ω ω.property).1.2 t ht
  have hAll' (ω : S) (t : ℝ≥0) (i : Fin N) : P'.path t ω i ∈ I.carrier :=
    (hGoodS ω ω.property).2.1 t i
  have hI' (ω : S) (i : Fin N) (t : ℝ≥0) :
      IntervalIntegrable (fun r : ℝ => repulsiveDrift C i (P'.path r.toNNReal ω)) volume 0 (t : ℝ) :=
    (hGoodS ω ω.property).2.2 i t
  have hShifted' {l u : ℝ} (hlu : l < u) (hseg : Icc l u ⊆ I.carrier)
      (hStart : ∀ i, x i ∈ Ioo l u) (T : ℝ≥0) :
      HasVandermondeShiftedChartDynkin P'.law P'.filtration C P'.path l u T := by
    intro f hf s hs m
    have h := hShifted hlu hseg hStart T f hf s hs m
    have hSub := Martingale.vandermondeFullMeasureSubtype hS hFull h
    exact hSub
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion hOpen hConn hc
  refine ⟨S,hS,hFull,Eventually.of_forall (fun ω => ⟨hInit' ω,hPos' ω⟩),?_,?_⟩
  · exact vandermonde_hasDynamics_of_chart_dynkin_of_all_paths P' C E
      (fun ω => hXc ω) hAll' (fun ω t ht => (hPos' ω t ht).2) x hx.1 hInit' hI' hShifted'
  · exact hTransitions.vandermondeFullMeasureSubtype hS hFull

#print axioms exists_isNoncolliding_on_fullMeasure_of_chart_dynkin

end ExactSolIPS
