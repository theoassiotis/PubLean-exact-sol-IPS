import RepulsiveStrongGraphPathConsumer
import RepulsiveLampertiDriftConsumer
import RepulsiveStrongUniquenessConsumer
import ExactSolIPS.EntranceFeller
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! The Borel graph input for the exact transformed equation (25).
The scalar Lamperti coordinates use their original values throughout the
physical interval and a measurable extension to the ambient row space. -/

open Set Function MeasureTheory InterlacingDiffusions
open scoped NNReal Topology Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExactSolIPS

/-- A measurable ambient version of the scalar Lamperti coordinates. -/
def ipsMeasurableLampertiCoordinates {N : ℕ} (I : Interval) (C : Coefficients) (c : ℝ)
    (z : Fin N → ℝ) (i : Fin N) : ℝ := by
  classical
  exact I.carrier.piecewise (scalarLampertiPrimitive C.a c) (fun _ => 0) (z i)

theorem ipsMeasurableLampertiCoordinates_of_interior {N : ℕ} (I : Interval) (C : Coefficients) (c : ℝ)
    {z : Fin N → ℝ} (hz : ∀ i, z i ∈ I.carrier) :
    ipsMeasurableLampertiCoordinates I C c z = fun i => scalarLampertiPrimitive C.a c (z i) := by
  classical
  funext i
  simp only [ipsMeasurableLampertiCoordinates,Set.piecewise_eq_of_mem _ _ _ (hz i)]

theorem measurable_ipsMeasurableLampertiCoordinates {N : ℕ} {I : Interval} {C : Coefficients}
    (R : ScalarDiffusionRegularOn C.a C.b I.carrier) {c : ℝ} (hc : c ∈ I.carrier) :
    Measurable (ipsMeasurableLampertiCoordinates (N := N) I C c) := by
  classical
  apply Measurable.of_eval
  intro i
  exact ((R.lampertiPrimitive_contDiffOn hc).continuousOn.measurable_piecewise continuousOn_const
    I.isOpen_carrier.measurableSet).comp (measurable_pi_apply i)

theorem continuousOn_ipsMeasurableLampertiCoordinates {N : ℕ} {I : Interval} {C : Coefficients}
    (R : ScalarDiffusionRegularOn C.a C.b I.carrier) {c : ℝ} (hc : c ∈ I.carrier) :
    ContinuousOn (ipsMeasurableLampertiCoordinates (N := N) I C c) {z | ∀ i, z i ∈ I.carrier} := by
  apply continuousOn_pi.mpr
  intro i
  have h : ContinuousOn (fun z : Fin N → ℝ => scalarLampertiPrimitive C.a c (z i))
      {z | ∀ i, z i ∈ I.carrier} :=
    (R.lampertiPrimitive_contDiffOn hc).continuousOn.comp (continuous_apply i).continuousOn
      (fun _ hz => hz i)
  apply h.congr
  intro z hz
  exact congrFun (ipsMeasurableLampertiCoordinates_of_interior I C c hz) i

theorem measurable_lampertiRepulsiveDrift {N : ℕ} (C : Coefficients) (c : ℝ) :
    Measurable (fun z : Fin N → ℝ => fun i => lampertiRepulsiveDrift C c i z) := by
  apply Measurable.of_eval
  intro i
  have hA : Measurable C.a := by unfold Coefficients.a; fun_prop
  have hB : Measurable C.b := by unfold Coefficients.b; fun_prop
  have hCoord : Measurable (fun z : Fin N → ℝ => z i) := measurable_pi_apply i
  have hPair : Measurable (fun z : Fin N → ℝ => ∑ j ∈ Finset.univ.erase i, 1/(z i-z j)) := by
    apply Finset.measurable_sum
    intro j _
    exact measurable_const.div (hCoord.sub (measurable_pi_apply j))
  exact ((hA.comp hCoord).mul ((measurable_deriv (deriv (scalarLampertiPrimitive C.a c))).comp hCoord)).add
    (((measurable_deriv (scalarLampertiPrimitive C.a c)).comp hCoord).mul
      ((hB.comp hCoord).add ((measurable_const.mul (hA.comp hCoord)).mul hPair)))

/-- The actual transformed equation for the IPS, with weak initial order
permitted by its strictness condition at positive times. -/
def ipsLampertiSolutionGraph {N : ℕ} (I : Interval) (C : Coefficients) (c : ℝ) (x : Fin N → ℝ) :
    Set (C(ℝ≥0,Fin N → ℝ) × C(ℝ≥0,Fin N → ℝ)) :=
  cumulativeAdditiveSolutionGraph {z | ∀ i, z i ∈ I.carrier} {z | strictChamber I z}
    (ipsMeasurableLampertiCoordinates I C c) (fun z i => lampertiRepulsiveDrift C c i z) x

def ipsFiniteLampertiSolutionGraph {N : ℕ} (T : ℝ≥0) (I : Interval) (C : Coefficients) (c : ℝ)
    (x : Fin N → ℝ) : Set (C(ℝ≥0,Fin N → ℝ) × C(ℝ≥0,Fin N → ℝ)) :=
  finiteCumulativeAdditiveSolutionGraph T {z | ∀ i, z i ∈ I.carrier} {z | strictChamber I z}
    (ipsMeasurableLampertiCoordinates I C c) (fun z i => lampertiRepulsiveDrift C c i z) x

theorem measurableSet_ipsLampertiSolutionGraph {N : ℕ} {I : Interval} {C : Coefficients}
    (R : ScalarDiffusionRegularOn C.a C.b I.carrier) {c : ℝ} (hc : c ∈ I.carrier) (x : Fin N → ℝ) :
    MeasurableSet (ipsLampertiSolutionGraph I C c x) := by
  have hV : IsOpen {z : Fin N → ℝ | ∀ i, z i ∈ I.carrier} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => I.isOpen_carrier.preimage (continuous_apply i)
  exact measurableSet_cumulativeAdditiveSolutionGraph hV (isOpen_strictChamber I N)
    (measurable_ipsMeasurableLampertiCoordinates R hc)
    (continuousOn_ipsMeasurableLampertiCoordinates R hc) (measurable_lampertiRepulsiveDrift C c) x

theorem measurableSet_ipsFiniteLampertiSolutionGraph {N : ℕ} (T : ℝ≥0) {I : Interval} {C : Coefficients}
    (R : ScalarDiffusionRegularOn C.a C.b I.carrier) {c : ℝ} (hc : c ∈ I.carrier) (x : Fin N → ℝ) :
    MeasurableSet (ipsFiniteLampertiSolutionGraph T I C c x) := by
  have hV : IsOpen {z : Fin N → ℝ | ∀ i, z i ∈ I.carrier} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => I.isOpen_carrier.preimage (continuous_apply i)
  exact measurableSet_finiteCumulativeAdditiveSolutionGraph T hV (isOpen_strictChamber I N)
    (measurable_ipsMeasurableLampertiCoordinates R hc)
    (continuousOn_ipsMeasurableLampertiCoordinates R hc) (measurable_lampertiRepulsiveDrift C c) x

private theorem integrableOn_clockedGraph_drift {N : ℕ} {I : Interval} {C : Coefficients}
    {c : ℝ} {x : Fin N → ℝ} {clock : ℝ≥0 → ℝ≥0}
    {p : C(ℝ≥0,Fin N → ℝ) × C(ℝ≥0,Fin N → ℝ)}
    (hp : p ∈ clockedCumulativeAdditiveSolutionGraph clock
      {z | ∀ i, z i ∈ I.carrier} {z | strictChamber I z}
      (ipsMeasurableLampertiCoordinates I C c) (fun z i => lampertiRepulsiveDrift C c i z) x)
    (t : ℝ≥0) :
    IntegrableOn (fun r : ℝ => fun i => lampertiRepulsiveDrift C c i (p.2 r.toNNReal))
      (Ioc (0:ℝ) t) volume := by
  obtain ⟨n,hn⟩ := exists_nat_ge (t:ℝ)
  exact (hp.2.2.2.1 n).mono_set fun r hr =>
    ⟨(neg_nonpos.mpr (Nat.cast_nonneg n)).trans hr.1.le,hr.2.trans hn⟩

private theorem clockedGraph_component_equation {N : ℕ} {I : Interval} {C : Coefficients}
    {c : ℝ} {x : Fin N → ℝ} {clock : ℝ≥0 → ℝ≥0}
    {p : C(ℝ≥0,Fin N → ℝ) × C(ℝ≥0,Fin N → ℝ)}
    (hp : p ∈ clockedCumulativeAdditiveSolutionGraph clock
      {z | ∀ i, z i ∈ I.carrier} {z | strictChamber I z}
      (ipsMeasurableLampertiCoordinates I C c) (fun z i => lampertiRepulsiveDrift C c i z) x)
    (t : ℝ≥0) (i : Fin N) :
    scalarLampertiPrimitive C.a c (p.2 (clock t) i)-scalarLampertiPrimitive C.a c (p.2 0 i) =
      p.1 (clock t) i-p.1 0 i+
        ∫ r in Ioc (0:ℝ) (clock t:ℝ), lampertiRepulsiveDrift C c i (p.2 r.toNNReal) := by
  have he := hp.2.2.2.2 t
  have hx : ∀ i, x i ∈ I.carrier := hp.1 ▸ hp.2.1 0
  rw [ipsMeasurableLampertiCoordinates_of_interior I C c (hp.2.1 (clock t)),
    ipsMeasurableLampertiCoordinates_of_interior I C c hx] at he
  have hInt := integrableOn_clockedGraph_drift hp (clock t)
  rw [intervalIntegral.integral_of_le (clock t).coe_nonneg] at he
  have he' := congrFun he i
  simp only [Pi.sub_apply,Pi.add_apply] at he'
  rw [eval_integral (fun j => hInt.eval j) i] at he'
  simpa only [hp.1] using he'

private theorem rows_eqOn_of_clockedGraph {N : ℕ} {I : Interval} {C : Coefficients}
    (R : ScalarDiffusionRegularOn C.a C.b I.carrier) {c : ℝ} (hc : c ∈ I.carrier)
    {x : Fin N → ℝ} {clock : ℝ≥0 → ℝ≥0} {T : ℝ≥0} (hT : 0 < T)
    (hClock : ∀ t ≤ T, clock t = t)
    {p q : C(ℝ≥0,Fin N → ℝ) × C(ℝ≥0,Fin N → ℝ)}
    (hp : p ∈ clockedCumulativeAdditiveSolutionGraph clock
      {z | ∀ i, z i ∈ I.carrier} {z | strictChamber I z}
      (ipsMeasurableLampertiCoordinates I C c) (fun z i => lampertiRepulsiveDrift C c i z) x)
    (hq : q ∈ clockedCumulativeAdditiveSolutionGraph clock
      {z | ∀ i, z i ∈ I.carrier} {z | strictChamber I z}
      (ipsMeasurableLampertiCoordinates I C c) (fun z i => lampertiRepulsiveDrift C c i z) x)
    (hDriver : p.1 = q.1) : EqOn p.2 q.2 (Iic T) := by
  refine repulsiveRows_eqOn_of_lampertiEquation R hc hT (W := p.1)
    p.2.continuous q.2.continuous (hp.1.trans hq.1.symm)
    (fun t _ => hp.2.1 t) (fun t _ => hq.2.1 t)
    (fun t ht _ => (hp.2.2.1 t ht).2) (fun t ht _ => (hq.2.2.1 t ht).2)
    (fun i t _ => (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr
      ((integrableOn_clockedGraph_drift hp t).eval i))
    (fun i t _ => (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr
      ((integrableOn_clockedGraph_drift hq t).eval i)) ?_ ?_
  · intro t ht i
    simpa only [hClock t ht] using clockedGraph_component_equation hp t i
  · intro t ht i
    simpa only [hClock t ht,hDriver] using clockedGraph_component_equation hq t i

/-- The Borel graph retains the original componentwise integral equation
and local integrability on every real interval. -/
theorem ipsLampertiSolutionGraph_equation {N : ℕ} {I : Interval} {C : Coefficients}
    {c : ℝ} {x : Fin N → ℝ}
    {p : C(ℝ≥0,Fin N → ℝ) × C(ℝ≥0,Fin N → ℝ)}
    (hp : p ∈ ipsLampertiSolutionGraph I C c x) :
    (∀ i s t, IntervalIntegrable
      (fun r : ℝ => lampertiRepulsiveDrift C c i (p.2 r.toNNReal)) volume s t) ∧
    ∀ t i, scalarLampertiPrimitive C.a c (p.2 t i)-scalarLampertiPrimitive C.a c (p.2 0 i) =
      p.1 t i-p.1 0 i+∫ r in Ioc (0:ℝ) (t:ℝ),lampertiRepulsiveDrift C c i (p.2 r.toNNReal) := by
  refine ⟨?_,fun t i => clockedGraph_component_equation hp t i⟩
  intro i s t
  obtain ⟨n,hn⟩ := exists_nat_ge (max |s| |t|)
  have hIn (r : ℝ) (hr : r ∈ uIcc s t) : r ∈ Icc (-(n:ℝ)) n := by
    have hs := (le_max_left |s| |t|).trans hn
    have ht := (le_max_right |s| |t|).trans hn
    rcases mem_uIcc.mp hr with hr | hr
    · exact ⟨(neg_le_of_abs_le hs).trans hr.1,hr.2.trans (le_of_abs_le ht)⟩
    · exact ⟨(neg_le_of_abs_le ht).trans hr.1,hr.2.trans (le_of_abs_le hs)⟩
  have hScalar : IntegrableOn (fun r : ℝ => lampertiRepulsiveDrift C c i (p.2 r.toNNReal))
      (Icc (-(n:ℝ)) n) volume := (hp.2.2.2.1 n).eval i
  exact (hScalar.mono_set hIn).intervalIntegrable

/-- The full deterministic IPS solution graph has an injective driver
projection, by the checked common-noise comparison including initial ties. -/
theorem ipsLampertiSolutionGraph_driver_unique {N : ℕ} {I : Interval} {C : Coefficients}
    (R : ScalarDiffusionRegularOn C.a C.b I.carrier) {c : ℝ} (hc : c ∈ I.carrier)
    {x : Fin N → ℝ} :
    ∀ p ∈ ipsLampertiSolutionGraph I C c x,
      ∀ q ∈ ipsLampertiSolutionGraph I C c x, p.1 = q.1 → p.2 = q.2 := by
  intro p hp q hq hDriver
  ext t i
  have he := rows_eqOn_of_clockedGraph R hc (T := t+1) (by positivity)
    (clock := id) (fun _ _ => rfl) hp hq hDriver
  exact congrFun (he (show t ≤ t+1 from le_add_of_nonneg_right zero_le)) i

/-- Flat-tail finite solution graphs have the same driver uniqueness.
The zero horizon gives the constant starting row directly. -/
theorem ipsFiniteLampertiSolutionGraph_driver_unique {N : ℕ} (T : ℝ≥0) {I : Interval} {C : Coefficients}
    (R : ScalarDiffusionRegularOn C.a C.b I.carrier) {c : ℝ} (hc : c ∈ I.carrier)
    {x : Fin N → ℝ} :
    ∀ p ∈ ipsFiniteLampertiSolutionGraph T I C c x,
      ∀ q ∈ ipsFiniteLampertiSolutionGraph T I C c x, p.1 = q.1 → p.2 = q.2 := by
  intro p hp q hq hDriver
  ext t i
  rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ T) with hT | hT
  · subst T
    have he : p.2 0 = q.2 0 := hp.1.1.trans hq.1.1.symm
    have hpf : p.2 t = p.2 0 := by simpa only [min_zero] using hp.2.2 t
    have hqf : q.2 t = q.2 0 := by simpa only [min_zero] using hq.2.2 t
    exact congrFun (hpf.trans (he.trans hqf.symm)) i
  · have he := rows_eqOn_of_clockedGraph R hc hT
      (clock := fun t => min t T) (fun _ ht => min_eq_left ht) hp.1 hq.1 hDriver
    exact congrFun ((hp.2.2 t).trans ((he (min_le_right t T)).trans (hq.2.2 t).symm)) i

/-- Exact componentwise equations and integrability from zero supply the
Borel graph used for measurable strong selection. -/
theorem mem_ipsLampertiSolutionGraph_of_equation {N : ℕ} {I : Interval} {C : Coefficients}
    {c : ℝ} {x : Fin N → ℝ} {W X : C(ℝ≥0,Fin N → ℝ)}
    (hStart : X 0 = x) (hInside : ∀ t i, X t i ∈ I.carrier)
    (hOrder : ∀ t > 0, StrictMono (X t))
    (hInt : ∀ i s t, IntervalIntegrable (fun r : ℝ => lampertiRepulsiveDrift C c i (X r.toNNReal)) volume s t)
    (hEq : ∀ t i, scalarLampertiPrimitive C.a c (X t i)-scalarLampertiPrimitive C.a c (X 0 i) =
      W t i-W 0 i+∫ r in Ioc (0:ℝ) (t:ℝ),lampertiRepulsiveDrift C c i (X r.toNNReal)) :
    (W,X) ∈ ipsLampertiSolutionGraph I C c x := by
  have hVector (s t : ℝ) : IntervalIntegrable
      (fun r : ℝ => fun i => lampertiRepulsiveDrift C c i (X r.toNNReal)) volume s t := by
    rw [intervalIntegrable_iff]
    exact Integrable.of_eval fun i => (intervalIntegrable_iff.mp (hInt i s t))
  refine ⟨hStart,hInside,fun t ht => ⟨hInside t,hOrder t ht⟩,?_,?_⟩
  · intro n
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le
      ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n))).mp
      (hVector (-(n:ℝ)) n)
  · intro t
    change ipsMeasurableLampertiCoordinates I C c (X t)-ipsMeasurableLampertiCoordinates I C c x =
      W t-W 0+∫ r in (0:ℝ)..(t:ℝ), (fun i => lampertiRepulsiveDrift C c i (X r.toNNReal))
    rw [ipsMeasurableLampertiCoordinates_of_interior I C c (hInside t),
      ipsMeasurableLampertiCoordinates_of_interior I C c (hStart ▸ hInside 0)]
    ext i
    have h := hEq t i
    have hv := (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp (hVector 0 t)
    simp only [Pi.sub_apply,Pi.add_apply,intervalIntegral.integral_of_le t.coe_nonneg,
      eval_integral (fun j => hv.eval j) i]
    simpa only [hStart] using h

/-- The full-path selector and every positive finite-prefix selector
are Borel and agree on each actual deterministic solution pair. -/
theorem exists_measurable_causal_ipsLampertiSelector {N : ℕ} {I : Interval} {C : Coefficients}
    (R : ScalarDiffusionRegularOn C.a C.b I.carrier) {c : ℝ} (hc : c ∈ I.carrier)
    (x : Fin N → ℝ) :
    ∃ F : C(ℝ≥0,Fin N → ℝ) → C(ℝ≥0,Fin N → ℝ), Measurable F ∧
      (∀ p ∈ ipsLampertiSolutionGraph I C c x, F p.1 = p.2) ∧
      ∀ T : ℝ≥0, 0 < T →
        ∃ F₀ : C(ℝ≥0,Fin N → ℝ) → C(ℝ≥0,Fin N → ℝ), Measurable F₀ ∧
          ∀ p ∈ ipsLampertiSolutionGraph I C c x,
            F₀ (flatContinuousPath T p.1) = flatContinuousPath T p.2 := by
  obtain ⟨F,hF,hFEq⟩ := exists_measurable_selector_of_unique_borel_graph
    (ipsLampertiSolutionGraph I C c x) (measurableSet_ipsLampertiSolutionGraph R hc x)
    (ipsLampertiSolutionGraph_driver_unique R hc) (ContinuousMap.const _ x)
  refine ⟨F,hF,hFEq,?_⟩
  intro T hT
  exact exists_measurable_prefix_selector_of_unique_borel_graph
    (ipsLampertiSolutionGraph I C c x) (ipsFiniteLampertiSolutionGraph T I C c x)
    (measurableSet_ipsFiniteLampertiSolutionGraph T R hc x)
    (ipsFiniteLampertiSolutionGraph_driver_unique T R hc)
    (flatContinuousPath T) (flatContinuousPath T)
    (fun p hp => flatContinuousPath_mem_finiteCumulativeAdditiveSolutionGraph hT hp)
    (ContinuousMap.const _ x)

#print axioms measurableSet_ipsLampertiSolutionGraph
#print axioms measurableSet_ipsFiniteLampertiSolutionGraph
#print axioms ipsLampertiSolutionGraph_driver_unique
#print axioms ipsFiniteLampertiSolutionGraph_driver_unique
#print axioms mem_ipsLampertiSolutionGraph_of_equation
#print axioms exists_measurable_causal_ipsLampertiSelector
#print axioms ipsLampertiSolutionGraph_equation

end ExactSolIPS
