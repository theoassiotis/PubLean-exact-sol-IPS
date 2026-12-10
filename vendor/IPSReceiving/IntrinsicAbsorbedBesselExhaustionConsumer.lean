import IntrinsicAbsorbedBesselLawConsumer
import IntrinsicAbsorbedBesselPrefixConsumer
import IntrinsicBesselEndpointConsumer

/-! Remove the increasing positive charts and transport their killed laws
back to the original BESQ process. A single Brownian realization shared
across different compact charts is unnecessary. -/

open Set Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] constructedBrownianDriverMeasure_probability

namespace ExactSolIPS

private theorem scalarInteriorExit_exhaustion_mono {Ω : Type*} {I : Set ℝ} {x : ℝ}
    (X : ℝ≥0 → Ω → ℝ) (E : ScalarInteriorExhaustion I x) (ω : Ω) :
    Monotone (fun n => scalarInteriorExit X (E.lower n) (E.upper n) (scalarInteriorHorizon n) ω) := by
  intro n m hnm
  dsimp only [scalarInteriorExit,boundedClosedExitTime]
  apply le_csInf ⟨scalarInteriorHorizon m,Or.inr rfl⟩
  intro s hs
  have hcap : scalarInteriorExit X (E.lower n) (E.upper n) (scalarInteriorHorizon n) ω ≤
      scalarInteriorHorizon n := boundedClosedExitTime_le _ _ _
  change scalarInteriorExit X (E.lower n) (E.upper n) (scalarInteriorHorizon n) ω ≤ s
  rcases hs with hs | rfl
  · by_cases hsn : s ≤ scalarInteriorHorizon n
    · apply csInf_le ⟨0,fun _ _ => bot_le⟩
      apply Or.inl
      refine ⟨hsn,?_⟩
      exact (min_le_min (sub_le_sub_left (E.lower_antitone hnm) _)
        (sub_le_sub_right (E.upper_monotone hnm) _)).trans hs.2
    · exact hcap.trans (le_of_not_ge hsn)
  · exact hcap.trans (scalarInteriorHorizon_monotone hnm)

/-- A whole-path a.e. equality on the completed sample space preserves the
killed positional marginal on each literal positive compact chart. -/
theorem Process.compactKilledMeasure_eq_of_completed_path {Ω : Type*} [MeasurableSpace Ω]
    (P : Process Ω 1) {X : ℝ≥0 → NullMeasurableSpace Ω P.law → ℝ}
    (hXa : StronglyAdapted P.onCompletedNullAugmentation.filtration X)
    (he : ∀ᵐ ω ∂P.onCompletedNullAugmentation.law, ∀ t, X t ω = P.path t ω 0)
    (l u : ℝ) (T t : ℝ≥0) :
    let Y := fun t ω => P.path t ω 0
    (P.law.restrict {ω | t < scalarInteriorExit Y l u T ω}).map (Y t) =
      (P.onCompletedNullAugmentation.law.restrict {ω | t < scalarInteriorExit X l u T ω}).map (X t) := by
  intro Y
  have hY (s : ℝ≥0) : Measurable (Y s) := (measurable_pi_apply 0).comp
    (((P.adapted s).mono (P.filtration.le s)).measurable)
  have hX (s : ℝ≥0) : Measurable (X s) :=
    ((hXa s).mono (P.onCompletedNullAugmentation.filtration.le s)).measurable
  ext A hA
  rw [Measure.map_apply (hY t) hA, Measure.map_apply (hX t) hA,
    Measure.restrict_apply (hY t hA),Measure.restrict_apply (hX t hA)]
  change P.onCompletedNullAugmentation.law _ = P.onCompletedNullAugmentation.law _
  apply measure_congr
  filter_upwards [he] with ω hω
  have hXeq : ∀ s, X s ω = Y s ω := hω
  have hClock : scalarInteriorExit X l u T ω = scalarInteriorExit Y l u T ω := by
    simp only [scalarInteriorExit,boundedClosedExitTime,scalarInteriorSensor,hXeq]
  simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq,hClock,hXeq]
  rfl

/-- Once the compact killed measures agree with the matching reference
prefixes, the increasing survival exhaustion gives the exact positive
marginal used in the BESQ dual-density identity (68). -/
theorem killedBessel_coordinateLaw_of_compact_reference {δ : ℝ} (q : KilledBesselTransitions δ)
    (x : positiveHalfLine.carrier) (t : ℝ≥0)
    {E : ScalarInteriorExhaustion positiveHalfLine.carrier x.val}
    (S : ScalarInteriorFamily (constructedBrownianDriverMeasure Unit) (constructedBrownianDriver Unit ())
      ((constructedBrownianDrivers_contract Unit).1 ()) (constructedBrownianDriverFiltration Unit)
      ((constructedBrownianDrivers_contract Unit).2.1 ()) ((constructedBrownianDrivers_contract Unit).2.2.1 ())
      (bessel δ).a (bessel δ).b E)
    (hS : S.killedLaw t = canonicalKilledBesselKernel δ t x)
    {X : ℝ≥0 → NullMeasurableSpace ScalarSample (q.law x.val).law → ℝ}
    (hXa : StronglyAdapted (q.law x.val).onCompletedNullAugmentation.filtration X)
    (he : ∀ᵐ ω ∂(q.law x.val).onCompletedNullAugmentation.law, ∀ s, X s ω = (q.law x.val).path s ω 0)
    (hCompact : ∀ n, Measure.map (X t) ((q.law x.val).onCompletedNullAugmentation.law.restrict
      {ω | t < scalarInteriorExit X (E.lower n) (E.upper n) (scalarInteriorHorizon n) ω}) =
        (S.prefix_data n).killedLaw t) :
    (Measure.map (fun ω => (q.law x.val).path t ω 0) (q.law x.val).law).restrict (Ioi 0) =
      (canonicalKilledBesselKernel δ t x).restrict (Ioi 0) := by
  let P := q.law x.val
  let Y := fun s ω => P.path s ω 0
  let A (n : ℕ) := {ω | t < scalarInteriorExit Y (E.lower n) (E.upper n) (scalarInteriorHorizon n) ω}
  have hMono : Monotone A := fun _ _ hnm ω hω =>
    hω.trans_le (scalarInteriorExit_exhaustion_mono Y E ω hnm)
  have hAlive := (killedBessel_positive_iff_compact_survival q (positiveHalfLine_mem_iff.mp x.property) E).mono
    fun _ h => h t
  have hR (n : ℕ) : Measure.map (Y t) (P.law.restrict (A n)) = (S.prefix_data n).killedLaw t :=
    (P.compactKilledMeasure_eq_of_completed_path hXa he _ _ _ _).trans (hCompact n)
  have hLaw := absorbedBessel_coordinateLaw_of_compact_comparisons P S t A hMono hAlive hR
  rw [← hS,← hLaw,Measure.restrict_restrict measurableSet_Ioi,inter_self]

#print axioms Process.compactKilledMeasure_eq_of_completed_path
#print axioms killedBessel_coordinateLaw_of_compact_reference

end ExactSolIPS
