module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonEntrancePositions
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayClosedMap
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltReferenceKilling
import Mathlib.Tactic

/-! Short-time tube probabilities for the actual strict Brownian Dyson
reference, uniform over nearby configurations. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open BrownianGTCoalescence ContinuousPathHorizon

local notation "GRow" => GTInteriorRow (univ : Set ℝ)
local notation "Pdrv" N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)

attribute [local instance] constructedBrownianDriverMeasure_probability

/-- The actual array on the canonical Gibbs-initialized Brownian basis. -/
abbrev BrownianGTCanonicalArray {N : ℕ} (ν : Measure (GRow N)) [IsProbabilityMeasure ν] :=
  let c := brownianGTCanonicalDriver_contract ν
  BrownianGTArrayOnBasis (B := brownianGTCanonicalDriver ν) c.1 c.2.1 c.2.2
    (brownianGTCanonicalInitial ν) N ν

/-- The canonical tube reference uses the actual strict Gaussian Dyson
transition and its given top starting value. -/
theorem brownianGTCanonical_top_typed_law {N : ℕ} {x : GRow N}
    (G : BrownianGTCanonicalArray (Measure.dirac x)) :
    let Q := brownianGTCanonicalMeasure (Measure.dirac x)
    let X := gtObserve brownianGTPoint G.ref.raw N
    ∃ hX : ∀ t, StronglyMeasurable (X t),
      Q.map (X 0) = Measure.dirac x ∧ HasNaturalMarkovProperty Q X hX (brownianGTTransitions N) ∧
      ∀ t, (fun p => (X t p).val) =ᵐ[Q] (G.ref N).path t := by
  intro Q X
  let ν := Measure.dirac x
  let A := brownianGTCanonicalFiltration ν
  let obs := observationIn (brownianGTPoint N) id
  have hm : Measurable obs :=
    measurable_observationIn (isOpen_interiorStrictChamber isOpen_univ (N+1)).measurableSet
      (brownianGTPoint N) measurable_id
  have hRaw (t : ℝ≥0) : StronglyMeasurable ((G.ref N).path t) :=
    ((G.ref N).adapted t).mono (A.le t)
  have hObs (y : GRow N) : obs y.val = y :=
    Subtype.ext (observationIn_coe_of_mem (brownianGTPoint N) id y.val y.property)
  have hX (t : ℝ≥0) : StronglyMeasurable (X t) := (hm.comp (hRaw t).measurable).stronglyMeasurable
  refine ⟨hX,?_,?_,G.law.2.1 N le_rfl⟩
  · have h0 : X 0 =ᵐ[Q] fun _ => x := by
      filter_upwards [G.initial N le_rfl,brownianGTCanonicalInitial_dirac x] with p hp hInit
      change obs ((G.ref N).path 0 p) = x
      rw [hp,hInit,hObs]
    rw [Measure.map_congr h0,Measure.map_const,measure_univ,one_smul]
  · exact hasNaturalMarkovProperty_of_physical_observation Q (G.ref N).path hRaw obs hm
      Subtype.val hObs hX (brownianGTTransitions N) (G.law.2.2.1 N le_rfl)

/-- The time interval includes the initial time, and the ball is the common
coordinate tube in the absolute-value distance. -/
def brownianDysonPrefixTube {Ω : Type*} {N : ℕ} (X : ℝ≥0 → Ω → Fin (N+1) → ℝ)
    (c r : ℝ) (T : ℝ≥0) : Set Ω :=
  openPathSurvival (Metric.ball (fun _ => c) r) X T

theorem measurableSet_brownianDysonPrefixTube {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (X : ℝ≥0 → Ω → Fin (N+1) → ℝ) (hX : ∀ t, Measurable (X t))
    (hCont : ∀ ω, Continuous (fun t => X t ω)) (c r : ℝ) (T : ℝ≥0) :
    MeasurableSet (brownianDysonPrefixTube X c r T) :=
  measurableSet_openPathSurvival Metric.isOpen_ball X T (fun t _ => hX t) hCont

/-- Transfer the prefix probability to another realization with the same
continuous top path law. -/
theorem brownianDyson_tube_probability_eq_of_top_path_law {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {x : GRow N} (G : BrownianGTCanonicalArray (Measure.dirac x))
    (P : Measure Ω) (t : ℝ≥0) (Y : Ω → C(Iic t, Fin (N+1) → ℝ)) (hY : Measurable Y)
    (hLaw : P.map Y = (brownianGTCanonicalMeasure (Measure.dirac x)).map
      (fun p => ((G.ref N).continuousPath p).restrict (Iic t))) (c r : ℝ) :
    P {ω | ∀ s : Iic t, Y ω s ∈ Metric.ball (fun _ => c) r} =
      (brownianGTCanonicalMeasure (Measure.dirac x)) (brownianDysonPrefixTube (G.ref N).path c r t) := by
  let E : Set C(Iic t, Fin (N+1) → ℝ) := {w | ∀ s : Iic t, w s ∈ Metric.ball (fun _ => c) r}
  let : Nonempty (Iic t) := ⟨⟨0,show (0 : ℝ≥0) ≤ t from bot_le⟩⟩
  have hI : Icc (0 : ℝ≥0) t = Iic t := by
    ext s
    exact ⟨fun hs => hs.2,fun hs => ⟨bot_le,hs⟩⟩
  let : CompactSpace (Iic t) := isCompact_iff_compactSpace.mp (hI ▸ isCompact_Icc)
  have hm : MeasurableSet E := measurableSet_forall_mem_open_of_continuous_paths
    (fun (s : Iic t) (w : C(Iic t, Fin (N+1) → ℝ)) => w s)
    ContinuousMap.measurable_eval (fun w => w.continuous) Metric.isOpen_ball
  have hGm : Measurable (fun p => ((G.ref N).continuousPath p).restrict (Iic t)) :=
    ContinuousMap.measurable_iff_eval.mpr fun s =>
      (ContinuousMap.measurable_eval s.val).comp (G.ref N).continuousPath_measurable
  change P (Y ⁻¹' E) = _
  rw [← Measure.map_apply hY hm,hLaw,Measure.map_apply hGm hm]
  apply measure_congr
  filter_upwards [(G.ref N).continuousPath_eq] with p hp
  apply propext
  change (∀ s : Iic t, (G.ref N).continuousPath p s.val ∈ Metric.ball (fun _ => c) r) ↔
    (∀ s ≤ t, (G.ref N).path s p ∈ Metric.ball (fun _ => c) r)
  simp only [hp]
  exact ⟨fun h s hs => h ⟨s,hs⟩, fun h s => h s.val s.property⟩

/-- The strict Gibbs-initialized array and the coincident array on the same
Brownian paths differ by at most the closed reflection map's stability
constant times the top initial deviation, over the entire time axis. -/
theorem ae_brownianGTCanonical_path_near_coincident {N : ℕ} (x : GRow N) (c r : ℝ)
    (hr : 0 ≤ r) (hx : ∀ i, |x.val i - c| ≤ r)
    (G : BrownianGTCanonicalArray (Measure.dirac x)) :
    ∀ᵐ p ∂brownianGTCanonicalMeasure (Measure.dirac x), ∀ n ≤ N, ∀ t i,
      |(G.ref n).path t p i - coincidentRow N c n t p.2 i| ≤ (2 * (n : ℝ) + 1) * r := by
  let ν := Measure.dirac x
  let Q := brownianGTCanonicalMeasure ν
  have hProj : MeasurePreserving (fun p : BrownianGTCanonicalSample ν => p.2) Q (Pdrv N) :=
    (measurePreserving_snd (μ := brownianGTInitialMeasure ν)).comp
      (completion_toRaw_measurePreserving ((brownianGTInitialMeasure ν).prod (Pdrv N)))
  filter_upwards [brownianGTCanonicalInitial_dirac_bound x c r hx,strictInputs_ae ν c,
    hProj.quasiMeasurePreserving.ae (coincidentInputs_ae N c),
    G.ae_eq_closedGTMap (strictInputs ν c) (strictInputs_ae ν c)] with p hInit hIn hCoin hG
  intro n hn t i
  rw [hG n hn t i]
  apply closedGTMap_stability _ _ hr t n ?_ i t le_rfl
  intro j hj q u _
  rw [hIn j (hj.trans hn), hCoin j q u]
  change |((brownianGTCanonicalInitial ν j p).val q + brownianGTCanonicalDriver ν j q u p) -
    (c + brownianGTCanonicalDriver ν j q u p)| ≤ r
  rw [add_sub_add_right_eq_sub]
  exact hInit j (hj.trans hn) q

/-- The same full Brownian time interval can be used for every subsequent
strict start. The selection uses continuity at the common anchor. -/
theorem exists_coincidentBrownianDyson_tube_probability_gt (N : ℕ) (c : ℝ)
    {r : ℝ} (hr : 0 < r) {q : ℝ≥0∞} (hq : q < 1) :
    ∃ T : ℝ≥0, 0 < T ∧ q < (Pdrv N) (brownianDysonPrefixTube (coincidentRow N c N) c r T) := by
  let T (k : ℕ) : ℝ≥0 := 1 / ((k : ℝ≥0) + 1)
  have hT : Tendsto T atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa only [T,NNReal.coe_div,NNReal.coe_one,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
  have hTmono : Antitone T := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hij) 1)
  let S (k : ℕ) := brownianDysonPrefixTube (coincidentRow N c N) c r (T k)
  have hSmono : Monotone S := by
    intro i j hij p hp t ht
    exact hp t (ht.trans (hTmono hij))
  have hSall : (⋃ k, S k) = univ := by
    apply eq_univ_of_forall
    intro p
    have hCont := (continuous_coincidentRow N c N p).continuousAt (x := (0 : ℝ≥0))
    have hBall := hCont.tendsto
    rw [coincidentRow_zero] at hBall
    have hNear := hBall (Metric.ball_mem_nhds (fun _ : Fin (N+1) => c) hr)
    obtain ⟨δ,hδ,hSub⟩ := NNReal.nhds_zero_basis.mem_iff.mp hNear
    obtain ⟨k,hk⟩ := (hT.eventually (Iio_mem_nhds hδ)).exists
    refine mem_iUnion.mpr ⟨k,?_⟩
    intro t ht
    exact hSub (show t ∈ Iio δ from ht.trans_lt hk)
  have hLim := tendsto_measure_iUnion_atTop (μ := Pdrv N) hSmono
  rw [hSall,measure_univ] at hLim
  obtain ⟨k,hk⟩ := (hLim.eventually (Ioi_mem_nhds hq)).exists
  exact ⟨T k,div_pos one_pos (by positivity),hk⟩

/-- For the actual normalized Brownian Dyson top process, all strict starts
sufficiently close to coincidence share one positive localization horizon
on which the probability of staying in the prescribed tube exceeds `q`. -/
theorem exists_brownianDyson_tube_probability_gt (N : ℕ) (c : ℝ) {r : ℝ} (hr : 0 < r)
    {q : ℝ≥0∞} (hq : q < 1) :
    ∃ δ > 0, ∃ T : ℝ≥0, 0 < T ∧
      ∀ (x : GRow N), (∀ i, |x.val i - c| ≤ δ) →
      ∀ (G : BrownianGTCanonicalArray (Measure.dirac x)) (t : ℝ≥0), t ≤ T →
        q < (brownianGTCanonicalMeasure (Measure.dirac x))
          (brownianDysonPrefixTube (G.ref N).path c r t) := by
  let A : ℝ := 2 * (N : ℝ) + 1
  let δ := (r / 2) / A
  have hA : 0 < A := by dsimp [A]; positivity
  have hδ : 0 < δ := div_pos (half_pos hr) hA
  have hR : A * δ = r / 2 := by rw [mul_comm,show δ = (r / 2) / A from rfl,div_mul_cancel₀ _ hA.ne']
  obtain ⟨T,hT,hTube⟩ := exists_coincidentBrownianDyson_tube_probability_gt N c (half_pos hr) hq
  refine ⟨δ,hδ,T,hT,?_⟩
  intro x hx G t ht
  let ν := Measure.dirac x
  let Q := brownianGTCanonicalMeasure ν
  let D := brownianDysonPrefixTube (coincidentRow N c N) c (r / 2) T
  have hProj : MeasurePreserving (fun p : BrownianGTCanonicalSample ν => p.2) Q (Pdrv N) :=
    (measurePreserving_snd (μ := brownianGTInitialMeasure ν)).comp
      (completion_toRaw_measurePreserving ((brownianGTInitialMeasure ν).prod (Pdrv N)))
  have hD : MeasurableSet D := measurableSet_brownianDysonPrefixTube _
    (measurable_coincidentRow N c N) (continuous_coincidentRow N c N) _ _ _
  have hMass : Q ((fun p : BrownianGTCanonicalSample ν => p.2) ⁻¹' D) = (Pdrv N) D := by
    calc
      _ = Q.map (fun p : BrownianGTCanonicalSample ν => p.2) D :=
        (Measure.map_apply hProj.measurable hD).symm
      _ = _ := congrArg (fun M : Measure (ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)) =>
        M D) hProj.map_eq
  apply hTube.trans_le
  rw [← hMass]
  apply measure_mono_ae
  filter_upwards [ae_brownianGTCanonical_path_near_coincident x c δ hδ.le hx G] with p hp hpD
  intro s hs
  have hDs := hpD s (hs.trans ht)
  change dist (coincidentRow N c N s p.2) (fun _ : Fin (N+1) => c) < r / 2 at hDs
  change dist ((G.ref N).path s p) (fun _ : Fin (N+1) => c) < r
  apply (dist_pi_lt_iff hr).2
  intro i
  rw [Real.dist_eq]
  have hI := (dist_pi_lt_iff (half_pos hr)).1 hDs i
  rw [Real.dist_eq] at hI
  calc
    _ ≤ |(G.ref N).path s p i - coincidentRow N c N s p.2 i| +
        |coincidentRow N c N s p.2 i - c| := abs_sub_le _ _ _
    _ < r / 2 + r / 2 := add_lt_add_of_le_of_lt ((hp N le_rfl s i).trans_eq hR) hI
    _ = r := add_halves _

end InterlacingDiffusions.Stochastic.ScalarStartLaw
