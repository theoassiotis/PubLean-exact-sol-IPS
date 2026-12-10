module

public import InfiniteDyson.ContinuousOptionalStopping
public import MatrixBougerol.RelativeNullAugmentation
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Monotone

/-! Closed threshold times for continuous paths. A relative completion is
available for moment estimates involving processes with a.e. continuous paths. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace InfiniteDyson

noncomputable section

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- First meeting of a closed upper threshold, with `⊤` when it is never met. -/
def upperThresholdTime (X : ℝ≥0 → Ω → ℝ) (R : ℝ) (ω : Ω) : WithTop ℝ≥0 := by
  classical
  exact if {s : ℝ≥0 | R ≤ X s ω}.Nonempty then (sInf {s : ℝ≥0 | R ≤ X s ω} : ℝ≥0)
    else ⊤

theorem upperThresholdTime_le_iff {X : ℝ≥0 → Ω → ℝ} {R : ℝ} {t : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun s => X s ω)) :
    upperThresholdTime X R ω ≤ (t : WithTop ℝ≥0) ↔ ∃ s ≤ t, R ≤ X s ω := by
  let A : Set ℝ≥0 := {s | R ≤ X s ω}
  have hA : IsClosed A := isClosed_Ici.preimage hc
  have hbelow : BddBelow A := OrderBot.bddBelow _
  by_cases hn : A.Nonempty
  · unfold upperThresholdTime
    rw [ite_eq_left hn, WithTop.coe_le_coe]
    have hmin := hA.isLeast_csInf hn hbelow
    exact ⟨fun ht => ⟨sInf A, ht, hmin.1⟩, fun ⟨_, hst, hs⟩ => (hmin.2 hs).trans hst⟩
  · unfold upperThresholdTime
    rw [ite_eq_right hn]
    exact ⟨fun h => (WithTop.not_top_le_coe t h).elim, fun ⟨s, _, hs⟩ => (hn ⟨s, hs⟩).elim⟩

/-- The closed level is attained whenever the threshold time is finite. -/
theorem upperThresholdTime_value_eq {X : ℝ≥0 → Ω → ℝ} {R : ℝ} {ω : Ω}
    (hc : Continuous (fun s => X s ω)) (h0 : X 0 ω ≤ R) {t : ℝ≥0}
    (ht : upperThresholdTime X R ω = t) : X t ω = R := by
  have hhit := (upperThresholdTime_le_iff hc).mp ht.le
  obtain ⟨s, hst, hR⟩ := hhit
  have hts : t ≤ s := WithTop.coe_le_coe.mp (ht ▸ (upperThresholdTime_le_iff hc).mpr ⟨s, le_rfl, hR⟩)
  have he : s = t := le_antisymm hst hts
  subst s
  refine le_antisymm ?_ hR
  by_contra! hgt
  have hinter : R ∈ (fun s : ℝ≥0 => X s ω) '' Icc 0 t :=
    intermediate_value_Icc (show (0 : ℝ≥0) ≤ t from zero_le) hc.continuousOn ⟨h0, hgt.le⟩
  obtain ⟨s, hst, heq⟩ := hinter
  have hsT : t ≤ s := WithTop.coe_le_coe.mp (ht ▸
    (upperThresholdTime_le_iff hc).mpr ⟨s, le_rfl, le_of_eq heq.symm⟩)
  exact hgt.ne' ((le_antisymm hst.2 hsT) ▸ heq)

theorem upperThresholdTime_mono {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun s => X s ω)) : Monotone (fun R => upperThresholdTime X R ω) := by
  intro R S hRS
  change upperThresholdTime X R ω ≤ upperThresholdTime X S ω
  by_cases htop : upperThresholdTime X S ω = ⊤
  · rw [htop]
    exact le_top
  · lift upperThresholdTime X S ω to ℝ≥0 using htop with t ht
    have hle : upperThresholdTime X S ω ≤ (t : WithTop ℝ≥0) := ht.ge
    obtain ⟨s, hst, hs⟩ := (upperThresholdTime_le_iff hc).mp hle
    exact (upperThresholdTime_le_iff hc).mpr ⟨s, hst, hRS.trans hs⟩

/-- The event of meeting a closed threshold on a compact prefix is counted
using rational samples and arbitrarily small threshold relaxations. -/
theorem exists_le_threshold_iff_rational_prefix {X : ℝ≥0 → ℝ} (hc : Continuous X)
    (R : ℝ) (t : ℝ≥0) : (∃ s ≤ t, R ≤ X s) ↔
      ∀ n : ℕ, ∃ q : ℚ, R - 1 / ((n : ℝ) + 1) < X (min t (q : ℝ).toNNReal) := by
  constructor
  · rintro ⟨s, hst, hs⟩ n
    have hcont : Continuous (fun x : ℝ => X (min t x.toNNReal)) :=
      hc.comp (continuous_const.min continuous_real_toNNReal)
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : R - 1 / ((n : ℝ) + 1) < X (min t (s : ℝ).toNNReal) := by
      rw [Real.toNNReal_coe, min_eq_right hst]
      linarith
    have hn := (hcont.tendsto (s : ℝ)).eventually (lt_mem_nhds hlt)
    exact Rat.denseRange_cast.mem_nhds hn
  · intro hr
    have h0 : (0 : ℝ≥0) ≤ t := zero_le
    obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h0) hc.continuousOn
    refine ⟨s, hs.2, ?_⟩
    have hlim : Tendsto (fun n : ℕ => R - 1 / ((n : ℝ) + 1)) atTop (𝓝 R) := by
      have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [sub_zero] using (tendsto_const_nhds (x := R)).sub hinv
    refine le_of_tendsto_of_tendsto' hlim tendsto_const_nhds fun n => ?_
    obtain ⟨q, hq⟩ := hr n
    exact hq.le.trans (hmax ⟨zero_le, min_le_left _ _⟩)

/-- The closed threshold of an everywhere-continuous adapted monitor is an
actual stopping time. Right-continuity of the filtration is not required. -/
theorem upperThresholdTime_isStoppingTime {F : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (ha : Adapted F X) (hc : ∀ ω, Continuous (fun t => X t ω))
    (R : ℝ) : IsStoppingTime F (upperThresholdTime X R) := by
  intro t
  have he : {ω : Ω | upperThresholdTime X R ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ n : ℕ, ⋃ q : ℚ, {ω : Ω | R - 1 / ((n : ℝ) + 1) < X (min t (q : ℝ).toNNReal) ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    rw [upperThresholdTime_le_iff (hc ω), exists_le_threshold_iff_rational_prefix (hc ω)]
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q =>
    measurableSet_lt measurable_const ((ha _).mono (F.mono (min_le_left _ _)) le_rfl)

open MatrixBougerol.RelativeNullAugmentation

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Relative null augmentation preserves ordinary martingales. The conditional
expectation is tested against an a.e. equal original-filtration event. -/
theorem martingale_relativeFiltration {M : ℝ≥0 → Ω → E} (hM : Martingale M F P) :
    Martingale M (relativeFiltration P F) P := by
  refine ⟨stronglyAdapted_mono P F M hM.stronglyAdapted, fun s t hst => ?_⟩
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ((relativeFiltration P F).le s)
    (hM.integrable t) (fun _ _ _ => (hM.integrable s).integrableOn) ?_
    (stronglyAdapted_mono P F M hM.stronglyAdapted s).aestronglyMeasurable
  intro A hA _
  obtain ⟨_, B, hB, hAB⟩ := (measurableSet_relativeCompletion_iff P (F s) A).mp hA
  rw [Measure.restrict_congr_set hAB, hM.setIntegral_eq hst hB]

omit [IsProbabilityMeasure P] [NormedSpace ℝ E] [CompleteSpace E] in
/-- On the relative null augmentation, an a.e. continuous adapted process
has an everywhere-continuous strongly adapted version. -/
theorem exists_everywhere_continuous_relative_version
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {M : ℝ≥0 → Ω → E} (hM : StronglyAdapted F M)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∃ V : ℝ≥0 → Ω → E, StronglyAdapted (relativeFiltration P F) V ∧
      (∀ ω, Continuous (fun t => V t ω)) ∧ ∀ᵐ ω ∂P, ∀ t, V t ω = M t ω := by
  obtain ⟨A, hsub, hA, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  let V : ℝ≥0 → Ω → E := fun t => Aᶜ.indicator (M t)
  refine ⟨V, ?_, ?_, ?_⟩
  · intro t
    exact (stronglyAdapted_mono P F M hM t).indicator (measurableSet_null P (F t) hA hnull).compl
  · intro ω
    by_cases hω : ω ∈ A
    · simpa [V, hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : E)))
    · have hcω : Continuous (fun t => M t ω) := by
        by_contra hn
        exact hω (hsub hn)
      simpa [V, hω] using hcω
  · filter_upwards [ae_iff.2 (by simpa using hnull : P {ω | ¬ ω ∉ A} = 0)] with ω hω
    exact fun t => Set.indicator_of_mem hω _

end
end InfiniteDyson
