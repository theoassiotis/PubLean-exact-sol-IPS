module

public import InfiniteDyson.Configuration
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact

/-! Borel measurability of configuration evaluations for the vague topology.
The interval taper argument is a narrow port of the corresponding argument in
`SineBetaDLR.CircularLimitUniqueness`; no configuration instances are replaced. -/

@[expose] public section

open MeasureTheory MeasurableSpace Set Filter Topology TopologicalSpace
open scoped ENNReal CompactlySupported

namespace InfiniteDyson

noncomputable section

theorem continuous_vagueTest (f : C_c(ℝ, ℝ)) : Continuous (vagueTest f) := by
  apply continuous_iff_le_induced.mpr
  exact iInf_le _ f

theorem measurable_vagueTest (f : C_c(ℝ, ℝ)) : Measurable (vagueTest f) :=
  (continuous_vagueTest f).measurable

private def taperRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem taperRadius_pos (n : ℕ) : 0 < taperRadius n := by
  unfold taperRadius
  positivity

private theorem taperRadius_le_one (n : ℕ) : taperRadius n ≤ 1 := by
  unfold taperRadius
  exact (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)

private def intervalTaper (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (thickenedIndicator (taperRadius_pos n) (Icc a b) x : ℝ)

private theorem continuous_intervalTaper (a b : ℝ) (n : ℕ) :
    Continuous (intervalTaper a b n) :=
  NNReal.continuous_coe.comp (thickenedIndicator (taperRadius_pos n) (Icc a b)).continuous

private theorem intervalTaper_zero (a b : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∉ Metric.cthickening 1 (Icc a b)) : intervalTaper a b n x = 0 := by
  have hx' : x ∉ Metric.thickening (taperRadius n) (Icc a b) :=
    fun h => hx (Metric.thickening_subset_cthickening_of_le (taperRadius_le_one n) (Icc a b) h)
  simp [intervalTaper, thickenedIndicator_zero (taperRadius_pos n) _ hx']

private theorem compactSupport_intervalTaper (a b : ℝ) (n : ℕ) :
    HasCompactSupport (intervalTaper a b n) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc : IsCompact (Icc a b)).cthickening (r := 1))
  intro x hx
  by_contra h
  exact hx (intervalTaper_zero a b n h)

private theorem tendsto_intervalTaper (a b x : ℝ) :
    Tendsto (fun n => intervalTaper a b n x) atTop
      (𝓝 ((Icc a b).indicator (fun _ => (1 : ℝ)) x)) := by
  have h := tendsto_pi_nhds.mp
    (thickenedIndicator_tendsto_indicator_closure taperRadius_pos
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)) (Icc a b)) x
  have hc := NNReal.continuous_coe.continuousAt.tendsto.comp h
  simpa [intervalTaper, Function.comp_def, IsClosed.closure_eq isClosed_Icc,
    NNReal.coe_indicator] using hc

private theorem tendsto_integral_intervalTaper (ξ : Configuration) (a b : ℝ) :
    Tendsto (fun n => ∫ x, intervalTaper a b n x ∂ξ.mass) atTop
      (𝓝 ((ξ.mass (Icc a b)).toReal)) := by
  let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
  let D := Metric.cthickening 1 (Icc a b)
  have hDc : IsCompact D := isCompact_Icc.cthickening
  have hDm : MeasurableSet D := hDc.measurableSet
  have hBound : Integrable (D.indicator (fun _ => (1 : ℝ))) ξ.mass := by
    apply IntegrableOn.integrable_indicator _ hDm
    exact integrableOn_const hDc.measure_ne_top
  have h := tendsto_integral_of_dominated_convergence (D.indicator (fun _ => (1 : ℝ)))
    (fun n => (continuous_intervalTaper a b n).measurable.aestronglyMeasurable)
    hBound (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => tendsto_intervalTaper a b x)
  · simpa only [integral_indicator measurableSet_Icc, integral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter] using h
  · by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ intervalTaper a b n x from NNReal.coe_nonneg _)]
      exact_mod_cast thickenedIndicator_le_one (taperRadius_pos n) (Icc a b) x
    · rw [indicator_of_notMem hx, intervalTaper_zero a b n hx, norm_zero]

/-- Every closed bounded interval evaluation is measurable for the existing vague Borel space. -/
theorem measurable_configuration_mass_Icc (a b : ℝ) :
    Measurable (fun ξ : Configuration => ξ.mass (Icc a b)) := by
  have hI : Measurable (fun ξ : Configuration => (ξ.mass (Icc a b)).toReal) := by
    apply measurable_of_tendsto_metrizable
      (f := fun n ξ => ∫ x, intervalTaper a b n x ∂ξ.mass)
    · intro n
      let f : C_c(ℝ, ℝ) :=
        ⟨⟨intervalTaper a b n, continuous_intervalTaper a b n⟩, compactSupport_intervalTaper a b n⟩
      exact measurable_vagueTest f
    · exact tendsto_pi_nhds.mpr fun ξ => tendsto_integral_intervalTaper ξ a b
  have he : (fun ξ : Configuration => ENNReal.ofReal ((ξ.mass (Icc a b)).toReal)) =
      fun ξ => ξ.mass (Icc a b) := by
    funext ξ
    let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
    exact ENNReal.ofReal_toReal isCompact_Icc.measure_ne_top
  rw [← he]
  exact hI.ennreal_ofReal

/-- Restricting a configuration to a closed bounded interval gives a measurable finite measure. -/
theorem measurable_configuration_mass_restrict_Icc (a b : ℝ) :
    Measurable (fun ξ : Configuration => ξ.mass.restrict (Icc a b)) := by
  let μ := fun ξ : Configuration => ξ.mass.restrict (Icc a b)
  have (ξ : Configuration) : IsFiniteMeasure (μ ξ) := by
    let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
    exact ⟨by simpa [μ, Measure.restrict_apply MeasurableSet.univ] using
      (isCompact_Icc : IsCompact (Icc a b)).measure_lt_top (μ := ξ.mass)⟩
  apply Measurable.measure_of_isPiSystem
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Icc ℝ)) (isPiSystem_Icc id id)
  · rintro _ ⟨c, d, _, rfl⟩
    simp only [Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc]
    exact measurable_configuration_mass_Icc (max c a) (min d b)
  · simpa only [μ, Measure.restrict_apply MeasurableSet.univ, univ_inter] using
      measurable_configuration_mass_Icc a b

/-- Every Borel-set evaluation is measurable for the existing vague Borel sigma-field. -/
theorem measurable_configuration_mass_apply {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun ξ : Configuration => ξ.mass A) := by
  let D := fun n : ℕ => Icc (-(n : ℝ)) (n : ℝ)
  have hD : Monotone D := by
    intro n m hnm
    exact Icc_subset_Icc (neg_le_neg (by exact_mod_cast hnm)) (by exact_mod_cast hnm)
  have hUnion : (⋃ n : ℕ, A ∩ D n) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact hn.1
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact mem_iUnion.mpr ⟨n, hx, abs_le.mp hn.le⟩
  have he (ξ : Configuration) : ξ.mass A = ⨆ n : ℕ, ξ.mass (A ∩ D n) := by
    calc
      ξ.mass A = ξ.mass (⋃ n : ℕ, A ∩ D n) := congrArg ξ.mass hUnion.symm
      _ = _ := (show Monotone (fun n => A ∩ D n) from fun n m hnm =>
        inter_subset_inter_right A (hD hnm)).measure_iUnion
  simp_rw [he]
  apply Measurable.iSup
  intro n
  simpa only [Function.comp_def, Measure.restrict_apply hA, D] using
    (Measure.measurable_coe hA).comp
      (measurable_configuration_mass_restrict_Icc (-(n : ℝ)) (n : ℝ))

/-- The vague Borel sigma-field makes the underlying measure map Giry-measurable. -/
theorem measurable_configuration_mass : Measurable Configuration.mass :=
  Measure.measurable_of_measurable_coe _ fun _ hA => measurable_configuration_mass_apply hA


private def testBox (n : ℕ) : Set ℝ := Icc (-(n : ℝ)) (n : ℝ)

private abbrev BoxTest (n : ℕ) :=
  {f : C(ℝ, ℝ) // Function.support f ⊆ testBox n}

private instance (n : ℕ) : Nonempty (BoxTest n) :=
  ⟨⟨0, by simp [Function.support_zero]⟩⟩

private instance (n : ℕ) : SecondCountableTopology (BoxTest n) :=
  secondCountableTopology_induced (BoxTest n) C(ℝ, ℝ) Subtype.val

private theorem boxTest_compactSupport (n : ℕ) (f : BoxTest n) :
    HasCompactSupport (f.val : ℝ → ℝ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc f.property

private def boxDense (n k : ℕ) : BoxTest n := denseSeq (BoxTest n) k

private theorem exists_boxDense_approx (n : ℕ) (f : BoxTest n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ x : ℝ, |(boxDense n k).val x - f.val x| < δ := by
  let D := testBox n
  let : CompactSpace D := isCompact_iff_compactSpace.mp isCompact_Icc
  let R : BoxTest n → C(D, ℝ) := fun g => g.val.restrict D
  have hR : Continuous R :=
    (ContinuousMap.continuous_restrict D).comp continuous_subtype_val
  have hU : IsOpen (R ⁻¹' Metric.ball (R f) δ) := Metric.isOpen_ball.preimage hR
  have hfU : f ∈ R ⁻¹' Metric.ball (R f) δ := by
    change dist (R f) (R f) < δ
    simpa using hδ
  obtain ⟨k, hk⟩ := (denseRange_denseSeq (BoxTest n)).exists_mem_open
    hU ⟨f, hfU⟩
  refine ⟨k, fun x => ?_⟩
  by_cases hx : x ∈ D
  · have h := (ContinuousMap.dist_apply_le_dist (f := R (boxDense n k))
        (g := R f) ⟨x, hx⟩).trans_lt hk
    simpa [R, boxDense, Real.dist_eq] using h
  · have hz (g : BoxTest n) : g.val x = 0 := by
      by_contra hg
      exact hx (g.property hg)
    simp [hz, hδ]

private def boxCutoff (n : ℕ) (x : ℝ) : ℝ :=
  (thickenedIndicator (show (0 : ℝ) < 1 by norm_num) (testBox n) x : ℝ)

private theorem continuous_boxCutoff (n : ℕ) : Continuous (boxCutoff n) :=
  NNReal.continuous_coe.comp (thickenedIndicator (show (0 : ℝ) < 1 by norm_num)
    (testBox n)).continuous

private theorem compactSupport_boxCutoff (n : ℕ) : HasCompactSupport (boxCutoff n) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc : IsCompact (testBox n)).cthickening (r := 1))
  intro x hx
  by_contra h
  apply hx
  simp only [boxCutoff, NNReal.coe_eq_zero]
  exact thickenedIndicator_zero (by norm_num) _
    (fun h' => h (Metric.thickening_subset_cthickening 1 (testBox n) h'))

private theorem boxCutoff_nonneg (n : ℕ) (x : ℝ) : 0 ≤ boxCutoff n x := NNReal.coe_nonneg _

private theorem boxCutoff_one (n : ℕ) {x : ℝ} (hx : x ∈ testBox n) :
    boxCutoff n x = 1 := by
  simp [boxCutoff, thickenedIndicator_one _ _ hx]

abbrev CountTestIndex := ℕ ⊕ (ℕ × ℕ)

private def countTest : CountTestIndex → C_c(ℝ, ℝ)
  | .inl n => ⟨⟨boxCutoff n, continuous_boxCutoff n⟩, compactSupport_boxCutoff n⟩
  | .inr (n, k) => ⟨(boxDense n k).val, boxTest_compactSupport n (boxDense n k)⟩

@[no_expose] def countCoordinates (γ : Configuration) (i : CountTestIndex) : ℝ :=
  vagueTest (countTest i) γ

/-- Each count coordinate is evaluation against a compactly supported test. -/
theorem countCoordinates_has_compactTest (i : CountTestIndex) :
    ∃ f : C_c(ℝ, ℝ), ∀ ξ, countCoordinates ξ i = vagueTest f ξ :=
  ⟨countTest i, fun _ => rfl⟩

@[instance_reducible]
private def countTopology : TopologicalSpace Configuration :=
  TopologicalSpace.induced countCoordinates inferInstance

private theorem integral_boxTest_sub_le (n : ℕ) (f g : BoxTest n) (γ : Configuration)
    {δ : ℝ} (hδ : 0 ≤ δ) (hfg : ∀ x, |f.val x - g.val x| ≤ δ) :
    |(∫ x, f.val x ∂γ.mass) - (∫ x, g.val x ∂γ.mass)| ≤
      δ * ∫ x, boxCutoff n x ∂γ.mass := by
  let : IsLocallyFiniteMeasure γ.mass := γ.locallyFinite
  have hf := f.val.continuous.integrable_of_hasCompactSupport (boxTest_compactSupport n f)
    (μ := γ.mass)
  have hg := g.val.continuous.integrable_of_hasCompactSupport (boxTest_compactSupport n g)
    (μ := γ.mass)
  have hc := (continuous_boxCutoff n).integrable_of_hasCompactSupport
    (compactSupport_boxCutoff n) (μ := γ.mass)
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  calc
    ‖∫ x, f.val x - g.val x ∂γ.mass‖ ≤ ∫ x, ‖f.val x - g.val x‖ ∂γ.mass :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, δ * boxCutoff n x ∂γ.mass := by
      apply integral_mono (hf.sub hg).norm (hc.const_mul δ)
      intro x
      by_cases hx : x ∈ testBox n
      · simpa [boxCutoff_one n hx, Real.norm_eq_abs] using hfg x
      · have hz (u : BoxTest n) : u.val x = 0 := by
          by_contra hu
          exact hx (u.property hu)
        change ‖f.val x - g.val x‖ ≤ _
        rw [hz f, hz g, sub_self, norm_zero]
        exact mul_nonneg hδ (boxCutoff_nonneg n x)
    _ = δ * ∫ x, boxCutoff n x ∂γ.mass := integral_const_mul _ _

private theorem countTopology_continuous_selected (i : CountTestIndex) :
    @Continuous Configuration ℝ countTopology inferInstance
      (fun γ => vagueTest (countTest i) γ) := by
  let : TopologicalSpace Configuration := countTopology
  have hc : Continuous countCoordinates := continuous_induced_dom
  exact (continuous_apply i).comp hc

private theorem countTopology_continuous_integral_boxTest (n : ℕ) (f : BoxTest n) :
    @Continuous Configuration ℝ countTopology inferInstance
      (fun γ => ∫ x, f.val x ∂γ.mass) := by
  let : TopologicalSpace Configuration := countTopology
  apply continuous_iff_continuousAt.mpr
  intro γ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M : ℝ := ∫ x, boxCutoff n x ∂γ.mass
  have hM : 0 ≤ M := integral_nonneg (boxCutoff_nonneg n)
  let δ : ℝ := ε / (3 * (M + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : δ * (M + 1) = ε / 3 := by
    dsimp [δ]
    field_simp
  obtain ⟨k, hk⟩ := exists_boxDense_approx n f hδ
  let g := boxDense n k
  have herror (η : Configuration) := integral_boxTest_sub_le n f g η hδ.le
    (fun x => (by simpa only [abs_sub_comm] using (hk x).le))
  have hc : Continuous (fun η : Configuration => ∫ x, boxCutoff n x ∂η.mass) :=
    countTopology_continuous_selected (.inl n)
  have hg : Continuous (fun η : Configuration => ∫ x, g.val x ∂η.mass) :=
    countTopology_continuous_selected (.inr (n, k))
  have hmass : ∀ᶠ η in 𝓝 γ, (∫ x, boxCutoff n x ∂η.mass) < M + 1 :=
    hc.continuousAt.eventually (Iio_mem_nhds (lt_add_one M))
  have hnear : ∀ᶠ η in 𝓝 γ,
      dist (∫ x, g.val x ∂η.mass) (∫ x, g.val x ∂γ.mass) < ε / 3 :=
    Metric.tendsto_nhds.mp hg.continuousAt (ε / 3) (by positivity)
  filter_upwards [hmass, hnear] with η hη hηg
  have hsmallη : |(∫ x, f.val x ∂η.mass) - (∫ x, g.val x ∂η.mass)| < ε / 3 :=
    (herror η).trans_lt ((mul_lt_mul_of_pos_left hη hδ).trans_eq hδeq)
  have hsmallγ : |(∫ x, f.val x ∂γ.mass) - (∫ x, g.val x ∂γ.mass)| < ε / 3 :=
    (herror γ).trans_lt ((mul_lt_mul_of_pos_left (lt_add_one M) hδ).trans_eq hδeq)
  have htri := dist_triangle (∫ x, f.val x ∂η.mass) (∫ x, g.val x ∂η.mass)
    (∫ x, f.val x ∂γ.mass)
  have htri' := dist_triangle (∫ x, g.val x ∂η.mass) (∫ x, g.val x ∂γ.mass)
    (∫ x, f.val x ∂γ.mass)
  simp only [Real.dist_eq] at hηg htri htri' ⊢
  rw [abs_sub_comm (∫ x, g.val x ∂γ.mass) (∫ x, f.val x ∂γ.mass)] at htri'
  linarith

private theorem countTopology_continuous_integral_test (f : C_c(ℝ, ℝ)) :
    @Continuous Configuration ℝ countTopology inferInstance
      (fun γ => ∫ x, f x ∂γ.mass) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp f.hasCompactSupport.isBounded
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hs : Function.support f ⊆ testBox n := by
    intro x hx
    apply abs_le.mp
    have hnorm := hR x (subset_tsupport f hx)
    have habs : |x| ≤ R := by simpa only [Real.norm_eq_abs] using hnorm
    exact habs.trans hn.le
  let g : BoxTest n := ⟨f.toContinuousMap, hs⟩
  exact countTopology_continuous_integral_boxTest n g

private theorem countTopology_eq_vagueTopology :
    countTopology = (inferInstance : TopologicalSpace Configuration) := by
  apply le_antisymm
  · apply le_iInf
    intro f
    exact (countTopology_continuous_integral_test f).le_induced
  · have hc : @Continuous Configuration (CountTestIndex → ℝ)
        (inferInstance : TopologicalSpace Configuration) inferInstance countCoordinates := by
      apply continuous_pi
      intro i
      exact continuous_vagueTest (countTest i)
    exact hc.le_induced

/-- The vague topology is induced by a countable family of compact tests. -/
theorem vagueTopology_eq_induced_countCoordinates :
    (inferInstance : TopologicalSpace Configuration) =
      TopologicalSpace.induced countCoordinates inferInstance :=
  countTopology_eq_vagueTopology.symm

/-- The vague topology of locally finite configurations is second countable. -/
instance configuration_secondCountableTopology : SecondCountableTopology Configuration := by
  change @SecondCountableTopology Configuration (inferInstance : TopologicalSpace Configuration)
  rw [← countTopology_eq_vagueTopology]
  exact secondCountableTopology_induced Configuration (CountTestIndex → ℝ) countCoordinates

/-- The vague Borel sigma-field is exactly the evaluation sigma-field
pulled back from the Giry measurable space of measures. -/
theorem configuration_borel_eq_comap_mass :
    (inferInstance : MeasurableSpace Configuration) =
      MeasurableSpace.comap Configuration.mass inferInstance := by
  apply le_antisymm _ measurable_configuration_mass.comap_le
  have htest (f : C_c(ℝ, ℝ)) : @Measurable Configuration ℝ
      (.comap Configuration.mass inferInstance) inferInstance (vagueTest f) := by
    let : MeasurableSpace Configuration := .comap Configuration.mass inferInstance
    have hm : Measurable Configuration.mass := comap_measurable _
    have hi (ξ : Configuration) : Integrable f ξ.mass := by
      let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
      exact f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    change Measurable (fun ξ : Configuration => ∫ x, f x ∂ξ.mass)
    simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi _)]
    exact ((Measure.measurable_lintegral f.continuous.measurable.ennreal_ofReal).comp hm).ennreal_toReal.sub
      ((Measure.measurable_lintegral f.continuous.measurable.neg.ennreal_ofReal).comp hm).ennreal_toReal
  have hc : @Measurable Configuration (CountTestIndex → ℝ)
      (.comap Configuration.mass inferInstance) inferInstance countCoordinates := by
    let : MeasurableSpace Configuration := .comap Configuration.mass inferInstance
    exact measurable_pi_iff.mpr fun i => htest (countTest i)
  change @borel Configuration (inferInstance : TopologicalSpace Configuration) ≤ _
  rw [vagueTopology_eq_induced_countCoordinates, borel_comap,
    ← (BorelSpace.measurable_eq (α := CountTestIndex → ℝ))]
  exact hc.comap_le

/-- A map into configurations is measurable precisely when its underlying
measure-valued map is Giry-measurable. -/
theorem measurable_configuration_iff_mass {E : Type*} [MeasurableSpace E]
    {f : E → Configuration} : Measurable f ↔ Measurable (fun x => (f x).mass) := by
  constructor
  · exact fun hf => measurable_configuration_mass.comp hf
  · intro hf
    have h : @Measurable E Configuration _
        (.comap Configuration.mass inferInstance) f := measurable_comap_iff.mpr hf
    exact h.mono le_rfl configuration_borel_eq_comap_mass.le

/-- A configuration-valued map is measurable if and only if all its Borel-set counts are. -/
theorem measurable_configuration_iff_evaluations {E : Type*} [MeasurableSpace E]
    {f : E → Configuration} :
    Measurable f ↔ ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun x => (f x).mass A) :=
  measurable_configuration_iff_mass.trans Measure.measurable_measure

end
end InfiniteDyson
