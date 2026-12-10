module

public import InterlacingDiffusions.Analysis.ConfluentLocalMass
public import InterlacingDiffusions.Kernel.CoalescingDoobEntrance
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregor
public import Mathlib.MeasureTheory.Measure.DiracProba
import InterlacingDiffusions.Analysis.C12Cutoff
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic

/-! Product cutoffs on the ambient chamber control actual local mass of
the confluent extension on the strict interior carrier. -/

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal ProbabilityTheory BigOperators

namespace InterlacingDiffusions

/-- The single-point entrance is observed through neighborhoods in every
coordinate of the strict interior chamber. -/
def confluentAnchorEvent {n : ℕ} {I : Set ℝ} (U : Set ℝ) :
    Set (interiorStrictChamber I n) :=
  {y | ∀ i, y.val i ∈ U}

theorem measurableSet_confluentAnchorEvent {n : ℕ} {I U : Set ℝ} (hU : MeasurableSet U) :
    MeasurableSet (confluentAnchorEvent (n := n) (I := I) U) := by
  rw [confluentAnchorEvent,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    ((measurable_pi_apply i).comp measurable_subtype_coe) hU

theorem sigmaFinite_interiorChamberReferenceMeasure {n : ℕ} (μ : Measure ℝ)
    [SigmaFinite μ] {I : Set ℝ} (hI : IsOpen I) :
    SigmaFinite (interiorChamberReferenceMeasure (n := n) μ I) := by
  apply SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable
  rw [interiorChamberReferenceMeasure,
    map_comap_subtype_coe (isOpen_interiorStrictChamber hI n).measurableSet]
  infer_instance

private theorem ofReal_integral_le_lintegral_positive_part {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (f : A → ℝ) :
    ENNReal.ofReal (∫ y, f y ∂μ) ≤ ∫⁻ y, ENNReal.ofReal (f y) ∂μ := by
  by_cases hf : Integrable f μ
  · have hi : Integrable (fun y => max (f y) 0) μ := hf.pos_part
    have hle := integral_mono hf hi (fun y => le_max_left (f y) 0)
    apply (ENNReal.ofReal_le_ofReal hle).trans
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun y => le_max_right (f y) 0)]
    apply lintegral_mono
    intro y
    change ENNReal.ofReal (max (f y) 0) ≤ ENNReal.ofReal (f y)
    rcases le_total (f y) 0 with hy | hy
    · simp [max_eq_right hy,ENNReal.ofReal_eq_zero.mpr hy]
    · rw [max_eq_left hy]
  · rw [integral_undef hf,ENNReal.ofReal_zero]
    exact bot_le

/-- Cutting off all scalar coordinates inside the interval identifies
the ambient strict-chamber integral with its interior subtype integral. -/
private theorem integral_localizedConfluentDoobWeight_interior {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] {I : Set ℝ} (hI : IsOpen I)
    (p : ℝ → ℝ → ℝ) (h : Fin n → ℝ → ℝ) (χ : ℝ → ℝ) (hχ : support χ ⊆ I)
    (rate t x : ℝ) :
    (∫ y in strictChamber n, localizedConfluentDoobWeight p h χ rate t x y
      ∂Measure.pi (fun _ : Fin n => μ)) =
      ∫ y : interiorStrictChamber I n,
        localizedConfluentDoobWeight p h χ rate t x y.val ∂interiorChamberReferenceMeasure μ I := by
  let M := Measure.pi (fun _ : Fin n => μ)
  let J : Set (Fin n → ℝ) := univ.pi (fun _ : Fin n => I)
  let F := localizedConfluentDoobWeight p h χ rate t x
  have hMeas := (isOpen_interiorStrictChamber hI n).measurableSet
  have hF₀ : ∀ y ∈ strictChamber n \ interiorStrictChamber I n, F y = 0 := by
    intro y hy
    have hBad : ∃ i, y i ∉ I := by
      by_contra! hh
      exact hy.2 ⟨hy.1,hh⟩
    obtain ⟨i,hi⟩ := hBad
    have hz : χ (y i) = 0 := notMem_support.mp fun h => hi (hχ h)
    have hProd : (∏ j, χ (y j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
    simp only [F,localizedConfluentDoobWeight,hProd,zero_mul]
  have hsub : interiorStrictChamber I n ⊆ J :=
    fun y hy => fun i _ => hy.2 i
  have hPi : Measure.pi (fun _ : Fin n => μ.restrict I) = M.restrict J :=
    (Measure.restrict_pi_pi (μ := fun _ : Fin n => μ) (fun _ => I)).symm
  change (∫ y in strictChamber n, F y ∂M) =
    ∫ y : interiorStrictChamber I n, F y.val ∂interiorChamberReferenceMeasure μ I
  calc
    _ = ∫ y in interiorStrictChamber I n, F y ∂M :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_strictChamber n)
        (fun _ hy => hy.1) hF₀
    _ = ∫ y in interiorStrictChamber I n, F y ∂(Measure.pi fun _ : Fin n => μ.restrict I) := by
      rw [hPi,Measure.restrict_restrict hMeas,inter_eq_left.mpr hsub]
    _ = _ := (integral_subtype_comap hMeas F).symm

/-- The localized Andréief integral is bounded by the actual event mass
on the interior chamber. Nonnegative cutoff factors of size at most one
allow a pointwise comparison of positive parts without a separate sign premise. -/
theorem localizedConfluentDoobWeight_ofReal_integral_le_event_mass {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] {I U : Set ℝ} (hI : IsOpen I) (hU : MeasurableSet U)
    (hUI : U ⊆ I) (p : ℝ≥0 → ℝ → ℝ → ℝ) (h : Fin n → ℝ → ℝ)
    (χ : ℝ → ℝ) (hχ : support χ ⊆ U) (hχ₀ : ∀ z, 0 ≤ χ z) (hχ₁ : ∀ z, χ z ≤ 1)
    (rate x : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    ENNReal.ofReal (∫ y in strictChamber n, localizedConfluentDoobWeight (p t) h χ rate t x y
      ∂Measure.pi (fun _ : Fin n => μ)) ≤
      confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure μ I) p h rate x t
        (confluentAnchorEvent U) := by
  let A := interiorStrictChamber I n
  let μA := interiorChamberReferenceMeasure (n := n) μ I
  let F (y : A) := localizedConfluentDoobWeight (p t) h χ rate t x y.val
  let e : Set A := confluentAnchorEvent U
  have he : MeasurableSet e := measurableSet_confluentAnchorEvent hU
  let d := confluentDoobDeterminantDensity (I := I) p h rate x t
  rw [integral_localizedConfluentDoobWeight_interior μ hI _ h χ (hχ.trans hUI)]
  change ENNReal.ofReal (∫ y, F y ∂μA) ≤ (μA.withDensity d) e
  apply (ofReal_integral_le_lintegral_positive_part μA F).trans
  rw [withDensity_apply _ he,← lintegral_indicator he]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ e
  · rw [indicator_of_mem hy]
    let w := ∏ j, χ (y.val j)
    have hw₀ : 0 ≤ w := Finset.prod_nonneg (fun j _ => hχ₀ _)
    have hw₁ : w ≤ 1 := Finset.prod_le_one₀ (fun _ _ => hχ₀ _) (fun _ _ => hχ₁ _)
    simp only [F,localizedConfluentDoobWeight,d,confluentDoobDeterminantDensity,ite_eq_right ht.ne']
    rw [ENNReal.ofReal_mul hw₀]
    have hw : ENNReal.ofReal w ≤ 1 := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hw₁
    calc
      _ ≤ 1 * _ := mul_le_mul_left hw _
      _ = _ := one_mul _
  · change ¬ ∀ j, y.val j ∈ U at hy
    push Not at hy
    obtain ⟨i,hi⟩ := hy
    have hz : χ (y.val i) = 0 := notMem_support.mp fun h => hi (hχ h)
    have hProd : (∏ j, χ (y.val j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
    simp only [F,localizedConfluentDoobWeight,hProd,zero_mul,ENNReal.ofReal_zero,zero_le]

/-- Localized jet convergence gives both concentration on the chosen
product neighborhood and total mass tending to one. -/
theorem tendsto_confluentDoobDeterminant_local_and_total_mass_of_jet_limits {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ] {I U : Set ℝ}
    (hI : IsOpen I) (hU : MeasurableSet U) (hUI : U ⊆ I)
    (p : ℝ≥0 → ℝ → ℝ → ℝ) (h : Fin n → ℝ → ℝ) (χ : ℝ → ℝ)
    (hχ : support χ ⊆ U) (hχ₀ : ∀ z, 0 ≤ χ z) (hχ₁ : ∀ z, χ z ≤ 1)
    (rate x : ℝ) (hW : derivativeDeterminant h x ≠ 0)
    (hInt : ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, ∀ i j : Fin n, Integrable
      (fun y => (χ y * iteratedDeriv i.val (fun r => p t r y) x) * h j y) μ)
    (hJet : ∀ i j : Fin n, Tendsto (fun t : ℝ≥0 => ∫ y,
        (χ y * iteratedDeriv i.val (fun r => p t r y) x) * h j y ∂μ)
      (𝓝[Ioi 0] 0) (𝓝 (iteratedDeriv i.val (h j) x)))
    (hSub : ∀ t > 0, confluentDoobDeterminantMeasure
      (interiorChamberReferenceMeasure μ I) p h rate x t univ ≤ 1) :
    let ν := confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure μ I) p h rate x
    Tendsto (fun t => ν t (confluentAnchorEvent U)) (𝓝[Ioi 0] 0) (𝓝 1) ∧
      Tendsto (fun t => ν t univ) (𝓝[Ioi 0] 0) (𝓝 1) := by
  intro ν
  have hPos : ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, 0 < t := self_mem_nhdsWithin
  have hLocal := tendsto_event_mass_one_of_localizedConfluentDoobWeight μ p h χ rate x hW
    hInt hJet ν (confluentAnchorEvent U) hSub
    (hPos.mono fun _ ht => localizedConfluentDoobWeight_ofReal_integral_le_event_mass
      μ hI hU hUI p h χ hχ hχ₀ hχ₁ rate x ht)
  refine ⟨hLocal,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLocal tendsto_const_nhds
    (Eventually.of_forall fun _ => measure_mono (subset_univ _)) (hPos.mono fun _ ht => hSub _ ht)

/-- The scalar product neighborhoods suffice to express concentration near
the coincident configuration in the ambient vector space. -/
theorem tendsto_ambient_confluent_anchor_mass_of_product_neighborhoods {n : ℕ} {I : Set ℝ}
    (hI : IsOpen I) {x : ℝ} (hx : x ∈ I)
    (ν : ℝ≥0 → Measure (interiorStrictChamber I n))
    (hSub : ∀ t > 0, ν t univ ≤ 1)
    (hProd : ∀ U, IsOpen U → x ∈ U → U ⊆ I →
      Tendsto (fun t => ν t (confluentAnchorEvent U)) (𝓝[Ioi 0] 0) (𝓝 1)) :
    ∀ V ∈ 𝓝 (fun _ : Fin n => x),
      Tendsto (fun t => ν t {y | y.val ∈ V}) (𝓝[Ioi 0] 0) (𝓝 1) := by
  intro V hV
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hV
  let U := Metric.ball x ε ∩ I
  have hOpen : IsOpen U := Metric.isOpen_ball.inter hI
  have hxU : x ∈ U := ⟨Metric.mem_ball_self hε,hx⟩
  have hIncl : confluentAnchorEvent U ⊆ {y : interiorStrictChamber I n | y.val ∈ V} := by
    intro y hy
    apply hBall
    apply (dist_pi_lt_iff hε).2
    exact fun i => (hy i).1
  have hPos : ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, 0 < t := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hProd U hOpen hxU inter_subset_right) tendsto_const_nhds
    (Eventually.of_forall fun _ => measure_mono hIncl)
    (hPos.mono fun t ht => (measure_mono (subset_univ _)).trans (hSub t ht))

/-- Push the positive-time entrance laws to the ambient space and put unit
mass on the coincident configuration at time zero. -/
def ambientConfluentEntranceProbability {n : ℕ} {I : Set ℝ}
    (ν : ℝ≥0 → Measure (interiorStrictChamber I n)) (x : ℝ)
    (hν : ∀ t > 0, IsProbabilityMeasure (ν t)) (t : ℝ≥0) : ProbabilityMeasure (Fin n → ℝ) :=
  if ht : 0 < t then ProbabilityMeasure.map
    (⟨ν t,hν t ht⟩ : ProbabilityMeasure (interiorStrictChamber I n)) Subtype.val
  else diracProba (fun _ => x)

theorem ambientConfluentEntranceProbability_apply_pos {n : ℕ} {I : Set ℝ}
    (ν : ℝ≥0 → Measure (interiorStrictChamber I n)) (x : ℝ)
    (hν : ∀ t > 0, IsProbabilityMeasure (ν t)) {t : ℝ≥0} (ht : 0 < t)
    {V : Set (Fin n → ℝ)} (hV : MeasurableSet V) :
    (ambientConfluentEntranceProbability ν x hν t : Measure (Fin n → ℝ)) V =
      ν t {y | y.val ∈ V} := by
  rw [ambientConfluentEntranceProbability,dite_eq_left ht]
  exact ProbabilityMeasure.map_apply' _ measurable_subtype_coe.aemeasurable hV

/-- Neighborhood mass concentration implies weak convergence of the actual
ambient entrance probabilities to the coincident configuration. -/
theorem tendsto_ambientConfluentEntranceProbability_of_anchor_mass {n : ℕ} {I : Set ℝ}
    (ν : ℝ≥0 → Measure (interiorStrictChamber I n)) (x : ℝ)
    (hν : ∀ t > 0, IsProbabilityMeasure (ν t))
    (hAnchor : ∀ V ∈ 𝓝 (fun _ : Fin n => x),
      Tendsto (fun t => ν t {y | y.val ∈ V}) (𝓝[Ioi 0] 0) (𝓝 1)) :
    Tendsto (ambientConfluentEntranceProbability ν x hν) (𝓝[Ioi 0] 0)
      (𝓝 (diracProba (fun _ => x))) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro V hV
  by_cases hx : (fun _ : Fin n => x) ∈ V
  · rw [diracProba_toMeasure_apply_of_mem hx]
    have hPos : ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, 0 < t := self_mem_nhdsWithin
    have hEq := hPos.mono fun _ ht => (ambientConfluentEntranceProbability_apply_pos ν x hν ht
      hV.measurableSet).symm
    have hLim := (hAnchor V (hV.mem_nhds hx)).congr' hEq
    rw [hLim.liminf_eq]
  · rw [diracProba_toMeasure_apply' _ hV.measurableSet,indicator_of_notMem hx]
    exact bot_le

/-- The literal signed density is nonnegative almost everywhere whenever
the original strict Doob determinant rows are nonnegative. -/
theorem ae_confluentDoobDeterminant_real_nonneg_of_strict {n : ℕ} {I : Set ℝ}
    (μ : Measure (interiorStrictChamber I n))
    (hI : IsOpen I) {x : ℝ} (hx : x ∈ I)
    (p : ℝ → ℝ → ℝ) (h : Fin n → ℝ → ℝ) (rate t : ℝ)
    (hh : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    (hp : ∀ y ∈ I, ContDiffAt ℝ (n-1 : ℕ) (fun z => p z y) x)
    (hNonneg : ∀ u : interiorStrictChamber I n,
      ∀ᵐ y ∂μ, 0 ≤ doobDeterminantDensity p h t rate y.val u.val) :
    ∀ᵐ y ∂μ, 0 ≤ Real.exp (-rate*t) * evaluationDeterminant h y.val *
      (derivativeDeterminant (fun j r => p r (y.val j)) x / derivativeDeterminant h x) := by
  obtain ⟨u,hu⟩ := exists_interior_coalescing_sequence n hI hx
  filter_upwards [ae_all_iff.mpr fun j => hNonneg (u j)] with y hy
  have hLim := tendsto_doobDeterminantDensity_derivative (p := p) (t := t) (rate := rate)
    (y := y.val) hh hW (fun j => hp _ (y.property.2 j))
  exact ge_of_tendsto (hLim.comp hu) (Eventually.of_forall hy)

/-- Scalar compactly supported test jets, smoothness of the strict rows,
and the strict Markov semigroup give a probability entrance at coincidence.
The conclusion includes its ambient weak convergence at the initial time. -/
theorem confluentDoobDeterminant_entranceLaw_of_compact_test_jets {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ] {I : Set ℝ}
    (hI : IsOpen I) {x : ℝ} (hx : x ∈ I)
    (p : ℝ≥0 → ℝ → ℝ → ℝ) (h : Fin n → ℝ → ℝ) (rate : ℝ)
    {k : ℕ∞} (hk : ((n-1 : ℕ) : ℕ∞) ≤ k) (hh : ∀ j, ContDiffOn ℝ k (h j) I)
    (hW : derivativeDeterminant h x ≠ 0)
    (hp : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ (n-1 : ℕ) (fun z => p t z y) x) :
    let μA := interiorChamberReferenceMeasure μ I
    letI : SigmaFinite μA := sigmaFinite_interiorChamberReferenceMeasure μ hI
    let G := fun t => densityKernel μA (strictDoobDeterminantDensity (I := I) p h rate t)
    let ν := confluentDoobDeterminantMeasure μA p h rate x
    (∀ t, Measurable (uncurry (strictDoobDeterminantDensity (I := I) p h rate t))) →
    (∀ t > 0, IsMarkovKernel (G t)) →
    (∀ s t, 0 < s → 0 < t → G t ∘ₖ G s = G (s+t)) →
    (∀ (φ : ℝ → ℝ), ContDiff ℝ k φ → HasCompactSupport φ → tsupport φ ⊆ I →
      ∀ i : Fin n,
        (∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0,
          Integrable (fun y => iteratedDeriv i.val (fun r => p t r y) x * φ y) μ) ∧
        Tendsto (fun t : ℝ≥0 => ∫ y, iteratedDeriv i.val (fun r => p t r y) x * φ y ∂μ)
          (𝓝[Ioi 0] 0) (𝓝 (iteratedDeriv i.val φ x))) →
    ∃ hν : ∀ t > 0, IsProbabilityMeasure (ν t),
      IsKernelEntranceLaw G ν ∧
      Tendsto (ambientConfluentEntranceProbability ν x hν) (𝓝[Ioi 0] 0)
        (𝓝 (diracProba (fun _ => x))) := by
  intro μA G ν hg hMarkov hCK hTest
  let : SigmaFinite μA := sigmaFinite_interiorChamberReferenceMeasure μ hI
  have hhx (j : Fin n) : ContDiffAt ℝ (n-1 : ℕ) (h j) x :=
    ((hh j).contDiffAt (hI.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr hk)
  obtain ⟨hSub,hSubcons⟩ := confluentDoobDeterminant_subconsistent μA p h rate x hI hx hhx hW
    hp hg hMarkov hCK
  have hLocal (U : Set ℝ) (hU : IsOpen U) (hxU : x ∈ U) (hUI : U ⊆ I) :
      Tendsto (fun t => ν t (confluentAnchorEvent U)) (𝓝[Ioi 0] 0) (𝓝 1) ∧
      Tendsto (fun t => ν t univ) (𝓝[Ioi 0] 0) (𝓝 1) := by
    obtain ⟨χ,hχ,hχK,hχS,hχB,V,hV,hxV,_,hχV⟩ := Analysis.exists_smooth_compact_plateau
      (U := U) (K := {x}) hU isCompact_singleton (singleton_subset_iff.mpr hxU)
    have hχI := hχS.trans hUI
    have hφS (j : Fin n) : tsupport (fun y => χ y * h j y) ⊆ I :=
      tsupport_mul_subset_left.trans hχI
    have hφ (j : Fin n) : ContDiff ℝ k (fun y => χ y * h j y) := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ I
      · exact (hχ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.mul
          ((hh j).contDiffAt (hI.mem_nhds hy))
      · have hy' : y ∈ (tsupport χ)ᶜ := fun hY => hy (hχI hY)
        apply contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy'] with z hz
        have hzero : χ z = 0 := notMem_support.mp fun hs => hz (subset_tsupport χ hs)
        rw [hzero,zero_mul]
    have hTests (i j : Fin n) := hTest _ (hφ j) hχK.mul_right (hφS j) i
    have hInt : ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, ∀ i j : Fin n, Integrable
        (fun y => (χ y * iteratedDeriv i.val (fun r => p t r y) x) * h j y) μ := by
      apply eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      simpa only [mul_comm,mul_left_comm,mul_assoc] using (hTests i j).1
    have hJet (i j : Fin n) : Tendsto (fun t : ℝ≥0 => ∫ y,
          (χ y * iteratedDeriv i.val (fun r => p t r y) x) * h j y ∂μ)
        (𝓝[Ioi 0] 0) (𝓝 (iteratedDeriv i.val (h j) x)) := by
      have hEq : (fun y => χ y * h j y) =ᶠ[𝓝 x] h j := by
        filter_upwards [hV.mem_nhds (hxV (mem_singleton x))] with y hy
        rw [hχV hy,one_mul]
      have hLimit := (hTests i j).2
      rw [hEq.iteratedDeriv_eq i.val] at hLimit
      simpa only [mul_comm,mul_left_comm,mul_assoc] using hLimit
    exact tendsto_confluentDoobDeterminant_local_and_total_mass_of_jet_limits μ hI
      hU.measurableSet hUI p h χ ((subset_tsupport χ).trans hχS) (fun y => (hχB (mem_range_self y)).1)
      (fun y => (hχB (mem_range_self y)).2) rate x hW hInt hJet hSub
  obtain ⟨hν,hCons⟩ := kernelEntranceLaw_of_subconsistent_mass_at_zero G ν hMarkov hSub hSubcons
    (hLocal I hI hx Subset.rfl).2
  refine ⟨hν,hCons,tendsto_ambientConfluentEntranceProbability_of_anchor_mass ν x hν ?_⟩
  exact tendsto_ambient_confluent_anchor_mass_of_product_neighborhoods hI hx ν hSub
    (fun U hU hxU hUI => (hLocal U hU hxU hUI).1)

end InterlacingDiffusions
