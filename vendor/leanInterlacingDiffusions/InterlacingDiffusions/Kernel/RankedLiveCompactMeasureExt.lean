module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerRankedCompactEpsilon
public import InterlacingDiffusions.Kernel.TwoLevelKilledCarrier
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Compact tests supported in the physical interior determine the law
on the full live carrier, including the weak reflecting faces. -/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction CompactlySupported ENNReal

namespace InterlacingDiffusions

/-- Compact tests supported in an open set determine finite measures
carried by that set. -/
theorem measure_eq_of_integral_eq_on_compactlySupported_inside_open
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {U : Set X} (hU : IsOpen U) (hμ : ∀ᵐ x ∂μ, x ∈ U) (hν : ∀ᵐ x ∂ν, x ∈ U)
    (hTest : ∀ f : C_c(X, ℝ), tsupport f ⊆ U → (∫ x, f x ∂μ) = ∫ x, f x ∂ν) :
    μ = ν := by
  let _ : LocallyCompactSpace U := hU.locallyCompactSpace
  have hEq : μ.comap (Subtype.val : U → X) = ν.comap (Subtype.val : U → X) := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    let g : C_c(X, ℝ) :=
      ⟨⟨Subtype.val.extend f 0,
        HasCompactSupport.continuous_extend_zero hU f.continuous f.hasCompactSupport⟩,
        f.hasCompactSupport.extend_zero continuous_subtype_val⟩
    have hG : tsupport g ⊆ U :=
      (f.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val).trans
        (Subtype.coe_image_subset _ _)
    have he (x : U) : g x.val = f x :=
      congrFun (Function.extend_comp Subtype.val_injective f 0) x
    calc
      _ = ∫ x, g x ∂μ := by
        simp_rw [← he]
        rw [integral_subtype_comap hU.measurableSet, Measure.restrict_eq_self_of_ae_mem hμ]
      _ = ∫ x, g x ∂ν := hTest g hG
      _ = _ := by
        simp_rw [← he]
        rw [integral_subtype_comap hU.measurableSet, Measure.restrict_eq_self_of_ae_mem hν]
  have hMap := congrArg (Measure.map (Subtype.val : U → X)) hEq
  rw [map_comap_subtype_coe hU.measurableSet, map_comap_subtype_coe hU.measurableSet,
    Measure.restrict_eq_self_of_ae_mem hμ, Measure.restrict_eq_self_of_ae_mem hν] at hMap
  exact hMap

/-- The ranked physical compact tests determine finite live-carrier
measures, including measures carried by weak reflection faces. -/
theorem measure_eq_of_rankedLiveCompactTests {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {I : Set ℝ} (hI : IsOpen I)
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hw : IsClosed weak)
    (μ ν : Measure (interlacingLiveSet weak I I)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hTest : ∀ f : C_c((Fin m → ℝ), ℝ), tsupport f ⊆ scalarInteriorProduct I m →
      (∫ z, rankedLiveCompactFunction r f z ∂μ) = ∫ z, rankedLiveCompactFunction r f z ∂ν) :
    μ = ν := by
  let S := interlacingLiveSet weak I I
  let e := rankedTerminalPairEquiv r
  let i : S → Fin m → ℝ := fun w => e.symm w.val
  have hS := interlacingLiveSet_measurableSet hw hI.isLocallyClosed hI.isLocallyClosed
  have hEmb : MeasurableEmbedding i :=
    e.symm.measurableEmbedding.comp (MeasurableEmbedding.subtype_coe hS)
  have he (w : S) : i w = Sum.elim w.val.1 w.val.2 ∘ r := by
    simpa only [i, e, MeasurableEquiv.apply_symm_apply] using
      (rankedTerminalPairEquiv_regroup r (e.symm w.val)).symm
  have hSupp (w : S) : i w ∈ scalarInteriorProduct I m := by
    rw [he]
    intro j
    rcases h : r j with l | l
    · simpa only [Function.comp_apply, h, Sum.elim_inl] using w.property.2.2.1 l
    · simpa only [Function.comp_apply, h, Sum.elim_inr] using w.property.2.2.2 l
  apply hEmb.map_injective
  apply measure_eq_of_integral_eq_on_compactlySupported_inside_open
    (μ.map i) (ν.map i) (isOpen_scalarInteriorProduct hI m)
    (hEmb.ae_map_iff.mpr (ae_of_all μ hSupp)) (hEmb.ae_map_iff.mpr (ae_of_all ν hSupp))
  intro f hf
  rw [hEmb.integral_map, hEmb.integral_map]
  simpa only [he, rankedLiveCompactFunction_apply] using hTest f hf

/-- The full live-carrier reference measure maps to the exact
Lebesgue reference measure used for the literal block. -/
theorem map_interlacingLiveVolume_eq_terminalInterlacingVolume {nx ny : ℕ}
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hw : IsClosed weak)
    {I : Set ℝ} (hI : IsOpen I) :
    Measure.map (Subtype.val : interlacingLiveSet weak I I →
      (Fin nx → ℝ) × (Fin ny → ℝ)) (interlacingLiveVolume weak I I) =
      terminalInterlacingVolume weak I := by
  rw [interlacingLiveVolume, map_comap_subtype_coe
    (interlacingLiveSet_measurableSet hw hI.isLocallyClosed hI.isLocallyClosed)]
  rfl

/-- Literal densities commute with the full live-carrier
subtype map, without imposing global measurability outside the carrier. -/
theorem map_interlacingLiveVolume_withDensity_eq_terminalInterlacingVolume {nx ny : ℕ}
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hw : IsClosed weak)
    {I : Set ℝ} (hI : IsOpen I) (d : (Fin nx → ℝ) × (Fin ny → ℝ) → ℝ≥0∞) :
    Measure.map (Subtype.val : interlacingLiveSet weak I I →
      (Fin nx → ℝ) × (Fin ny → ℝ))
      ((interlacingLiveVolume weak I I).withDensity (fun w => d w.val)) =
      (terminalInterlacingVolume weak I).withDensity d := by
  let S := interlacingLiveSet weak I I
  let μ := interlacingLiveVolume weak I I
  have hS := interlacingLiveSet_measurableSet hw hI.isLocallyClosed hI.isLocallyClosed
  have hEmb := MeasurableEmbedding.subtype_coe hS
  ext T hT
  rw [Measure.map_apply hEmb.measurable hT, withDensity_apply _ (hEmb.measurable hT),
    withDensity_apply _ hT, ← map_interlacingLiveVolume_eq_terminalInterlacingVolume hw hI,
    hEmb.restrict_map, hEmb.lintegral_map]

set_option maxHeartbeats 500000 in
/-- A Borel row written using its actual nonnegative density gives
the same ranked test integral on the live subtype and on the paired chamber. -/
theorem integral_rankedLiveCompactFunction_withDensity_eq_terminal
    {nx ny m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny)
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hw : IsClosed weak)
    {I : Set ℝ} (hI : IsOpen I) (q : (Fin nx → ℝ) × (Fin ny → ℝ) → ℝ)
    (hq : Integrable q (terminalInterlacingVolume weak I))
    (hn : ∀ᵐ w ∂terminalInterlacingVolume weak I, 0 ≤ q w)
    (f : C_c((Fin m → ℝ), ℝ)) :
    (∫ w : interlacingLiveSet weak I I, rankedLiveCompactFunction r f w
      ∂(interlacingLiveVolume weak I I).withDensity (fun w => ENNReal.ofReal (q w.val))) =
      ∫ z, q z * f ((rankedTerminalPairEquiv r).symm z) ∂terminalInterlacingVolume weak I := by
  let S := interlacingLiveSet weak I I
  let μ := (interlacingLiveVolume weak I I).withDensity
    (fun w : S => ENNReal.ofReal (q w.val))
  let e := rankedTerminalPairEquiv r
  let g (w : (Fin nx → ℝ) × (Fin ny → ℝ)) := f (e.symm w)
  have hS := interlacingLiveSet_measurableSet hw hI.isLocallyClosed hI.isLocallyClosed
  have hEmb := MeasurableEmbedding.subtype_coe hS
  have he (w : S) : e.symm w.val = Sum.elim w.val.1 w.val.2 ∘ r := by
    simpa only [e, MeasurableEquiv.apply_symm_apply] using
      (rankedTerminalPairEquiv_regroup r (e.symm w.val)).symm
  calc
    _ = ∫ w : S, g w.val ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun w => by simp [g, he w]
    _ = ∫ w, g w ∂μ.map (Subtype.val : S → _) := (hEmb.integral_map g).symm
    _ = ∫ w, g w ∂(terminalInterlacingVolume weak I).withDensity (fun z => ENNReal.ofReal (q z)) := by
      rw [show μ.map (Subtype.val : S → _) =
        (terminalInterlacingVolume weak I).withDensity (fun z => ENNReal.ofReal (q z)) from
        map_interlacingLiveVolume_withDensity_eq_terminalInterlacingVolume hw hI
          (fun z => ENNReal.ofReal (q z))]
    _ = _ := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hq.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [hn] with w hw
      simp only [ENNReal.toReal_ofReal hw,smul_eq_mul,g,e]

/-- Actual ranked compact-test identities identify the live-carrier
law with the literal terminal density, retaining the reflecting faces. -/
theorem measure_eq_withDensity_of_liveRankedCompactTests {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny)
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hw : IsClosed weak)
    {I : Set ℝ} (hI : IsOpen I) (ν : Measure (interlacingLiveSet weak I I)) [IsFiniteMeasure ν]
    (q : (Fin nx → ℝ) × (Fin ny → ℝ) → ℝ)
    (hq : Integrable q (terminalInterlacingVolume weak I))
    (hn : ∀ᵐ z ∂terminalInterlacingVolume weak I, 0 ≤ q z)
    (hTest : ∀ f : C_c((Fin m → ℝ), ℝ), tsupport f ⊆ scalarInteriorProduct I m →
      (∫ z, rankedLiveCompactFunction r f z ∂ν) =
      ∫ z, q z * f ((rankedTerminalPairEquiv r).symm z) ∂terminalInterlacingVolume weak I) :
    ν = (interlacingLiveVolume weak I I).withDensity (fun w => ENNReal.ofReal (q w.val)) := by
  let S := interlacingLiveSet weak I I
  let μ := (interlacingLiveVolume weak I I).withDensity (fun w : S => ENNReal.ofReal (q w.val))
  have hMap : μ.map (Subtype.val : S → _) =
      (terminalInterlacingVolume weak I).withDensity (fun z => ENNReal.ofReal (q z)) :=
    map_interlacingLiveVolume_withDensity_eq_terminalInterlacingVolume hw hI (fun z => ENNReal.ofReal (q z))
  have hFinite : IsFiniteMeasure ((terminalInterlacingVolume weak I).withDensity
      (fun z => ENNReal.ofReal (q z))) := isFiniteMeasure_withDensity_ofReal hq.hasFiniteIntegral
  have hMapFinite : IsFiniteMeasure (μ.map (Subtype.val : S → _)) := hMap ▸ hFinite
  let _ : IsFiniteMeasure μ := (Measure.isFiniteMeasure_map_iff
    (measurable_subtype_coe.aemeasurable (μ := μ))).mp hMapFinite
  apply measure_eq_of_rankedLiveCompactTests r hI hw ν μ
  intro f hf
  rw [integral_rankedLiveCompactFunction_withDensity_eq_terminal r hw hI q hq hn f]
  exact hTest f hf

end InterlacingDiffusions
