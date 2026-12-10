module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerSiegmund
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerMixedLimit

/-! Passage from exact finite compact mixed Siegmund duality to actual
physical-level absorption on the two opposite attainable sides. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem map_toEReal_real_Iic {Y : Ω → ℝ} (hY : AEMeasurable Y P) (v : ℝ) :
    (Measure.map (fun ω => (Y ω : EReal)) P).real (Iic (v : EReal)) =
      (Measure.map Y P).real (Iic v) := by
  have hm : AEMeasurable (fun ω => (Y ω : EReal)) P :=
    continuous_coe_real_ereal.measurable.comp_aemeasurable hY
  rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hm measurableSet_Iic,
    Measure.map_apply_of_aemeasurable hY measurableSet_Iic]
  apply congrArg ENNReal.toReal
  apply congrArg P
  ext ω
  exact EReal.coe_le_coe_iff

theorem map_toEReal_real_Ici {Y : Ω → ℝ} (hY : AEMeasurable Y P) (v : ℝ) :
    (Measure.map (fun ω => (Y ω : EReal)) P).real (Ici (v : EReal)) =
      (Measure.map Y P).real (Ici v) := by
  have hm : AEMeasurable (fun ω => (Y ω : EReal)) P :=
    continuous_coe_real_ereal.measurable.comp_aemeasurable hY
  rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hm measurableSet_Ici,
    Measure.map_apply_of_aemeasurable hY measurableSet_Ici]
  apply congrArg ENNReal.toReal
  apply congrArg P
  ext ω
  exact EReal.coe_le_coe_iff

variable [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

private theorem full_absorbedPath_zero
    {d : ℝ → ℝ} (H : LifetimeScalarKernelFamily a d E hB ℱ hBa hind) (z : I) :
    (H.interior z).absorbedPath 0 = fun _ => (z.val : EReal) := by
  funext ω
  have h0 : ((0 : ℝ≥0) : WithTop ℝ≥0) < (H.interior z).lifetime ω := by
    simpa only [WithTop.coe_zero] using (H.interior z).lifetime_pos ω
  rw [ScalarInteriorFamily.absorbedPath, ite_eq_left h0, (H.interior z).path_initial]

/-- At time zero both actual interior absorbed paths are point masses at their starts. -/
theorem lifetime_absorbed_siegmund_zero
    {d : ℝ → ℝ} (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a d E hB ℱ hBa hind) (x y : I) :
    ((F.interior x).absorbedLaw 0).real (Iic (y.val : EReal)) =
      ((G.interior y).absorbedLaw 0).real (Ici (x.val : EReal)) := by
  rw [ScalarInteriorFamily.absorbedLaw, ScalarInteriorFamily.absorbedLaw,
    full_absorbedPath_zero F x, full_absorbedPath_zero G y, Measure.map_const, Measure.map_const,
    measure_univ, one_smul, one_smul, measureReal_def, measureReal_def,
    Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases hxy : (x.val : EReal) ≤ y.val
  · rw [indicator_of_mem (show (x.val : EReal) ∈ Iic (y.val : EReal) from hxy),
      indicator_of_mem (show (y.val : EReal) ∈ Ici (x.val : EReal) from hxy)]
    rfl
  · rw [indicator_of_notMem (show (x.val : EReal) ∉ Iic (y.val : EReal) from hxy),
      indicator_of_notMem (show (y.val : EReal) ∉ Ici (x.val : EReal) from hxy)]

/-- True compact mixed laws converge to the full physical absorbed laws
at opposing inaccessible endpoints. This preserves the possible mass at
the primal upper and dual lower physical endpoints. -/
theorem lifetime_absorbed_siegmund_of_lower_upper_nonarrival
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x y : I)
    (hX : P {ω | ∃ L : ℝ≥0, (F.interior x).lifetime ω = (L : WithTop ℝ≥0) ∧
      (F.interior x).endpoint ω < (x.val : EReal)} = 0)
    (hY : P {ω | ∃ L : ℝ≥0, (G.interior y).lifetime ω = (L : WithTop ℝ≥0) ∧
      (y.val : EReal) < (G.interior y).endpoint ω} = 0)
    (t : ℝ≥0) :
    ((F.interior x).absorbedLaw t).real (Iic (y.val : EReal)) =
      ((G.interior y).absorbedLaw t).real (Ici (x.val : EReal)) := by
  by_cases ht : t = 0
  · subst t
    exact lifetime_absorbed_siegmund_zero F G x y
  have hPos := pos_iff_ne_zero.mpr ht
  let K := F.interior x
  let L := G.interior y
  obtain ⟨J,hJ⟩ := scalarInteriorHorizon_covers t
  let N := max (max (startingStage E x) (startingStage E y)) J
  let m (n : ℕ) := n + N
  have hm : Tendsto m atTop atTop := (tendsto_add_atTop_iff_nat N).mpr tendsto_id
  have hN (n : ℕ) : N ≤ m n := Nat.le_add_left N n
  have hNX (n : ℕ) : startingStage E x ≤ m n :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (hN n))
  have hNY (n : ℕ) : startingStage E y ≤ m n :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (hN n))
  have htM (n : ℕ) : t ≤ scalarInteriorHorizon (m n) :=
    hJ.le.trans (scalarInteriorHorizon_monotone ((le_max_right _ _).trans (hN n)))
  have hxM (n : ℕ) : x.val ∈ Ioo (E.lower (m n)) (E.upper (m n)) :=
    stage_inside (hNX n) (mem_startingStage E x)
  have hyM (n : ℕ) : y.val ∈ Ioo (E.lower (m n)) (E.upper (m n)) :=
    stage_inside (hNY n) (mem_startingStage E y)
  choose A C hA hC hSeg using fun n => E.outer_margin R.isOpen R.ordConnected (m n)
  have hcM (n : ℕ) : c ∈ Ioo (A n) (C n) :=
    ⟨(hA n).trans (E.lower_initial (m n)), (E.upper_initial (m n)).trans (hC n)⟩
  have hluM (n : ℕ) : E.lower (m n) < E.upper (m n) :=
    (E.lower_initial (m n)).trans (E.upper_initial (m n))
  choose U V hDual using fun n => exists_compact_mixed_siegmund_of_regular hB ℱ hBa hind hnull R
    (hcM n) (hA n) (hluM n) (hC n) (hSeg n)
  let QX (n : ℕ) := U n ⟨x.val, Ioo_subset_Icc_self (hxM n)⟩
  let QY (n : ℕ) := V n ⟨y.val, Ioo_subset_Icc_self (hyM n)⟩
  let X (n : ℕ) (ω : Ω) := ((QX n).mixedPath true t ω : EReal)
  let Y (n : ℕ) (ω : Ω) := ((QY n).mixedPath false t ω : EReal)
  have hXEvent := ae_all_iff.mpr (fun n => F.mixedPath_eq_actual_compactAbsorbedObservation
    R hc hnull x (hNX n) (hA n) (hC n) (hSeg n) (QX n) true t (htM n))
  have hYEvent := ae_all_iff.mpr (fun n => G.mixedPath_eq_actual_compactAbsorbedObservation
    R.dual hc hnull y (hNY n) (hA n) (hC n) (hSeg n) (QY n) false t (htM n))
  have hXLim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (K.absorbedPath t ω)) := by
    filter_upwards [K.compactAbsorbedObservation_tendsto R hnull t, hXEvent,
      K.eventually_before_clock_or_upper_exit_of_lower_nonarrival R hnull hX t] with ω hLim hEq hEventually
    refine (hLim.comp hm).congr' ?_
    filter_upwards [hm.eventually hEventually] with n hCase
    exact congrArg Real.toEReal (hEq n (by
      simpa only [exhaustionAtStart, max_eq_left (hNX n), ite_true] using hCase)).symm
  have hYLim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (L.absorbedPath t ω)) := by
    filter_upwards [L.compactAbsorbedObservation_tendsto R.dual hnull t, hYEvent,
      L.eventually_before_clock_or_lower_exit_of_upper_nonarrival R.dual hnull hY t] with ω hLim hEq hEventually
    refine (hLim.comp hm).congr' ?_
    filter_upwards [hm.eventually hEventually] with n hCase
    exact congrArg Real.toEReal (hEq n (by
      simpa only [exhaustionAtStart, max_eq_left (hNY n), Bool.false_eq_true, ite_false] using hCase)).symm
  have hmixed {d : ℝ → ℝ} (R₀ : ScalarDiffusionRegularOn a d I) (n : ℕ) {z : ℝ}
      (Q : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a d I
        (A n) (E.lower (m n)) z (E.upper (m n)) (C n) c) (reflectLower : Bool) :
        AEMeasurable (Q.mixedPath reflectLower t) P := by
    have hWall := E.inside (m n)
    have hs := R₀.scalePrimitive_strictMonoOn hc (by norm_num : (0 : ℝ) < 1)
      (hWall ⟨le_rfl, (hluM n).le⟩) (hWall ⟨(hluM n).le, le_rfl⟩) (hluM n)
    obtain ⟨Z,hZm,hZ⟩ := Q.exists_mixedPath_measurable_version hs reflectLower
    exact (hZm t).aemeasurable.congr (hZ.mono fun _ he => he t)
  have hXMeas (n : ℕ) : AEMeasurable (X n) P :=
    continuous_coe_real_ereal.measurable.comp_aemeasurable (hmixed R n (QX n) true)
  have hYMeas (n : ℕ) : AEMeasurable (Y n) P :=
    continuous_coe_real_ereal.measurable.comp_aemeasurable (hmixed R.dual n (QY n) false)
  have hCDFX := cdfMeasureReal_Iic_tendsto_of_aemeasurable hXMeas
    (K.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left) hXLim (y.val : EReal)
    (K.absorbedLaw_singleton_interior R hnull hPos y.property)
  have hCDFY := cdfMeasureReal_Ici_tendsto_of_aemeasurable hYMeas
    (L.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left) hYLim (x.val : EReal)
    (L.absorbedLaw_singleton_interior R.dual hnull hPos x.property)
  have hEq (n : ℕ) : (Measure.map (X n) P).real (Iic (y.val : EReal)) =
      (Measure.map (Y n) P).real (Ici (x.val : EReal)) := by
    change (Measure.map (fun ω => ((QX n).mixedPath true t ω : EReal)) P).real (Iic (y.val : EReal)) =
      (Measure.map (fun ω => ((QY n).mixedPath false t ω : EReal)) P).real (Ici (x.val : EReal))
    rw [map_toEReal_real_Iic (hmixed R n (QX n) true),
      map_toEReal_real_Ici (hmixed R.dual n (QY n) false)]
    exact hDual n ⟨x.val, hxM n⟩ ⟨y.val, hyM n⟩ t
  exact tendsto_nhds_unique (hCDFX.congr hEq) hCDFY

/-- Appendix 6 supplies exactly the two inaccessible sides for the
natural/entrance lower and natural/exit upper primal configuration. -/
theorem lifetime_absorbed_siegmund_of_lowerSigma_upperN_eq_top
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {k q : ℝ} (hk : 0 < k) (hq : q ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k q = ⊤)
    (hUpper : scalarFellerUpperN a b I c k q = ⊤)
    (x y : I) (t : ℝ≥0) :
    ((F.interior x).absorbedLaw t).real (Iic (y.val : EReal)) =
      ((G.interior y).absorbedLaw t).real (Ici (x.val : EReal)) :=
  lifetime_absorbed_siegmund_of_lower_upper_nonarrival F G R hc hnull x y
    ((F.interior x).lower_endpoint_measure_zero_of_fellerSigma_eq_top hnull R hc hk hq hLower)
    ((G.interior y).upper_endpoint_measure_zero_of_fellerSigma_eq_top hnull R.dual hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) hq
      ((R.dual_fellerUpperSigma_eq_upperN hc hk hq).trans hUpper)) t

end InterlacingDiffusions.Stochastic.ScalarStartLaw
