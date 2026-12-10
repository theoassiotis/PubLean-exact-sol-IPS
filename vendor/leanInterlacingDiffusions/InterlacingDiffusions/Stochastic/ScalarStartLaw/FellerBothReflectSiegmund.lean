module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerMixedSiegmund
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerCompactComparison

/-! When the primal cannot reach either physical end, both real compact
reflections disappear in the limit. The dual retains both physical
absorbing endpoints and their possible atoms. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

/-- The exact interior Siegmund comparison when the primal never arrives
at either boundary and the dual uses its full absorbed law. -/
theorem lifetime_absorbed_siegmund_of_primal_nonarrival
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x y : I) (hX : ∀ᵐ ω ∂P, (F.interior x).lifetime ω = ⊤) (t : ℝ≥0) :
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
  choose U V hDual using fun n => exists_compact_reflected_absorbed_siegmund_of_regular hB ℱ hBa hind hnull R
    (hcM n) (hA n) (hluM n) (hC n) (hSeg n)
  let QX (n : ℕ) := U n ⟨x.val, Ioo_subset_Icc_self (hxM n)⟩
  let QY (n : ℕ) := V n ⟨y.val, hyM n⟩
  let X (n : ℕ) (ω : Ω) := ((QX n).path t ω : EReal)
  let Y (n : ℕ) (ω : Ω) := ((QY n).path t ω : EReal)
  have hXEvent := ae_all_iff.mpr (fun n => F.reflectedPath_eq_actual_compactAbsorbedObservation_before_clock
    R hc hnull x (hNX n) (hA n) (hC n) (hSeg n) (QX n) t)
  have hYEvent := ae_all_iff.mpr (fun n => G.absorbingPath_eq_actual_compactAbsorbedObservation
    R.dual y (hNY n) (QY n) t (htM n))
  have hClock : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, t ≤ K.clock n ω := by
    filter_upwards [hX,K.consistency_event] with ω hω hCons
    obtain ⟨j,hj⟩ := (K.clock_lt_lifetime_coverage ω t).mp (hω ▸ WithTop.coe_lt_top t)
    exact (eventually_ge_atTop j).mono fun n hn => (hj.le.trans (hCons j n hn).1)
  have hXLim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (K.absorbedPath t ω)) := by
    filter_upwards [K.compactAbsorbedObservation_tendsto R hnull t, hXEvent, hClock]
      with ω hLim hEq hEventually
    refine (hLim.comp hm).congr' ?_
    filter_upwards [hm.eventually hEventually] with n hCase
    exact congrArg Real.toEReal (hEq n hCase).symm
  have hYLim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (L.absorbedPath t ω)) := by
    filter_upwards [L.compactAbsorbedObservation_tendsto R.dual hnull t, hYEvent] with ω hLim hEq
    exact (hLim.comp hm).congr fun n => congrArg Real.toEReal (hEq n).symm
  have hXMeas (n : ℕ) : AEMeasurable ((QX n).path t) P :=
    (((QX n).path_adapted t).mono (ℱ.le t)).aemeasurable
  have hYMeas (n : ℕ) : AEMeasurable ((QY n).path t) P :=
    (((QY n).path_adapted t).mono (ℱ.le t)).aemeasurable
  have hCDFX := cdfMeasureReal_Iic_tendsto_of_aemeasurable
    (Y := X) (fun n => continuous_coe_real_ereal.measurable.comp_aemeasurable (hXMeas n))
    (K.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left) hXLim (y.val : EReal)
    (K.absorbedLaw_singleton_interior R hnull hPos y.property)
  have hCDFY := cdfMeasureReal_Ici_tendsto_of_aemeasurable
    (Y := Y) (fun n => continuous_coe_real_ereal.measurable.comp_aemeasurable (hYMeas n))
    (L.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left) hYLim (x.val : EReal)
    (L.absorbedLaw_singleton_interior R.dual hnull hPos x.property)
  have hEq (n : ℕ) : (Measure.map (X n) P).real (Iic (y.val : EReal)) =
      (Measure.map (Y n) P).real (Ici (x.val : EReal)) := by
    change (Measure.map (fun ω => ((QX n).path t ω : EReal)) P).real (Iic (y.val : EReal)) =
      (Measure.map (fun ω => ((QY n).path t ω : EReal)) P).real (Ici (x.val : EReal))
    rw [map_toEReal_real_Iic (hXMeas n), map_toEReal_real_Ici (hYMeas n)]
    exact hDual n ⟨x.val, hxM n⟩ ⟨y.val, hyM n⟩ t
  exact tendsto_nhds_unique (hCDFX.congr hEq) hCDFY

end InterlacingDiffusions.Stochastic.ScalarStartLaw
