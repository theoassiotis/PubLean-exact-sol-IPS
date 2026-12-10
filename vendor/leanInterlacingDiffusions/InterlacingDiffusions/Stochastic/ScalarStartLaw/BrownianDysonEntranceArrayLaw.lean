module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonEntrancePositions
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayClosedMap
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGibbsEntranceConvergence

/-! The fixed-time Gibbs law of the continuous coincident-start Brownian array.
The law is obtained from the verified strict-start arrays on the common basis. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open InterlacingDiffusions.Multilevel InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence

open ContinuousPathHorizon

local notation "GRow" => GTInteriorRow (univ : Set ℝ)

/-- Transport the upper coordinate of a joint Gibbs law through the
measurable equivalence of two descriptions of the top chamber. -/
private theorem compProd_map_top {A A' B : Type*} [MeasurableSpace A] [MeasurableSpace A']
    [MeasurableSpace B] (μ : Measure A) [IsFiniteMeasure μ] (κ : Kernel A B)
    [IsMarkovKernel κ] (e : A ≃ᵐ A') :
    (μ ⊗ₘ κ).map (fun x => (e x.1, x.2)) =
      μ.map e ⊗ₘ κ.comap e.symm e.symm.measurable := by
  have hm : Measurable (fun x : A × B => (e x.1, x.2)) :=
    (e.measurable.comp measurable_fst).prodMk measurable_snd
  ext S hS
  rw [Measure.map_apply hm hS, Measure.compProd_apply (hm hS), Measure.compProd_apply hS]
  rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hS) e.measurable]
  apply lintegral_congr fun x => ?_
  rw [Kernel.comap_apply, e.symm_apply_apply]
  rfl

/-- The top state uses the analytic strict chamber and the lower states
use the physical carriers of the Gibbs links. -/
abbrev GibbsValues (N : ℕ) := StrictY (N+1) × LowerRows GRow N

/-- The ordinary nested lower-row Gibbs law with the top chamber identified
by the full-line measurable equivalence. -/
def gibbsLink (N : ℕ) : Kernel (StrictY (N+1)) (LowerRows GRow N) :=
  let e := fullLineBrownianChamberEquiv (N+1)
  (lowerRowsLink brownianGTLink N).comap e.symm e.symm.measurable

instance gibbsLink_markov (N : ℕ) : IsMarkovKernel (gibbsLink N) := by
  unfold gibbsLink
  infer_instance

/-- Numerical positions of every row through (N+1) on the closed carrier. -/
abbrev Positions (N : ℕ) := ∀ j : Fin (N+1), Fin (j.val+1) → ℝ

/-- Read all physical positions from the actual strict Gibbs value. -/
def gibbsPositions {N : ℕ} (p : GibbsValues N) : Positions N :=
  fun j => (restrictRowArray j.val N (Nat.le_of_lt_succ j.isLt)
    ((fullLineBrownianChamberEquiv (N+1)).symm p.1, p.2)).1.val

theorem measurable_gibbsPositions (N : ℕ) : Measurable (gibbsPositions (N := N)) := by
  apply measurable_pi_iff.mpr
  intro j
  exact measurable_subtype_coe.comp (measurable_fst.comp
    ((measurable_restrictRowArray j.val N (Nat.le_of_lt_succ j.isLt)).comp
      (((fullLineBrownianChamberEquiv (N+1)).symm.measurable.comp measurable_fst).prodMk
        measurable_snd)))

private theorem restrictRowArray_read {Ω : Type*} (X : ∀ n, ℝ≥0 → Ω → GRow n)
    (t : ℝ≥0) (ω : Ω) (n N : ℕ) (hn : n ≤ N) :
    (restrictRowArray n N hn (X N t ω, lowerRowsAt X t N ω)).1 = X n t ω := by
  induction N with
  | zero =>
    have he : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    rfl
  | succ N ih =>
    by_cases he : n = N+1
    · subst n
      simp [restrictRowArray]
    · have hle : n ≤ N := Nat.le_of_lt_succ (lt_of_le_of_ne hn he)
      simpa only [restrictRowArray, dif_pos hle, lowerRowsAt] using ih hle

/-- The actual continuous array of positions started at the common point. -/
def positions (N : ℕ) (c : ℝ) (t : ℝ≥0) (ω : Sample N c) : Positions N :=
  fun j => coincidentRow N c j.val t ω.2

attribute [local instance] constructedBrownianDriverMeasure_probability in
theorem driverProjection_measurePreserving (N : ℕ) (c : ℝ) :
    MeasurePreserving (fun ω : Sample N c => ω.2) (measure N c)
      (constructedBrownianDriverMeasure (BrownianGTDriverIndex N)) :=
  (measurePreserving_snd (μ := initialMeasure N c)).comp
    (completion_toRaw_measurePreserving _)

theorem measurable_positions (N : ℕ) (c : ℝ) (t : ℝ≥0) :
    Measurable (positions N c t) :=
  measurable_pi_iff.mpr fun j => (measurable_coincidentRow N c j.val t).comp
    (driverProjection_measurePreserving N c).measurable

theorem continuous_positions (N : ℕ) (c : ℝ) (ω : Sample N c) :
    Continuous (fun t => positions N c t ω) :=
  continuous_pi fun j => continuous_coincidentRow N c j.val ω.2


private def analyticTop (N : ℕ) (c : ℝ) (k : ℕ) : StrictY (N+1) :=
  fullLineBrownianChamberEquiv (N+1) (top N c k)

private theorem tendsto_analyticTop (N : ℕ) (c : ℝ) :
    Tendsto (fun k => (analyticTop N c k).val) atTop (𝓝 (fun _ => c)) :=
  tendsto_top N c

set_option maxHeartbeats 1600000 in
private theorem exists_strictGibbsObservation (N : ℕ) (c : ℝ) (k : ℕ) (t : PositiveBrownianTime) :
    ∃ Y : BrownianGTCanonicalSample (startLaw N c k) → GibbsValues N,
      HasLaw Y (gaussianDyson (N+1) t.val (analyticTop N c k) ⊗ₘ gibbsLink N)
        (brownianGTCanonicalMeasure (startLaw N c k)) ∧
      ∀ᵐ p ∂brownianGTCanonicalMeasure (startLaw N c k), ∀ j : Fin (N+1),
        gibbsPositions (Y p) j =
          fun i => closedGTMap (strictInputs (startLaw N c k) c p) j.val i t.val := by
  let ν := startLaw N c k
  obtain ⟨G⟩ := exists_brownianGTCanonicalArray ν
  let e := fullLineBrownianChamberEquiv (N+1)
  let X := gtObserve brownianGTPoint G.ref.raw
  have hXm (n u) : Measurable (X n u) :=
    (gtObserve_stronglyMeasurable isOpen_univ brownianGTPoint
      (fun j v => (((G.ref j).adapted v).mono ((brownianGTCanonicalFiltration ν).le v)).measurable)
      n u).measurable
  let Z (p : BrownianGTCanonicalSample ν) := (X N t.val p, lowerRowsAt X t.val N p)
  have hZm : Measurable Z :=
    (hXm N t.val).prodMk (measurable_lowerRowsAt X hXm t.val N)
  let read (p : GRow N × LowerRows GRow N) : GibbsValues N := (e p.1, p.2)
  have hr : Measurable read := (e.measurable.comp measurable_fst).prodMk measurable_snd
  let Y : BrownianGTCanonicalSample ν → GibbsValues N := read ∘ Z
  have hY : Measurable Y := hr.comp hZm
  refine ⟨Y, ⟨hY.aemeasurable, ?_⟩, ?_⟩
  · change (brownianGTCanonicalMeasure ν).map (read ∘ Z) = _
    rw [← Measure.map_map hr hZm]
    have hZ := G.law.2.2.2.1 t.val
    change (brownianGTCanonicalMeasure ν).map Z =
      (((brownianGTTransitions N).kernel 0 t.val) ∘ₘ ν) ⊗ₘ lowerRowsLink brownianGTLink N at hZ
    rw [hZ, compProd_map_top]
    change (((brownianGTTransitions N).kernel 0 t.val) ∘ₘ
        Measure.dirac (top N c k)).map e ⊗ₘ gibbsLink N = _
    rw [Measure.dirac_bind (Kernel.measurable _), brownianGTTransitions_kernel, tsub_zero]
    rfl
  · have hread : ∀ᵐ p ∂brownianGTCanonicalMeasure ν, ∀ j : Fin (N+1),
        (X j.val t.val p).val = G.ref.raw j.val t.val p :=
      ae_all_iff.mpr fun j => G.law.2.1 j.val (Nat.le_of_lt_succ j.isLt) t.val
    filter_upwards [hread, G.ae_eq_closedGTMap (strictInputs ν c) (strictInputs_ae ν c)]
      with p hp he j
    have hpos : gibbsPositions (Y p) j = (X j.val t.val p).val := by
      unfold Y gibbsPositions read
      dsimp only [Function.comp_apply]
      rw [e.symm_apply_apply, restrictRowArray_read]
    rw [hpos, hp j]
    funext i
    exact he j.val (Nat.le_of_lt_succ j.isLt) t.val i

/-- At each positive time the same continuous coincident-start array has the
actual Brownian entrance Gibbs law for every level through (N+1). -/
theorem positions_entranceLaw (N : ℕ) (c : ℝ) (t : PositiveBrownianTime) :
    HasLaw (positions N c t.val)
      ((translatedBrownianEntranceMeasure (N+1) c t ⊗ₘ gibbsLink N).map gibbsPositions)
      (measure N c) := by
  choose Y hY using fun k => exists_strictGibbsObservation N c k t
  let Z (k : ℕ) (ω : Sample N c) := Y k (approximation N c k ω)
  refine hasLaw_brownianGibbsEntrance_of_approximation (measure N c) c t
    (analyticTop N c) (tendsto_analyticTop N c) (gibbsLink N) gibbsPositions
    (measurable_gibbsPositions N) (positions N c t.val) (measurable_positions N c t.val) Z
    (fun k =>
      let hp := measurePreserving_approximation N c k
      (hY k).1.comp ⟨hp.measurable.aemeasurable, hp.map_eq⟩) ?_
  have he : ∀ᵐ ω ∂measure N c, ∀ k j,
      gibbsPositions (Z k ω) j =
        fun i => closedGTMap (strictInputs (startLaw N c k) c (approximation N c k ω))
          j.val i t.val :=
    ae_all_iff.mpr fun k => (measurePreserving_approximation N c k).quasiMeasurePreserving.ae (hY k).2
  filter_upwards [he, ae_tendsto_strictPositions N c] with ω hω hlim
  apply tendsto_pi_nhds.mpr
  intro j
  simpa only [hω, positions] using hlim j.val (Nat.le_of_lt_succ j.isLt) t.val


/-- Observe the (n)-th row on its strict carrier, using a fixed readout off
that carrier and above the selected top row. -/
def observePositions (N : ℕ) (x : Positions N) (n : ℕ) : GRow n :=
  if h : n ≤ N then observationIn (brownianGTPoint n) id (x ⟨n, Nat.lt_succ_of_le h⟩)
  else brownianGTPoint n

theorem measurable_observePositions (N n : ℕ) :
    Measurable (fun x => observePositions N x n) := by
  unfold observePositions
  split
  · exact (measurable_observationIn
      (isOpen_interiorStrictChamber isOpen_univ (n+1)).measurableSet
      (brownianGTPoint n) measurable_id).comp (measurable_pi_apply _)
  · exact measurable_const

/-- Assemble the typed array from the ordinary simultaneous coordinate observations. -/
def readArray (N : ℕ) (x : Positions N) : BrownianGTInitialArray N :=
  (observePositions N x N, lowerRowsAt (fun n _ x => observePositions N x n) 0 N x)

theorem measurable_readArray (N : ℕ) : Measurable (readArray N) :=
  (measurable_observePositions N N).prodMk
    (measurable_lowerRowsAt _ (fun n _ => measurable_observePositions N n) 0 N)

theorem readArray_gibbsPositions {N : ℕ} (p : GibbsValues N) :
    readArray N (gibbsPositions p) =
      ((fullLineBrownianChamberEquiv (N+1)).symm p.1, p.2) := by
  let q : BrownianGTInitialArray N := ((fullLineBrownianChamberEquiv (N+1)).symm p.1, p.2)
  have he (n : ℕ) : observePositions N (gibbsPositions p) n =
      brownianGTInitialRow N n q := by
    by_cases hn : n ≤ N
    · rw [observePositions, dite_eq_left hn, brownianGTInitialRow, dite_eq_left hn]
      apply Subtype.ext
      exact observationIn_coe_of_mem _ id _
        (restrictRowArray n N hn q).1.property
    · simp only [observePositions, brownianGTInitialRow, dite_eq_right hn]
  have hLow (k : ℕ) :
      lowerRowsAt (fun n _ x => observePositions N x n) 0 k (gibbsPositions p) =
        lowerRowsAt (fun n _ x => brownianGTInitialRow N n x) 0 k q := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [lowerRowsAt, he, ih]
  unfold readArray
  rw [he, hLow]
  exact brownianGTInitialRow_readout N q

/-- The positive-time array, observed on the strict Gelfand–Tsetlin carriers,
has the literal Gibbs law needed for a deterministic-time restart. -/
theorem readArray_entranceLaw (N : ℕ) (c : ℝ) (t : PositiveBrownianTime) :
    HasLaw (readArray N ∘ positions N c t.val)
      (((translatedBrownianEntranceMeasure (N+1) c t).map
        (fullLineBrownianChamberEquiv (N+1)).symm) ⊗ₘ lowerRowsLink brownianGTLink N)
      (measure N c) := by
  let e := fullLineBrownianChamberEquiv (N+1)
  let ν := translatedBrownianEntranceMeasure (N+1) c t
  refine ⟨((measurable_readArray N).comp (measurable_positions N c t.val)).aemeasurable, ?_⟩
  rw [← Measure.map_map (measurable_readArray N) (measurable_positions N c t.val),
    (positions_entranceLaw N c t).map_eq,
    Measure.map_map (measurable_readArray N) (measurable_gibbsPositions N)]
  have he : (readArray N ∘ gibbsPositions) = fun p : GibbsValues N => (e.symm p.1, p.2) :=
    funext readArray_gibbsPositions
  rw [he, compProd_map_top]
  congr 1


/-- The array on the original finite-driver basis. -/
def driverPositions (N : ℕ) (c : ℝ) (t : ℝ≥0)
    (p : ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)) : Positions N :=
  fun j => coincidentRow N c j.val t p

theorem measurable_driverPositions (N : ℕ) (c : ℝ) (t : ℝ≥0) :
    Measurable (driverPositions N c t) :=
  measurable_pi_iff.mpr fun j => measurable_coincidentRow N c j.val t

theorem driverPositions_entranceLaw (N : ℕ) (c : ℝ) (t : PositiveBrownianTime) :
    HasLaw (driverPositions N c t.val)
      ((translatedBrownianEntranceMeasure (N+1) c t ⊗ₘ gibbsLink N).map gibbsPositions)
      (constructedBrownianDriverMeasure (BrownianGTDriverIndex N)) := by
  have hp := driverProjection_measurePreserving N c
  have hm := measurable_driverPositions N c t.val
  have hl := (positions_entranceLaw N c t).map_eq
  change (measure N c).map (driverPositions N c t.val ∘ fun ω => ω.2) = _ at hl
  rw [← Measure.map_map hm hp.measurable, hp.map_eq] at hl
  exact ⟨hm.aemeasurable, hl⟩

theorem readArray_entranceLaw_driver (N : ℕ) (c : ℝ) (t : PositiveBrownianTime) :
    HasLaw (readArray N ∘ driverPositions N c t.val)
      (((translatedBrownianEntranceMeasure (N+1) c t).map
        (fullLineBrownianChamberEquiv (N+1)).symm) ⊗ₘ lowerRowsLink brownianGTLink N)
      (constructedBrownianDriverMeasure (BrownianGTDriverIndex N)) := by
  have hp := driverProjection_measurePreserving N c
  have hm := (measurable_readArray N).comp (measurable_driverPositions N c t.val)
  have hl := (readArray_entranceLaw N c t).map_eq
  change (measure N c).map ((readArray N ∘ driverPositions N c t.val) ∘ fun ω => ω.2) = _ at hl
  rw [← Measure.map_map hm hp.measurable, hp.map_eq] at hl
  exact ⟨hm.aemeasurable, hl⟩


theorem driverPositions_initial (N : ℕ) (c : ℝ)
    (p : ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)) :
    driverPositions N c 0 p = fun _ _ => c :=
  funext fun j => coincidentRow_zero N c j.val p

theorem driverPositions_continuous (N : ℕ) (c : ℝ)
    (p : ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)) :
    Continuous (fun t => driverPositions N c t p) :=
  continuous_pi fun j => continuous_coincidentRow N c j.val p

/-- All rows of the physical array lie in their strict chambers at every
positive deterministic observation time. -/
theorem driverPositions_strict_ae (N : ℕ) (c : ℝ) (t : PositiveBrownianTime) :
    ∀ᵐ p ∂constructedBrownianDriverMeasure (BrownianGTDriverIndex N),
      ∀ j : Fin (N+1), driverPositions N c t.val p j ∈
        (interiorStrictChamber univ (j.val+1) : Set _) := by
  let S : Set (Positions N) := ⋂ j : Fin (N+1), ((fun x : Positions N => x j) ⁻¹'
    (interiorStrictChamber univ (j.val+1)))
  have hmem (x : Positions N) : x ∈ S ↔
      ∀ j, x j ∈ (interiorStrictChamber univ (j.val+1) : Set _) := by
    simp only [S, mem_iInter, mem_preimage]
  have hS : MeasurableSet S := MeasurableSet.iInter fun j =>
    (isOpen_interiorStrictChamber isOpen_univ (j.val+1)).measurableSet.preimage
      (measurable_pi_apply j)
  have h₁ : ∀ᵐ x ∂((translatedBrownianEntranceMeasure (N+1) c t ⊗ₘ gibbsLink N).map
      gibbsPositions), x ∈ S :=
    (ae_map_iff (measurable_gibbsPositions N).aemeasurable hS).mpr
      (Eventually.of_forall fun v => (hmem _).mpr fun j => by
        unfold gibbsPositions
        exact (restrictRowArray (Row := GRow) j.val N (Nat.le_of_lt_succ j.isLt)
          ((fullLineBrownianChamberEquiv (N+1)).symm v.1, v.2)).1.property)
  rw [← (driverPositions_entranceLaw N c t).map_eq] at h₁
  exact ((ae_map_iff (measurable_driverPositions N c t.val).aemeasurable hS).mp h₁).mono
    fun p hp => (hmem _).mp hp

theorem observePositions_val_driver_ae (N : ℕ) (c : ℝ) (t : PositiveBrownianTime) :
    ∀ᵐ p ∂constructedBrownianDriverMeasure (BrownianGTDriverIndex N), ∀ n ≤ N,
      (observePositions N (driverPositions N c t.val p) n).val =
        coincidentRow N c n t.val p := by
  filter_upwards [driverPositions_strict_ae N c t] with p hp n hn
  rw [observePositions, dite_eq_left hn]
  exact observationIn_coe_of_mem _ id _ (hp ⟨n, Nat.lt_succ_of_le hn⟩)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence
