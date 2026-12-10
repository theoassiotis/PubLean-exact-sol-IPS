module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntrancePushes
public import InterlacingDiffusions.Reflection.InitialContactRegulators

/-! The actual stochastic pushes satisfy the two-wall contact problem
on every positive restart of a coincident Brownian array. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Reflection InterlacingDiffusions.Multilevel InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem stieltjes_measure_null_of_prefixes (K : StieltjesFunction ℝ≥0)
    (R : ℕ → StieltjesFunction ℝ≥0) (S : Set ℝ≥0) (hS : MeasurableSet S)
    (he : ∀ j t, t ≤ prefixTime j → K t = R j t)
    (hContact : ∀ j, ∀ᵐ t ∂(R j).measure.restrict (Iic (prefixTime j)), t ∉ S) :
    K.measure S = 0 := by
  apply measure_mono_null (t := ⋃ j : ℕ, S ∩ Iic (prefixTime j))
  · intro t ht
    exact mem_iUnion.mpr ⟨⌈t⌉₊,ht,le_prefixTime_ceil t⟩
  · apply measure_iUnion_null
    intro j
    rw [← Measure.restrict_apply hS, stieltjes_restrict_eq_of_prefix K (R j) _ (he j)]
    simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp (hContact j)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ} {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i s ω) inferInstance) (ℱ s) μ}
  {ξ : ∀ n, Ω → GTInteriorRow (univ : Set ℝ) n} {N : ℕ}
  {ν : Measure (GTInteriorRow (univ : Set ℝ) N)}

set_option maxHeartbeats 1600000 in
/-- The actual stochastic Stieltjes pushes of an interior coordinate
solve the physical deterministic two-wall problem on the entire restart. -/
theorem BrownianGTStieltjesPushReadout.ae_twoWallSolution
    {G : BrownianGTArrayOnBasis (B := B) hB hBa hind ξ N ν}
    {n : ℕ} (hn : n < N) (j : Fin n)
    (R : BrownianGTStieltjesPushReadout G n j.castSucc.succ)
    (D : Ω → ClosedWallData)
    (hZ : ∀ᵐ ω ∂μ, ∀ t,
      (D ω).input t = (ξ (n+1) ω).val j.castSucc.succ + B (n+1) j.castSucc.succ t ω)
    (hW : ∀ᵐ ω ∂μ, ∀ t,
      (D ω).lower t = (G.ref n).path t ω j.castSucc ∧
      (D ω).upper t = (G.ref n).path t ω j.succ)
    (hX : ∀ᵐ ω ∂μ, ∀ t, closedWallMap (D ω) t = (G.ref (n+1)).path t ω j.castSucc.succ) :
    ∀ᵐ ω ∂μ, ∃ S : TwoWallSolution (D ω).input (D ω).lower (D ω).upper,
      S.path = closedWallMap (D ω) ∧ S.lowerPush = R.lower ω ∧ S.upperPush = R.upper ω := by
  let i := j.castSucc.succ
  let S (k : ℕ) := (G.upper_equation n hn (prefixTime k)).some
  let w := InterlacingWallIndices.unequal (n+1)
  have hIdxL : w.lower i = some j.castSucc := by simp [w,i]
  have hIdxU : w.upper i = some j.succ := by
    change (InterlacingWallIndices.unequal (n+1)).upper j.castSucc.succ = _
    rw [Fin.succ_castSucc,InterlacingWallIndices.unequal_upper_castSucc]
  have hSt (k : ℕ) := (S k).readout.and (((S k).lower_contact i).and ((S k).upper_contact i))
  filter_upwards [R.readout, hZ, hW, hX, ae_all_iff.mpr hSt,
    G.ae_unit_path_equation (n+1) (Nat.succ_le_of_lt hn)] with ω hR hIn hWall hPath hStage hEq
  let X := closedWallMap (D ω)
  have hL (k : ℕ) (t : ℝ≥0) (ht : t ≤ prefixTime k) :
      R.lower ω t = ((S k).equation i).lowerPush ω t :=
    ((hR t).1).trans ((hStage k).1 t ht i).2.1.symm
  have hU (k : ℕ) (t : ℝ≥0) (ht : t ≤ prefixTime k) :
      R.upper ω t = ((S k).equation i).upperPush ω t :=
    ((hR t).2).trans ((hStage k).1 t ht i).2.2.symm
  have hl : (R.lower ω).measure {t | (D ω).lower t < X t} = 0 := by
    apply stieltjes_measure_null_of_prefixes _ (fun k => ((S k).equation i).lowerPush ω) _
      (isOpen_lt (D ω).lower.continuous X.continuous).measurableSet hL
    intro k
    filter_upwards [(hStage k).2.1] with t ht
    have he : (G.ref (n+1)).path t ω i = (G.ref n).path t ω j.castSucc := by
      change MultilevelRowContact (w.lower i) none _ _ at ht
      simpa [hIdxL,MultilevelRowContact] using ht
    change ¬ (D ω).lower t < closedWallMap (D ω) t
    rw [(hWall t).1,hPath t,he]
    exact lt_irrefl _
  have hu : (R.upper ω).measure {t | X t < (D ω).upper t} = 0 := by
    apply stieltjes_measure_null_of_prefixes _ (fun k => ((S k).equation i).upperPush ω) _
      (isOpen_lt X.continuous (D ω).upper.continuous).measurableSet hU
    intro k
    filter_upwards [(hStage k).2.2] with t ht
    have he : (G.ref (n+1)).path t ω i = (G.ref n).path t ω j.succ := by
      change MultilevelRowContact (w.upper i) none _ _ at ht
      simpa [hIdxU,MultilevelRowContact] using ht
    change ¬ closedWallMap (D ω) t < (D ω).upper t
    rw [(hWall t).2,hPath t,he]
    exact lt_irrefl _
  have hD (t : ℝ≥0) : X t = (D ω).input t + R.lower ω t - R.upper ω t := by
    change closedWallMap (D ω) t = _
    rw [hPath t,hIn t,(hR t).1,(hR t).2]
    exact hEq t i
  let Q : TwoWallSolution (D ω).input (D ω).lower (D ω).upper :=
    ⟨X,R.lower ω,R.upper ω,R.continuous_lower ω,R.continuous_upper ω,
      R.lower_zero ω,R.upper_zero ω,hD,fun t => (closedWallMap_bounds (D ω) t).1,
      fun t => (closedWallMap_bounds (D ω) t).2,hl,hu⟩
  exact ⟨Q,rfl,rfl,rfl⟩

namespace BrownianGTCoalescence

attribute [local instance] constructedBrownianDriverMeasure_probability

local notation "Driver" N => ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)
local notation "P" N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)

/-- The actual full-time data of a coordinate between two moving lower-row walls. -/
def coincidentInteriorWallData (N : ℕ) (c : ℝ) (n : ℕ) (j : Fin n) (p : Driver N) : ClosedWallData :=
  (closedGTStep (coincidentInputs N c p) n).interior j

@[simp] theorem coincidentInteriorWallData_path (N : ℕ) (c : ℝ) (n : ℕ) (j : Fin n)
    (p : Driver N) (t : ℝ≥0) :
    closedWallMap (coincidentInteriorWallData N c n j p) t = coincidentRow N c (n+1) t p j.castSucc.succ := by
  change closedWallMap ((closedGTStep (coincidentInputs N c p) n).interior j) t =
    closedGTMap (coincidentInputs N c p) (n+1) j.castSucc.succ t
  rw [closedGTMap_succ,closedUnequalReflection_interior]

set_option maxHeartbeats 1700000 in
/-- The stochastic positive-time restart uses exactly the two individual
classical pushes of its interior coordinate, on one probability-one set. -/
theorem coincidentArray_restart_stieltjesPushReadout (N : ℕ) (c : ℝ) (s : PositiveBrownianTime)
    (n : ℕ) (hn : n < N) (j : Fin n)
    (G : let H := constructedBrownianGTDriver_shiftedBasis N s.val
      BrownianGTArrayOnBasis (B := brownianGTShiftDriver (constructedBrownianGTDriver N) s.val)
        H.brownian H.adapted H.increment_indep (coincidentGibbsObservation N c s.val) N
        (coincidentTopEntrance N c s))
    (hG : ∀ᵐ p ∂P N, ∀ k ≤ N, ∀ t, (G.ref k).path t p = coincidentRow N c k (s.val+t) p) :
    ∃ R : BrownianGTStieltjesPushReadout G n j.castSucc.succ,
      ∀ᵐ p ∂P N, ∃ hsep : ∀ t : ℝ≥0, 0 < t →
        (coincidentInteriorWallData N c n j p).lower t < (coincidentInteriorWallData N c n j p).upper t,
        R.lower p = ((coincidentInteriorWallData N c n j p).positiveRestart hsep s.val s.property).lowerPush ∧
        R.upper p = ((coincidentInteriorWallData N c n j p).positiveRestart hsep s.val s.property).upperPush := by
  let H := constructedBrownianGTDriver_shiftedBasis N s.val
  obtain ⟨R⟩ := G.exists_stieltjesPushReadout n hn j.castSucc.succ H.null_initial
  let D (p : Driver N) := (coincidentInteriorWallData N c n j p).restart s.val
  have hZ : ∀ᵐ p ∂P N, ∀ t,
      (D p).input t = (coincidentGibbsObservation N c s.val (n+1) p).val j.castSucc.succ +
        brownianGTShiftDriver (constructedBrownianGTDriver N) s.val (n+1) j.castSucc.succ t p := by
    filter_upwards [coincidentInputs_shift_ae N c s.val,coincidentGibbsObservation_val_ae N c s] with p hB hI t
    change restartInput ((coincidentInputs N c p).path (n+1) j.castSucc.succ)
      (closedWallMap (coincidentInteriorWallData N c n j p) s.val) s.val t = _
    have hN := Nat.succ_le_of_lt hn
    rw [restartInput_apply,hB (n+1) hN j.castSucc.succ t,coincidentInteriorWallData_path]
    change _ + closedGTMap (coincidentInputs N c p) (n+1) j.castSucc.succ s.val = _
    rw [← hI (n+1) hN j.castSucc.succ,add_comm]
  have hW : ∀ᵐ p ∂P N, ∀ t,
      (D p).lower t = (G.ref n).path t p j.castSucc ∧ (D p).upper t = (G.ref n).path t p j.succ := by
    filter_upwards [hG] with p h t
    exact ⟨(congrFun (h n hn.le t) j.castSucc).symm,(congrFun (h n hn.le t) j.succ).symm⟩
  have hX : ∀ᵐ p ∂P N, ∀ t,
      closedWallMap (D p) t = (G.ref (n+1)).path t p j.castSucc.succ := by
    filter_upwards [hG] with p h t
    change closedWallMap ((coincidentInteriorWallData N c n j p).restart s.val) t = _
    rw [closedWallMap_restart_eq,restartContinuous_apply,coincidentInteriorWallData_path]
    exact (congrFun (h (n+1) (Nat.succ_le_of_lt hn) t) j.castSucc.succ).symm
  refine ⟨R,?_⟩
  filter_upwards [R.ae_twoWallSolution hn j D hZ hW hX,coincidentRow_strict_all_positive N c]
      with p hSol hStrict
  obtain ⟨S,_,hL,hU⟩ := hSol
  have hSep (t : ℝ≥0) (ht : 0 < t) :
      (coincidentInteriorWallData N c n j p).lower t < (coincidentInteriorWallData N c n j p).upper t :=
    hStrict n hn.le t ht Fin.castSucc_lt_succ
  have hs (t : ℝ≥0) : (D p).lower t < (D p).upper t :=
    hSep (s.val+t) (s.property.trans_le (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ t from bot_le)))
  have hh := S.regulators_unique ((coincidentInteriorWallData N c n j p).positiveRestart hSep s.val s.property) hs
  exact ⟨hSep,hL.symm.trans hh.1,hU.symm.trans hh.2⟩

end BrownianGTCoalescence
end InterlacingDiffusions.Stochastic.ScalarStartLaw
