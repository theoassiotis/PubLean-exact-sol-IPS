module

public import InterlacingDiffusions.Reflection.ClosedGelfandTsetlinMap
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowData
public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices

/-! Identify a deterministic unequal reflected row from a literal
prefix with its closed-wall Skorokhod map. The absent exterior pushes
are removed using their Stieltjes support conditions. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Reflection

private theorem stopped_contact_null_of_ae (k : StieltjesFunction ℝ≥0) (T : ℝ≥0)
    (f g : C(ℝ≥0,ℝ)) (h : ∀ᵐ t ∂k.measure.restrict (Iic T), f t = g t) :
    (stoppedStieltjes k T).measure {t | stoppedContinuous f T t < stoppedContinuous g T t} = 0 := by
  rw [stoppedStieltjes_measure]
  have he : ∀ᵐ t ∂k.measure.restrict (Iic T), ¬ stoppedContinuous f T t < stoppedContinuous g T t := by
    filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t ht hT
    change t ≤ T at hT
    rw [stoppedContinuous_apply,stoppedContinuous_apply,min_eq_left hT,ht]
    exact lt_irrefl _
  simpa only [not_not] using ae_iff.mp he

private theorem stoppedPush_zero_of_no_contact (k : StieltjesFunction ℝ≥0) (T : ℝ≥0)
    (h₀ : k 0 = 0) (h : ∀ᵐ _t ∂k.measure.restrict (Iic T), False) :
    ∀ t, stoppedStieltjes k T t = 0 := by
  have hI : k.measure (Iic T) = 0 := by
    have hNull : k.measure.restrict (Iic T) univ = 0 := by simpa using ae_iff.mp h
    rwa [Measure.restrict_apply_univ] at hNull
  intro t
  change k (min t T) = 0
  have hm := measure_mono_null (Iic_subset_Iic.mpr (min_le_right t T)) hI
  rw [stieltjes_measure_Iic_nnreal,h₀,sub_zero,ENNReal.ofReal_eq_zero] at hm
  have hm' := k.mono (show 0 ≤ min t T from zero_le)
  rw [h₀] at hm'
  exact hm.antisymm hm'

/-- A continuous lower-wall solution with its actual contact measure reads the lower-wall map. -/
theorem lowerPath_eq_of_actual (z l x : C(ℝ≥0,ℝ))
    (k : StieltjesFunction ℝ≥0) (hc : Continuous k) (h₀ : k 0 = 0)
    (he : ∀ t, x t = z t + k t) (hb : ∀ t, l t ≤ x t)
    (hcont : k.measure {t | l t < x t} = 0) (t : ℝ≥0) :
    x t = lowerPath z l t := by
  let v : C(ℝ≥0,ℝ) := ⟨k,hc⟩
  have hmono : Monotone v := k.mono
  have hC : continuousCorrectionStieltjes v hmono = k := by ext s; rfl
  have hb' (r : ℝ≥0) : l r ≤ z r + v r := by
    change l r ≤ z r + k r
    rw [← he]
    exact hb r
  have hs : (continuousCorrectionStieltjes v hmono).measure {t | l t < z t + v t} = 0 := by
    rw [hC]
    change k.measure {t | l t < z t + k t} = 0
    simpa only [← he] using hcont
  have hv := lowerRegulator_unique_at z l v hmono h₀ hb' hs t
  change k t = lowerRegulator z l t at hv
  exact (he t).trans (by rw [hv,lowerPath])

/-- A continuous upper-wall solution with its actual contact measure reads the upper-wall map. -/
theorem upperPath_eq_of_actual (z u x : C(ℝ≥0,ℝ))
    (k : StieltjesFunction ℝ≥0) (hc : Continuous k) (h₀ : k 0 = 0)
    (he : ∀ t, x t = z t - k t) (hb : ∀ t, x t ≤ u t)
    (hcont : k.measure {t | x t < u t} = 0) (t : ℝ≥0) :
    x t = upperPath z u t := by
  let v : C(ℝ≥0,ℝ) := ⟨k,hc⟩
  have hmono : Monotone v := k.mono
  have hC : continuousCorrectionStieltjes v hmono = k := by ext s; rfl
  have hb' (r : ℝ≥0) : z r - v r ≤ u r := by
    change z r - k r ≤ u r
    rw [← he]
    exact hb r
  have hs : (continuousCorrectionStieltjes v hmono).measure {t | z t - v t < u t} = 0 := by
    rw [hC]
    change k.measure {t | z t - k t < u t} = 0
    simpa only [← he] using hcont
  have hv := upperRegulator_unique_at z u v hmono h₀ hb' hs t
  change k t = upperRegulator z u t at hv
  exact (he t).trans (by rw [hv,upperPath,upperCorrection,sub_eq_add_neg])

set_option maxHeartbeats 1600000 in
/-- The same physical positions as the closed unequal map through the
given horizon, with two-sided or one-sided genuine regulators as appropriate. -/
theorem closedUnequal_eq_of_ranked_prefix {n : ℕ} (D : ClosedUnequalData n) (T : ℝ≥0)
    (X : Fin (n+2) → C(ℝ≥0,ℝ))
    (L U : Fin (n+2) → StieltjesFunction ℝ≥0)
    (hcL : ∀ i, Continuous (L i)) (hcU : ∀ i, Continuous (U i))
    (hL₀ : ∀ i, L i 0 = 0) (hU₀ : ∀ i, U i 0 = 0)
    (he : ∀ t ≤ T, ∀ i, X i t = D.input i t + L i t - U i t)
    (hb : ∀ t ≤ T,
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).lower i = some k → D.walls k t ≤ X i t) ∧
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).upper i = some k → X i t ≤ D.walls k t))
    (hL : ∀ i, ∀ᵐ t ∂(L i).measure.restrict (Iic T),
      MultilevelRowContact ((InterlacingWallIndices.unequal (n+1)).lower i) none
        (fun k => D.walls k t) (X i t))
    (hU : ∀ i, ∀ᵐ t ∂(U i).measure.restrict (Iic T),
      MultilevelRowContact ((InterlacingWallIndices.unequal (n+1)).upper i) none
        (fun k => D.walls k t) (X i t)) :
    ∀ t ≤ T, ∀ i, X i t = closedUnequalReflection D i t := by
  let w := InterlacingWallIndices.unequal (n+1)
  let E : ClosedUnequalData n :=
    ⟨fun i => stoppedContinuous (D.input i) T,fun k => stoppedContinuous (D.walls k) T,
      fun t => D.ordered (min t T),by simpa using D.initial⟩
  let Y i := stoppedContinuous (X i) T
  let A i := stoppedStieltjes (L i) T
  let B i := stoppedStieltjes (U i) T
  have hA₀ (i : Fin (n+2)) : A i 0 = 0 := by simp [A,hL₀]
  have hB₀ (i : Fin (n+2)) : B i 0 = 0 := by simp [B,hU₀]
  have hE (i : Fin (n+2)) (t : ℝ≥0) : Y i t = E.input i t + A i t - B i t :=
    he _ (min_le_right t T) i
  have hbL (i : Fin (n+2)) (k : Fin (n+1)) (h : w.lower i = some k) (t : ℝ≥0) :
      E.walls k t ≤ Y i t := (hb _ (min_le_right t T)).1 i k h
  have hbU (i : Fin (n+2)) (k : Fin (n+1)) (h : w.upper i = some k) (t : ℝ≥0) :
      Y i t ≤ E.walls k t := (hb _ (min_le_right t T)).2 i k h
  have heL (i : Fin (n+2)) (k : Fin (n+1)) (h : w.lower i = some k) :
      (A i).measure {t | E.walls k t < Y i t} = 0 :=
    stopped_contact_null_of_ae (L i) T (D.walls k) (X i)
      ((hL i).mono fun t ht => (show X i t = D.walls k t by
        simpa [MultilevelRowContact,h,w] using ht).symm)
  have heU (i : Fin (n+2)) (k : Fin (n+1)) (h : w.upper i = some k) :
      (B i).measure {t | Y i t < E.walls k t} = 0 :=
    stopped_contact_null_of_ae (U i) T (X i) (D.walls k)
      ((hU i).mono fun t ht => by simpa [MultilevelRowContact,h,w] using ht)
  have hA (t : ℝ≥0) : A 0 t = 0 :=
    stoppedPush_zero_of_no_contact (L 0) T (hL₀ 0)
      ((hL 0).mono fun _ h => by simp [MultilevelRowContact] at h) t
  have hB (t : ℝ≥0) : B (Fin.last (n+1)) t = 0 :=
    stoppedPush_zero_of_no_contact (U (Fin.last (n+1))) T (hU₀ _)
      ((hU _).mono fun _ h => by simp [MultilevelRowContact] at h) t
  have hY (i : Fin (n+2)) (t : ℝ≥0) : Y i t = closedUnequalReflection E i t := by
    refine Fin.cases ?_ (fun j => ?_) i
    · have hw : w.upper 0 = some 0 := by simpa [w] using
        InterlacingWallIndices.unequal_upper_castSucc (0 : Fin (n+1))
      rw [closedUnequalReflection_zeroIndex]
      exact upperPath_eq_of_actual _ _ _ (B 0)
        (continuous_stoppedStieltjes _ (hcU 0) T) (hB₀ 0)
        (fun s => by simpa only [hA s,add_zero] using hE 0 s) (hbU 0 0 hw) (heU 0 0 hw) t
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Fin.succ_last,closedUnequalReflection_last]
        have hw : w.lower (Fin.last (n+1)) = some (Fin.last n) := by simp [w,← Fin.succ_last]
        exact lowerPath_eq_of_actual _ _ _ (A (Fin.last (n+1)))
          (continuous_stoppedStieltjes _ (hcL _) T) (hA₀ _)
          (fun s => by simpa only [hB s,sub_zero] using hE (Fin.last (n+1)) s)
          (hbL _ _ hw) (heL _ _ hw) t
      · let i := j.castSucc.succ
        have hwL : w.lower i = some j.castSucc := by simp [w,i]
        have hwU : w.upper i = some j.succ := by
          change (InterlacingWallIndices.unequal (n+1)).upper j.castSucc.succ = _
          rw [Fin.succ_castSucc,InterlacingWallIndices.unequal_upper_castSucc]
        let S : TwoWallSolution (E.interior j).input (E.interior j).lower (E.interior j).upper :=
          ⟨Y i,A i,B i,continuous_stoppedStieltjes _ (hcL i) T,
            continuous_stoppedStieltjes _ (hcU i) T,hA₀ i,hB₀ i,hE i,
            hbL i _ hwL,hbU i _ hwU,heL i _ hwL,heU i _ hwU⟩
        rw [closedUnequalReflection_interior,closedWallMap_eq_solution _ S]
  intro t ht i
  have hStable := closedUnequalReflection_stability E D (εin := 0) (εwall := 0)
    le_rfl le_rfl t
    (fun j s hs => by simp [E,min_eq_left (hs.trans ht)])
    (fun k s hs => by simp [E,min_eq_left (hs.trans ht)]) i
  have hEq : closedUnequalReflection E i t = closedUnequalReflection D i t :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by simpa using hStable) (abs_nonneg _)))
  have hStop : X i t = closedUnequalReflection E i t := by
    simpa [Y,min_eq_left ht] using hY i t
  exact hStop.trans hEq

end InterlacingDiffusions.Reflection
