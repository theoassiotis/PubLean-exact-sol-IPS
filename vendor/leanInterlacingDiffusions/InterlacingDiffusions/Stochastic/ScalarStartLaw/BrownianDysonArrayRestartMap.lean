module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayReflection

/-! Deterministic restart of the closed-wall Gelfand–Tsetlin map.
The identity allows wall contact on the restarted interval. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Reflection

/-- Use the current reflected position and the translated driving increments. -/
def ClosedWallData.restart (D : ClosedWallData) (s : ℝ≥0) : ClosedWallData where
  input := restartInput D.input (closedWallMap D s) s
  lower := restartContinuous D.lower s
  upper := restartContinuous D.upper s
  wall_order t := D.wall_order (s+t)
  initial_lower := by simpa using (closedWallMap_bounds D s).1
  initial_upper := by simpa using (closedWallMap_bounds D s).2

set_option maxHeartbeats 1200000 in
/-- The closed-wall position has an exact deterministic restart even
when its translated walls meet. -/
theorem closedWallMap_restart_eq (D : ClosedWallData) (s : ℝ≥0) :
    closedWallMap (D.restart s) = restartContinuous (closedWallMap D) s := by
  ext t
  change closedWallMap (D.restart s) t = closedWallMap D (s+t)
  by_contra h
  let ε := |closedWallMap (D.restart s) t - closedWallMap D (s+t)| / 8
  have hGap : 0 < |closedWallMap (D.restart s) t - closedWallMap D (s+t)| :=
    abs_pos.mpr (sub_ne_zero.mpr h)
  have hε : 0 < ε := div_pos hGap (by norm_num)
  let l : C(ℝ≥0,ℝ) := ⟨fun u => D.lower u - ε,D.lower.continuous.sub continuous_const⟩
  let u : C(ℝ≥0,ℝ) := ⟨fun u => D.upper u + ε,D.upper.continuous.add continuous_const⟩
  have hSep (t : ℝ≥0) : l t < u t := by
    change D.lower t - ε < D.upper t + ε
    linarith [D.wall_order t]
  have hL : l 0 ≤ D.input 0 := by
    change D.lower 0 - ε ≤ D.input 0
    linarith [D.initial_lower]
  have hU : D.input 0 ≤ u 0 := by
    change D.input 0 ≤ D.upper 0 + ε
    linarith [D.initial_upper]
  let p : GlobalData := ⟨(D.input,l,u),hSep,hL,hU⟩
  let A : ClosedWallData := ⟨D.input,l,u,fun t => (hSep t).le,hL,hU⟩
  let X := globalSolution p
  have hA : closedWallMap A = X.path := closedWallMap_eq_solution A X
  have hb (t : ℝ≥0) : |closedWallMap D t - X.path t| ≤ ε := by
    rw [← hA]
    have hb := closedWallMap_data_stability D A (εz := 0) (εl := ε) (εr := ε)
      le_rfl hε.le hε.le t (fun t _ => by simp [A])
      (fun t _ => by
        change |D.lower t - (D.lower t - ε)| ≤ ε
        rw [sub_sub_cancel,abs_of_nonneg hε.le])
      (fun t _ => by
        change |D.upper t - (D.upper t + ε)| ≤ ε
        rw [sub_add_cancel_left,abs_neg,abs_of_nonneg hε.le])
    simpa using hb
  let R : ClosedWallData :=
    ⟨restartInput D.input (X.path s) s,restartContinuous l s,restartContinuous u s,
      fun t => (hSep (s+t)).le,by simpa [p,GlobalData.lower] using X.lower_bound s,
      by simpa [p,GlobalData.upper] using X.upper_bound s⟩
  have hR : closedWallMap R = (X.restart s).path := closedWallMap_eq_solution R (X.restart s)
  have hr : |closedWallMap (D.restart s) t - X.path (s+t)| ≤ 3 * ε := by
    have hrd := closedWallMap_data_stability (D.restart s) R (εz := ε) (εl := ε) (εr := ε)
      hε.le hε.le hε.le t
      (fun t _ => by
        change |(D.input (s+t) - D.input s + closedWallMap D s) -
          (D.input (s+t) - D.input s + X.path s)| ≤ ε
        rw [add_sub_add_left_eq_sub]
        exact hb s)
      (fun t _ => by
        change |D.lower (s+t) - (D.lower (s+t) - ε)| ≤ ε
        rw [sub_sub_cancel,abs_of_nonneg hε.le])
      (fun t _ => by
        change |D.upper (s+t) - (D.upper (s+t) + ε)| ≤ ε
        rw [sub_add_cancel_left,abs_neg,abs_of_nonneg hε.le])
    rw [hR,TwoWallSolution.restart_path,max_self] at hrd
    linarith
  have hTri : |closedWallMap (D.restart s) t - closedWallMap D (s+t)| ≤ 4 * ε := by
    rw [show closedWallMap (D.restart s) t - closedWallMap D (s+t) =
      (closedWallMap (D.restart s) t - X.path (s+t)) +
        (X.path (s+t) - closedWallMap D (s+t)) by ring]
    apply (abs_add_le _ _).trans
    have hbs := hb (s+t)
    rw [abs_sub_comm] at hbs
    linarith
  dsimp [ε] at hTri
  linarith

private theorem lowerPath_restart_eq (z l : C(ℝ≥0,ℝ)) (h₀ : l 0 ≤ z 0) (s t : ℝ≥0) :
    lowerPath (restartInput z (lowerPath z l s) s) (restartContinuous l s) t =
      lowerPath z l (s+t) := by
  let S := lowerWallSolution z l h₀
  let k := restartStieltjes S.push S.continuous_push s
  have he (t : ℝ≥0) : restartContinuous S.path s t =
      restartInput z (S.path s) s t + k t := by
    change S.path (s+t) = z (s+t) - z s + S.path s + (S.push (s+t) - S.push s)
    rw [S.decomposition (s+t),S.decomposition s]
    ring
  exact (lowerPath_eq_of_actual (restartInput z (S.path s) s)
    (restartContinuous l s) (restartContinuous S.path s) k
    (continuous_restartStieltjes _ S.continuous_push s) (by simp [k]) he
    (fun t => S.lower_bound (s+t))
    (restart_contact_null S.push S.continuous_push l S.path s S.contact) t).symm

private theorem upperPath_restart_eq (z u : C(ℝ≥0,ℝ)) (h₀ : z 0 ≤ u 0) (s t : ℝ≥0) :
    upperPath (restartInput z (upperPath z u s) s) (restartContinuous u s) t =
      upperPath z u (s+t) := by
  let S := upperWallSolution z u h₀
  let k := restartStieltjes S.push S.continuous_push s
  have he (t : ℝ≥0) : restartContinuous S.path s t =
      restartInput z (S.path s) s t - k t := by
    change S.path (s+t) = z (s+t) - z s + S.path s - (S.push (s+t) - S.push s)
    rw [S.decomposition (s+t),S.decomposition s]
    ring
  exact (upperPath_eq_of_actual (restartInput z (S.path s) s)
    (restartContinuous u s) (restartContinuous S.path s) k
    (continuous_restartStieltjes _ S.continuous_push s) (by simp [k]) he
    (fun t => S.upper_bound (s+t))
    (restart_contact_null S.push S.continuous_push S.path u s S.contact) t).symm

/-- Restart the row from its current values with the same input increments. -/
def ClosedUnequalData.restart {n : ℕ} (D : ClosedUnequalData n) (s : ℝ≥0) : ClosedUnequalData n where
  input i := restartInput (D.input i) (closedUnequalReflection D i s) s
  walls k := restartContinuous (D.walls k) s
  ordered t := D.ordered (s+t)
  initial := by simpa using closedUnequalReflection_interlaces D s

/-- Exact pathwise restart of the whole unequal row, including the two exterior coordinates. -/
theorem closedUnequalReflection_restart_eq {n : ℕ} (D : ClosedUnequalData n) (s : ℝ≥0) (i : Fin (n+2)) :
    closedUnequalReflection (D.restart s) i = restartContinuous (closedUnequalReflection D i) s := by
  ext t
  rw [restartContinuous_apply]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [closedUnequalReflection_zeroIndex]
    exact upperPath_restart_eq (D.input 0) (D.walls 0) (D.initial 0).1 s t
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.succ_last,closedUnequalReflection_last,ClosedUnequalData.restart]
      simpa only [closedUnequalReflection_last] using
        lowerPath_restart_eq (D.input (Fin.last (n+1))) (D.walls (Fin.last n))
        (D.initial (Fin.last n)).2 s t
    · have hD : (D.restart s).interior j = (D.interior j).restart s := by
        simp only [ClosedUnequalData.interior,ClosedUnequalData.restart,ClosedWallData.restart,
          closedUnequalReflection_interior]
      rw [closedUnequalReflection_interior,closedUnequalReflection_interior,
        hD,closedWallMap_restart_eq,restartContinuous_apply]

/-- Every coordinate is restarted from the contemporaneous reflected array. -/
def closedGTRestartInputs (D : ClosedGTInputs) (s : ℝ≥0) : ClosedGTInputs where
  path n i := restartInput (D.path n i) (closedGTMap D n i s) s
  initial n := by simpa using closedGTMap_interlaces D n s

private theorem ClosedUnequalData.eq_of_inputs {n : ℕ} {D E : ClosedUnequalData n}
    (hi : D.input = E.input) (hw : D.walls = E.walls) : D = E := by
  cases D
  cases E
  cases hi
  cases hw
  rfl

/-- The closed Gelfand–Tsetlin map restarts on arbitrary closed compatible input paths. -/
theorem closedGTMap_restart_eq (D : ClosedGTInputs) (s : ℝ≥0) (n : ℕ) (i : Fin (n+1)) :
    closedGTMap (closedGTRestartInputs D s) n i = restartContinuous (closedGTMap D n i) s := by
  induction n with
  | zero =>
    ext t
    simp [closedGTMap_bottom,closedGTRestartInputs]
  | succ n ih =>
    have he : closedGTStep (closedGTRestartInputs D s) n = (closedGTStep D n).restart s := by
      apply ClosedUnequalData.eq_of_inputs
      · funext j
        change restartInput (D.path (n+1) j) (closedGTMap D (n+1) j s) s =
          restartInput (D.path (n+1) j) (closedUnequalReflection (closedGTStep D n) j s) s
        rw [closedGTMap_succ]
      · funext j
        exact ih j
    rw [closedGTMap_succ,closedGTMap_succ,he,closedUnequalReflection_restart_eq]

end InterlacingDiffusions.Reflection
