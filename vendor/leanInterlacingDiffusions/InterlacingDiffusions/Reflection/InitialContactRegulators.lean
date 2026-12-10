module

public import InterlacingDiffusions.Reflection.InitialContactSkorokhodMap

/-! Compatibility of the genuine individual regulators after every
strictly positive restart of a closed-wall reflected path. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Reflection

variable (D : ClosedWallData) (hsep : ∀ t : ℝ≥0, 0 < t → D.lower t < D.upper t)

/-- The classical two-wall solution from a positive time. Its starting
position is the same closed-wall reflected path, including at contacts. -/
def ClosedWallData.positiveRestart (a : ℝ≥0) (ha : 0 < a) :
    TwoWallSolution (restartInput D.input (closedWallMap D a) a)
      (restartContinuous D.lower a) (restartContinuous D.upper a) :=
  (closedWallMap_restart (D := D) (a := a)
    (fun t ht => hsep t (ha.trans_le ht))).choose

theorem ClosedWallData.positiveRestart_path (a : ℝ≥0) (ha : 0 < a) :
    (D.positiveRestart hsep a ha).path = restartContinuous (closedWallMap D) a :=
  (closedWallMap_restart (D := D) (a := a)
    (fun t ht => hsep t (ha.trans_le ht))).choose_spec

@[simp] theorem ClosedWallData.positiveRestart_path_apply
    (a : ℝ≥0) (ha : 0 < a) (t : ℝ≥0) :
    (D.positiveRestart hsep a ha).path t = closedWallMap D (a+t) := by
  rw [D.positiveRestart_path hsep a ha]
  rfl

/-- On overlapping positive-time tails the individual pushes agree,
after subtracting the push already accumulated at the later start. -/
theorem ClosedWallData.positiveRestart_cocycle
    (a b : ℝ≥0) (ha : 0 < a) (hab : a ≤ b) (t : ℝ≥0) :
    (D.positiveRestart hsep a ha).lowerPush (b-a+t) -
        (D.positiveRestart hsep a ha).lowerPush (b-a) =
      (D.positiveRestart hsep b (ha.trans_le hab)).lowerPush t ∧
    (D.positiveRestart hsep a ha).upperPush (b-a+t) -
        (D.positiveRestart hsep a ha).upperPush (b-a) =
      (D.positiveRestart hsep b (ha.trans_le hab)).upperPush t := by
  let S := D.positiveRestart hsep a ha
  let R := D.positiveRestart hsep b (ha.trans_le hab)
  have hz : restartInput (restartInput D.input (closedWallMap D a) a) (S.path (b-a)) (b-a) =
      restartInput D.input (closedWallMap D b) b := by
    ext u
    simp only [restartInput_apply, S, D.positiveRestart_path_apply,
      ← add_assoc, add_tsub_cancel_of_le hab]
    ring
  have hl : restartContinuous (restartContinuous D.lower a) (b-a) =
      restartContinuous D.lower b := by
    rw [restartContinuous_twice,add_tsub_cancel_of_le hab]
  have hu : restartContinuous (restartContinuous D.upper a) (b-a) =
      restartContinuous D.upper b := by
    rw [restartContinuous_twice,add_tsub_cancel_of_le hab]
  let Q := (S.restart (b-a)).reframe hz hl hu
  have h := Q.regulators_unique R
    (fun u => hsep (b+u) ((ha.trans_le hab).trans_le le_self_add))
  exact ⟨congrArg (fun k : StieltjesFunction ℝ≥0 => k t) h.1,
    congrArg (fun k : StieltjesFunction ℝ≥0 => k t) h.2⟩

/-- Positive-time accumulated pushes split at every intermediate time. -/
theorem ClosedWallData.positiveRestart_add
    (a b c : ℝ≥0) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    (D.positiveRestart hsep a ha).lowerPush (c-a) =
        (D.positiveRestart hsep a ha).lowerPush (b-a) +
        (D.positiveRestart hsep b (ha.trans_le hab)).lowerPush (c-b) ∧
    (D.positiveRestart hsep a ha).upperPush (c-a) =
        (D.positiveRestart hsep a ha).upperPush (b-a) +
        (D.positiveRestart hsep b (ha.trans_le hab)).upperPush (c-b) := by
  have ht : b-a+(c-b) = c-a := by
    rw [add_comm,tsub_add_tsub_cancel hbc hab]
  obtain ⟨hL,hU⟩ := D.positiveRestart_cocycle hsep a b ha hab (c-b)
  rw [ht] at hL hU
  constructor <;> linarith

end InterlacingDiffusions.Reflection
