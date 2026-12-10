module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactCollisionPathReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CappedCollisionIdentity

/-! Splitting a strict compact collision-survival observation at
an earlier time. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {n : ℕ}

/-- Compact survival and absence of collision through a closed prefix
are equivalent to the two successive survival tests. -/
theorem compactCollisionSurvival_split
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXc : ∀ ω, Continuous (fun v => X v ω))
    (l u : ℝ) (H s t : ℝ≥0) (hH : s+t < H) (ω : Ω) :
    let A (r : ℝ≥0) := (collisionEvent X r)ᶜ ∩ compactVectorSurvival X l u H (fun _ => r)
    let Z := continuousCappedVectorFuture X hXc (fun _ => s) H
    ω ∈ A (s+t) ↔ ω ∈ A s ∧ Z ω ∈ compactCollisionPathSurvival l u H t := by
  intro A Z
  have hs : s ≤ s+t := le_self_add
  have ht : t < H := (le_add_self : t ≤ s+t).trans_lt hH
  have hGate (i : Fin n) :
      s+t < scalarInteriorExit (fun r ω => X r ω i) l u H ω ↔
        s < scalarInteriorExit (fun r ω => X r ω i) l u H ω ∧
        t < compactContinuousPathExit l u H (Z ω i) := by
    have hSplit := compact_survival_split_at (fun r ω => X r ω i) l u hs hH ω
      ((continuous_apply i).comp (hXc ω))
    rw [show s+t-s = t from add_tsub_cancel_left s t] at hSplit
    exact hSplit.trans (and_congr_right fun _ =>
      (continuousCappedVectorFuture_survives_iff X hXc (fun _ => s) H l u H ω i ht.le ht).symm)
  have hCollision : ω ∈ collisionEvent X (s+t) ↔
      ω ∈ collisionEvent X s ∨ Z ω ∈ collisionEvent (fun r w i => w i r) t := by
    constructor
    · rintro ⟨r,hr,hColl⟩
      by_cases h : r ≤ s
      · exact Or.inl ⟨r,h,hColl⟩
      · have hsR : s ≤ r := le_of_not_ge h
        have hr' : r-s ≤ t :=
          (tsub_le_tsub_right hr s).trans (add_tsub_cancel_left s t).le
        have he : (fun i => Z ω i (r-s)) = X r ω := by
          funext i
          change X (s+min (r-s) H) ω i = _
          rw [min_eq_left (hr'.trans ht.le),add_tsub_cancel_of_le hsR]
        have hNC : ¬Function.Injective (fun i => Z ω i (r-s)) := by rwa [he]
        exact Or.inr ⟨r-s,hr',hNC⟩
    · rintro (⟨r,hr,hColl⟩ | ⟨r,hr,hColl⟩)
      · exact ⟨r,hr.trans hs,hColl⟩
      · have he : (fun i => Z ω i r) = X (s+r) ω := by
          funext i
          change X (s+min r H) ω i = _
          rw [min_eq_left (hr.trans ht.le)]
        have hNC : ¬Function.Injective (X (s+r) ω) := by
          rw [← he]
          exact hColl
        exact ⟨s+r,add_le_add_right hr s,hNC⟩
  change (ω ∉ collisionEvent X (s+t) ∧ ∀ i, s+t < scalarInteriorExit (fun r ω => X r ω i) l u H ω) ↔
    (ω ∉ collisionEvent X s ∧ ∀ i, s < scalarInteriorExit (fun r ω => X r ω i) l u H ω) ∧
      (Z ω ∉ collisionEvent (fun r w i => w i r) t ∧ ∀ i, t < compactContinuousPathExit l u H (Z ω i))
  rw [hCollision,not_or]
  simp_rw [hGate, forall_and]
  tauto

/-- At time zero, the capped path readout is the original compact
gate whenever the observation is strictly below the cap. -/
theorem compactCollisionPathSurvival_capped_zero
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXc : ∀ ω, Continuous (fun v => X v ω))
    (l u : ℝ) {H t : ℝ≥0} (ht : t < H) (ω : Ω) :
    continuousCappedVectorFuture X hXc (fun _ => 0) H ω ∈ compactCollisionPathSurvival l u H t ↔
      ω ∈ (collisionEvent X t)ᶜ ∩ compactVectorSurvival X l u H (fun _ => t) := by
  let Z := continuousCappedVectorFuture X hXc (fun _ => 0) H
  have hColl : Z ω ∈ collisionEvent (fun r w i => w i r) t ↔ ω ∈ collisionEvent X t := by
    have hPath (r : ℝ≥0) (hr : r ≤ t) : (fun i => Z ω i r) = X r ω := by
      funext i
      change X (0+min r H) ω i = _
      rw [min_eq_left (hr.trans ht.le),zero_add]
    constructor
    · rintro ⟨r,hr,h⟩
      have he : ¬Function.Injective (X r ω) := by
        rw [← hPath r hr]
        exact h
      exact ⟨r,hr,he⟩
    · rintro ⟨r,hr,h⟩
      have he : ¬Function.Injective (fun i => Z ω i r) := by rwa [hPath r hr]
      exact ⟨r,hr,he⟩
  have hExit (i : Fin n) : t < compactContinuousPathExit l u H (Z ω i) ↔
      t < scalarInteriorExit (fun r ω => X r ω i) l u H ω := by
    simpa only [zero_add] using
      continuousCappedVectorFuture_survives_iff X hXc (fun _ => 0) H l u H ω i ht.le ht
  exact and_congr (not_congr hColl) (forall_congr' hExit)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
