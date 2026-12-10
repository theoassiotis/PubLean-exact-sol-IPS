import Section6CornerPrefix

/-! Assemble the projected equations of Proposition 6.1 through every
bounded stopping prefix, retaining the original array Brownian drivers. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

/-- The coordinate of row (k+1) selected in (94) or (95). -/
def section6CornerSlot (d : Direction) (k : ℕ) : Fin (k+1) :=
  match d with
  | .up => Fin.last k
  | .down => 0

private theorem section6CornerSlot_read (d : Direction) (k : ℕ) (z : GTPhysicalRow k) :
    z (section6CornerSlot d k) = section6RowCorner d k z := by cases d <;> rfl

section
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {I : Set ℝ} {F : Filtration ℝ≥0 mΩ}
  {B : ∀ k, Fin (k+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ k i, IsBrownianReal (B k i) μ} {hBa : ∀ k i, StronglyAdapted F (B k i)}
  {hind : ∀ k i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B k i t ω - B k i s ω) inferInstance) (F s) μ}
  {a b₀ : ℝ → ℝ} {n : ℕ} {C : ℕ → MultilevelUpperCoefficients}
  {ξ : ∀ k, Ω → GTInteriorRow I k}
  {X LP UP : ∀ k, ℝ≥0 → Ω → GTPhysicalRow k}

local notation "Array" =>
  GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind) ξ C n a b₀ X LP UP

/-- The original-driver prefix equations of a projected edge. -/
def Section6ProjectedPrefix
    (X LP UP : ∀ k, ℝ≥0 → Ω → GTPhysicalRow k)
    (a : ℝ → ℝ) (b : Fin (n+1) → ℝ → ℝ) (d : Direction) (r : Ω → ℝ≥0) : Prop :=
    let slot (i : Fin (n+1)) := section6CornerSlot d i.val
    ∃ (lo hi : Fin (n+1) → Ω → C(ℝ≥0, ℝ))
      (S : ∀ i, ReflectedPrefixEquation μ (B i.val (slot i)) (hB i.val (slot i))
        F (hBa i.val (slot i)) (hind i.val (slot i)) (fun x => Real.sqrt (2*a x)) (b i)
        (lo i) (hi i) r),
      (∀ᵐ ω ∂μ, ∀ t ≤ r ω, ∀ i,
        (S i).path t ω = section6RowCorner d i.val (X i.val t ω) ∧
        (S i).lowerPush ω t = LP i.val t ω (slot i) ∧
        (S i).upperPush ω t = UP i.val t ω (slot i)) ∧
      (∀ᵐ ω ∂μ, ∀ t ≤ r ω,
        (S 0).path t ω ≠ lo 0 ω t ∧ (S 0).path t ω ≠ hi 0 ω t) ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ r ω, ∀ i : Fin n,
        match d with
        | .up =>
            lo i.succ ω t = (S i.castSucc).path t ω ∧
              (S i.succ).path t ω < hi i.succ ω t ∧
              UP i.succ.val t ω (slot i.succ) = 0
        | .down =>
            hi i.succ ω t = (S i.castSucc).path t ω ∧
              lo i.succ ω t < (S i.succ).path t ω ∧
              LP i.succ.val t ω (slot i.succ) = 0

/-- The right and left edges of rows with original equations on a common
prefix satisfy the respective one-sided equations (3) and (5). -/
theorem section6_arrayProjectedPrefix_of_rowEquations
    (hSigma : ∀ k < n, (C k).σ = fun x => Real.sqrt (2*a x))
    (hEndpoints : ∀ k < n, (C k).eL = none ∧ (C k).eU = none)
    (b : Fin (n+1) → ℝ → ℝ)
    (hBottom : b 0 = b₀) (hDrift : ∀ i : Fin n, b i.succ = (C i.val).b)
    (d : Direction) (r : Ω → ℝ≥0)
    (hCont : ∀ k ≤ n, ∀ᵐ ω ∂μ, Continuous (fun t => X k t ω))
    (hBase : Nonempty (GTSuppliedBottomPrefix μ (B 0 0) (hB 0 0) F (hBa 0 0) (hind 0 0)
      a b₀ (X 0) (LP 0) (UP 0) r))
    (hUpper : ∀ k < n, Nonempty (MultilevelOriginalUpperPrefix (B := B) (hB := hB)
      (hBa := hBa) (hind := hind) C X LP UP k r)) :
    Section6ProjectedPrefix (hB := hB) (hBa := hBa) (hind := hind) X LP UP a b d r := by
  unfold Section6ProjectedPrefix
  dsimp only
  let slot (i : Fin (n+1)) := section6CornerSlot d i.val
  let P (i : Fin (n+1)) (lo hi : Ω → C(ℝ≥0,ℝ)) :=
    ReflectedPrefixEquation μ (B i.val (slot i)) (hB i.val (slot i))
      F (hBa i.val (slot i)) (hind i.val (slot i)) (fun x => Real.sqrt (2*a x)) (b i) lo hi r
  let Writeout (i : Fin (n+1)) {lo hi} (Q : P i lo hi) :=
    ∀ᵐ ω ∂μ, ∀ t ≤ r ω, Q.path t ω = section6RowCorner d i.val (X i.val t ω) ∧
      Q.lowerPush ω t = LP i.val t ω (slot i) ∧ Q.upperPush ω t = UP i.val t ω (slot i)
  let Contact (i : Fin (n+1)) {lo hi} (Q : P i lo hi) :=
    Fin.cases (motive := fun _ => Prop)
      (∀ᵐ ω ∂μ, ∀ t ≤ r ω, Q.path t ω ≠ lo ω t ∧ Q.path t ω ≠ hi ω t)
      (fun j => ∀ᵐ ω ∂μ, ∀ t ≤ r ω,
        match d with
        | .up => lo ω t = section6RowCorner d j.val (X j.val t ω) ∧
            Q.path t ω < hi ω t ∧ UP i.val t ω (slot i) = 0
        | .down => hi ω t = section6RowCorner d j.val (X j.val t ω) ∧
            lo ω t < Q.path t ω ∧ LP i.val t ω (slot i) = 0) i
  have hLocal (i : Fin (n+1)) : ∃ (lo hi : Ω → C(ℝ≥0,ℝ)) (Q : P i lo hi), Writeout i Q ∧ Contact i Q := by
    refine Fin.cases ?_ (fun j => ?_) i
    · obtain ⟨Q⟩ := hBase
      have hSlot : slot 0 = 0 := by cases d <;> rfl
      have hEq : ∃ (lo hi : Ω → C(ℝ≥0,ℝ)) (U : P 0 lo hi), Writeout 0 U ∧ Contact 0 U := by
        dsimp only [P,Writeout,Contact,Fin.cases_zero,Fin.val_zero]
        rw [hSlot,hBottom]
        refine ⟨Q.equation.selfLower,Q.equation.selfUpper,Q.equation.toReflectedSelf,?_,?_⟩
        · filter_upwards [Q.path_eq,Q.zero_pushes] with ω hp hz t ht
          rw [← section6CornerSlot_read, show section6CornerSlot d 0 = 0 from hSlot]
          exact ⟨hp t ht, by simp [UnreflectedPrefixEquation.toReflectedSelf_lowerPush,(hz t ht).1],
            by simp [UnreflectedPrefixEquation.toReflectedSelf_upperPush,(hz t ht).2]⟩
        · exact Q.equation.self_no_contact.mono (fun _ h t _ => h t)
      exact hEq
    · let k := j.val
      obtain ⟨Q⟩ := hUpper k j.isLt
      have hBounds := hEndpoints k j.isLt
      have hY := hCont k j.isLt.le
      have hMove : (C k).σ = fun x => Real.sqrt (2*a x) := hSigma k j.isLt
      have hBMove : b j.succ = (C k).b := hDrift j
      change MultilevelOriginalRowPrefix μ (B (k+1)) (hB (k+1)) F (hBa (k+1))
        (hind (k+1)) (C k).σ (C k).b (InterlacingWallIndices.unequal (k+1))
        (C k).eL (C k).eU (X (k+1)) (X k) (LP (k+1)) (UP (k+1)) r at Q
      rw [hMove,hBounds.1,hBounds.2] at Q
      cases d
      · obtain ⟨lo,hi,U,hRead,hWall⟩ := section6_rightCornerPrefix Q hY
        simp only [P,Contact,Writeout,Fin.cases_succ,Fin.val_succ,slot,section6CornerSlot,section6RowCorner]
        rw [hBMove]
        refine ⟨lo,hi,U,hRead,?_⟩
        filter_upwards [hWall,hRead] with ω hw he t ht
        have hh := hw t ht
        refine ⟨hh.1,?_,hh.2.2⟩
        rw [hh.2.1]
        have e := (he t ht).1
        linarith
      · obtain ⟨lo,hi,U,hRead,hWall⟩ := section6_leftCornerPrefix Q hY
        simp only [P,Contact,Writeout,Fin.cases_succ,Fin.val_succ,slot,section6CornerSlot,section6RowCorner]
        rw [hBMove]
        refine ⟨lo,hi,U,hRead,?_⟩
        filter_upwards [hWall,hRead] with ω hw he t ht
        have hh := hw t ht
        refine ⟨hh.2.1,?_,hh.2.2⟩
        rw [hh.1]
        have e := (he t ht).1
        linarith
  choose lo hi S hRead hContact using hLocal
  refine ⟨lo,hi,S,?_,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr hRead] with ω h t ht i
    exact h i t ht
  · exact hContact 0
  · have hWalls := ae_all_iff.mpr fun i : Fin n => hContact i.succ
    filter_upwards [hWalls,ae_all_iff.mpr hRead] with ω h hR t ht i
    have hEarlier := (hR i.castSucc t ht).1
    have hW := h i
    cases d
    · obtain ⟨hh,hLt,hZero⟩ := hW t ht
      exact ⟨hh.trans hEarlier.symm,hLt,hZero⟩
    · obtain ⟨hh,hLt,hZero⟩ := hW t ht
      exact ⟨hh.trans hEarlier.symm,hLt,hZero⟩


/-- The corner coordinates of the supplied multilevel equations satisfy the
one-sided equations (3) and (5) through every bounded stopping prefix
before the array's barrier collision. In the natural-or-entrance case the
only contact is with the previous coordinate on that edge. -/
theorem section6_arrayProjectedPrefix (A : Array)
    (hSigma : ∀ k < n, (C k).σ = fun x => Real.sqrt (2*a x))
    (hEndpoints : ∀ k < n, (C k).eL = none ∧ (C k).eU = none)
    (b : Fin (n+1) → ℝ → ℝ)
    (hBottom : b 0 = b₀) (hDrift : ∀ i : Fin n, b i.succ = (C i.val).b)
    (d : Direction) (r : Ω → ℝ≥0)
    (hr : IsStoppingTime F (fun ω => (r ω : WithTop ℝ≥0)))
    (hBound : ∃ T : ℝ≥0, ∀ ω, r ω ≤ T)
    (hBefore : ∀ᵐ ω ∂μ, (r ω : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X n ω) :
    Section6ProjectedPrefix (hB := hB) (hBa := hBa) (hind := hind) X LP UP a b d r :=
  section6_arrayProjectedPrefix_of_rowEquations hSigma hEndpoints b hBottom hDrift d r
    A.continuous (A.bottom_equation r hr hBound hBefore)
    (fun k hk => A.upper_equation k hk r hr hBound hBefore)

end
end ExactSolIPS.Reuse
