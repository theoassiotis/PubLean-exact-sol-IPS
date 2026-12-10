module

public import ExactSolIPS.ReflectedArrayMarginal
public import ExactSolIPS.Section6InverseFTC

/-! Removing the left column of the Gelfand--Tsetlin fibre in the induction
in Lemma 6.6 of arXiv:2210.12450v2. -/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ExactSolIPS
noncomputable section

/-- Coordinates of the deleted left column and of the remaining Gelfand--Tsetlin array. -/
def section6ColumnSiteEquiv (N : ℕ) : Fin (N + 1) ⊕ ReflectedArraySite N ≃ ReflectedArraySite (N + 1) where
  toFun := Sum.elim (fun i => ⟨i, 0⟩) (fun a => ⟨a.1.succ, a.2.succ⟩)
  invFun := fun a => (Fin.cases (motive := fun r => Fin (r.val + 1) → Fin (N + 1) ⊕ ReflectedArraySite N)
    (fun _ => .inl 0) (fun i => Fin.cases (.inl i.succ) (fun j => .inr ⟨i, j⟩)) a.1) a.2
  left_inv := by
    intro a
    rcases a with i | ⟨i,j⟩
    · induction i using Fin.cases <;> rfl
    · rfl
  right_inv := by
    rintro ⟨r,c⟩
    induction r using Fin.cases with
    | zero =>
      have h : c = 0 := by
        apply Fin.ext
        have hc := c.isLt
        change c.val < 1 at hc
        change c.val = 0
        omega
      rw [h]
      rfl
    | succ i => induction c using Fin.cases <;> rfl

/-- A triangular array separated into its first column and the retained array. -/
def section6SplitColumn (N : ℕ) :
    ReflectedArray (N + 1) ≃ᵐ ((Fin (N + 1) → ℝ) × ReflectedArray N) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (section6ColumnSiteEquiv N).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))

theorem section6SplitColumn_apply_left {N : ℕ} (A : ReflectedArray (N + 1)) (i : Fin (N + 1)) :
    (section6SplitColumn N A).1 i = A ⟨i, 0⟩ := by
  induction i using Fin.cases <;> rfl

theorem section6SplitColumn_apply_tail {N : ℕ} (A : ReflectedArray (N + 1)) (i : ReflectedArraySite N) :
    (section6SplitColumn N A).2 i = A ⟨i.1.succ, i.2.succ⟩ := by
  rfl

theorem section6SplitColumn_symm_apply_left {N : ℕ} (z : Fin (N + 1) → ℝ) (B : ReflectedArray N)
    (i : Fin (N + 1)) : (section6SplitColumn N).symm (z, B) ⟨i, 0⟩ = z i := by
  rw [← section6SplitColumn_apply_left ((section6SplitColumn N).symm (z, B)) i,
    MeasurableEquiv.apply_symm_apply]

theorem section6SplitColumn_symm_apply_tail {N : ℕ} (z : Fin (N + 1) → ℝ) (B : ReflectedArray N)
    (i : ReflectedArraySite N) : (section6SplitColumn N).symm (z, B) ⟨i.1.succ, i.2.succ⟩ = B i := by
  rw [← section6SplitColumn_apply_tail ((section6SplitColumn N).symm (z, B)) i,
    MeasurableEquiv.apply_symm_apply]

/-- The change of variables used to make the deleted-column variables the inner
integral. `μ` may pin the top sites by Dirac as in (103). -/
theorem measurePreserving_section6SplitColumn {N : ℕ}
    (μ : ReflectedArraySite (N + 1) → Measure ℝ) [∀ a, SigmaFinite (μ a)] :
    MeasurePreserving (section6SplitColumn N) (Measure.pi μ)
      ((Measure.pi fun i => μ ⟨i, 0⟩).prod (Measure.pi fun i : ReflectedArraySite N =>
        μ ⟨i.1.succ, i.2.succ⟩)) := by
  let ν := fun i => μ (section6ColumnSiteEquiv N i)
  have h := (measurePreserving_piCongrLeft ν (section6ColumnSiteEquiv N).symm)
  have he : (fun i => ν ((section6ColumnSiteEquiv N).symm i)) = μ := by
    funext i
    rw [show ν ((section6ColumnSiteEquiv N).symm i) = μ
      ((section6ColumnSiteEquiv N) ((section6ColumnSiteEquiv N).symm i)) from rfl,
      Equiv.apply_symm_apply]
  rw [he] at h
  exact (measurePreserving_sumPiEquivProdPi ν).comp h

/-- The removed column has a nested sequence of intervals, one per lower row. -/
def Section6LeftColumnInterlaces {N : ℕ} (z : Fin (N + 1) → ℝ) (B : ReflectedArray N) : Prop :=
  ∀ j : Fin N, z j.succ < z j.castSucc ∧ z j.castSucc ≤ B ⟨j, 0⟩

private theorem section6ArrayRow_split_left {N : ℕ} (A : ReflectedArray (N + 1))
    (j : Fin (N + 1)) : reflectedArrayRow A (j.val + 1) 0 = (section6SplitColumn N A).1 j := by
  rw [section6SplitColumn_apply_left]
  exact reflectedArrayRow_site A ⟨j, 0⟩

private theorem section6ArrayRow_split_tail {N : ℕ} (A : ReflectedArray (N + 1))
    (j : Fin N) (i : Fin (j.val + 1)) :
    reflectedArrayRow A (j.val + 2) i.succ =
      reflectedArrayRow (section6SplitColumn N A).2 (j.val + 1) i := by
  calc
    reflectedArrayRow A (j.val + 2) i.succ = A ⟨j.succ, i.succ⟩ :=
      reflectedArrayRow_site A ⟨j.succ, i.succ⟩
    _ = (section6SplitColumn N A).2 ⟨j, i⟩ := (section6SplitColumn_apply_tail A ⟨j, i⟩).symm
    _ = _ := (reflectedArrayRow_site (section6SplitColumn N A).2 ⟨j, i⟩).symm

theorem section6ArrayRow_split_cons {N : ℕ} (A : ReflectedArray (N + 1)) {m : ℕ} (hm : m < N + 1) :
    reflectedArrayRow A (m + 1) = Fin.cons ((section6SplitColumn N A).1 ⟨m, hm⟩)
      (reflectedArrayRow (section6SplitColumn N A).2 m) := by
  funext i
  induction i using Fin.cases with
  | zero => exact section6ArrayRow_split_left A ⟨m, hm⟩
  | succ i =>
    cases m with
    | zero => exact Fin.elim0 i
    | succ n => exact section6ArrayRow_split_tail A ⟨n, by omega⟩ i

private theorem twoRowInterlaces_cons_cons {n : ℕ} (a : Fin n → ℝ) (b : Fin (n + 1) → ℝ)
    (x y : ℝ) : TwoRowInterlaces (Fin.cons x a) (Fin.cons y b) ↔
      (y < x ∧ x ≤ b 0) ∧ TwoRowInterlaces a b := by
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ] using h 0
    · simpa only [← Fin.succ_castSucc, Fin.cons_succ] using h i.succ
  · rintro ⟨h₀, h⟩ i
    induction i using Fin.cases with
    | zero => simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ] using h₀
    | succ i => simpa only [← Fin.succ_castSucc, Fin.cons_succ] using h i

/-- Exact split of the half-open inequalities of (46), preserving the strict
lower and weak upper endpoint of every deleted-column interval. -/
theorem section6Interlaces_iff_splitColumn {N : ℕ} (A : ReflectedArray (N + 1)) :
    ReflectedArrayInterlaces A ↔ ReflectedArrayInterlaces (section6SplitColumn N A).2 ∧
      Section6LeftColumnInterlaces (section6SplitColumn N A).1 (section6SplitColumn N A).2 := by
  let B := (section6SplitColumn N A).2
  let z := (section6SplitColumn N A).1
  have hPair (j : Fin N) : TwoRowInterlaces (reflectedArrayRow A (j.val + 1))
      (reflectedArrayRow A (j.val + 2)) ↔
      (z j.succ < z j.castSucc ∧ z j.castSucc ≤ B ⟨j, 0⟩) ∧
        TwoRowInterlaces (reflectedArrayRow B j.val) (reflectedArrayRow B (j.val + 1)) := by
    rw [section6ArrayRow_split_cons A (m := j.val) j.castSucc.isLt,
      section6ArrayRow_split_cons A (m := j.val + 1) j.succ.isLt]
    change TwoRowInterlaces (Fin.cons (z j.castSucc) (reflectedArrayRow B j.val))
      (Fin.cons (z j.succ) (reflectedArrayRow B (j.val + 1))) ↔ _
    rw [twoRowInterlaces_cons_cons]
    rw [show reflectedArrayRow B (j.val + 1) 0 = B ⟨j, 0⟩ from reflectedArrayRow_site B ⟨j, 0⟩]
  constructor
  · intro h
    constructor
    · intro m hm hmN
      exact ((hPair ⟨m, hmN⟩).mp (h (m + 1) (by omega) (by omega))).2
    · intro j
      exact ((hPair j).mp (h (j.val + 1) (by omega) (by have := j.isLt; omega))).1
  · rintro ⟨hTail, hLeft⟩ m hm hmN
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    let j : Fin N := ⟨n, by omega⟩
    apply (hPair j).mpr
    refine ⟨hLeft j, ?_⟩
    by_cases hn : n = 0
    · subst n
      exact fun i => Fin.elim0 i
    · exact hTail n (by omega) (by omega)

end
end ExactSolIPS
