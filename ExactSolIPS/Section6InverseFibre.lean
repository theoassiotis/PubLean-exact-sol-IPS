module

public import ExactSolIPS.Section6InverseColumn
public import ExactSolIPS.Section6InverseDensity

/-! The fixed-top fibre and first-coordinate peel in (103). -/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ExactSolIPS
noncomputable section

/-- Product reference for the lower coordinates in (103), with the top
coordinates fixed by Dirac factors. -/
def section6TopPinnedFactor {N : ℕ} (x : Fin N → ℝ) (a : ReflectedArraySite N) : Measure ℝ :=
  if h : a.1.val + 1 = N then
    Measure.dirac (x ⟨a.2.val, by have := a.2.isLt; omega⟩)
  else volume

instance instSigmaFiniteSection6TopPinnedFactor {N : ℕ} (x : Fin N → ℝ) (a : ReflectedArraySite N) :
    SigmaFinite (section6TopPinnedFactor x a) := by
  unfold section6TopPinnedFactor
  split_ifs <;> infer_instance

instance instIsLocallyFiniteSection6TopPinnedFactor {N : ℕ} (x : Fin N → ℝ) (a : ReflectedArraySite N) :
    IsLocallyFiniteMeasure (section6TopPinnedFactor x a) := by
  unfold section6TopPinnedFactor
  split_ifs <;> infer_instance

def section6FibreSet {N : ℕ} (x : Fin N → ℝ) : Set (ReflectedArray N) :=
  {A | ReflectedArrayInterlaces A ∧ reflectedArrayTop A = x}

theorem measurableSet_section6FibreSet {N : ℕ} (x : Fin N → ℝ) : MeasurableSet (section6FibreSet x) := by
  change MeasurableSet ({A | ReflectedArrayInterlaces A} ∩ {A | reflectedArrayTop A = x})
  apply (measurableSet_reflectedArrayInterlaces N).inter
  exact measurableSet_eq_fun (Measurable.of_eval (fun j => measurable_reflectedArrayRow N j))
    measurable_const

theorem section6FibreSet_subset_compact {N : ℕ} (x : Fin N → ℝ) :
    ∃ K : Set (ReflectedArray N), IsCompact K ∧ section6FibreSet x ⊆ K := by
  let R := ∏ j : Fin N, (1 + x j ^ 2)
  refine ⟨pi univ (fun _ => Icc (-R) R), isCompact_univ_pi (fun _ => isCompact_Icc), ?_⟩
  intro A hA a _
  have h := hA.1.site_one_add_sq_le a
  change 1 + A a ^ 2 ≤ ∏ j : Fin N, (1 + reflectedArrayTop A j ^ 2) at h
  rw [hA.2] at h
  have hpos : 0 ≤ R := by dsimp [R]; positivity
  change 1 + A a ^ 2 ≤ R at h
  exact ⟨by nlinarith [sq_nonneg (A a + 1)], by nlinarith [sq_nonneg (A a - 1)]⟩

/-- The integral in (103) before multiplying by the factorial and Vandermonde ratio. -/
def section6UnnormalizedFibre {N : ℕ} (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∫ A in section6FibreSet x, f (reflectedArrayEdge .up A) ∂Measure.pi (section6TopPinnedFactor x)

theorem section6ArrayTop_split_cons {N : ℕ} (A : ReflectedArray (N + 1)) :
    reflectedArrayTop A = Fin.cons (α := fun _ => ℝ) ((section6SplitColumn N A).1 (Fin.last N))
      (reflectedArrayTop (section6SplitColumn N A).2) :=
  section6ArrayRow_split_cons A (Nat.lt_succ_self N)

private theorem section6ArrayEdge_apply {N : ℕ} (A : ReflectedArray N) (i : Fin N) :
    reflectedArrayEdge .up A i = A ⟨i, Fin.last i.val⟩ := rfl

theorem continuous_section6ArrayEdge (N : ℕ) : Continuous (reflectedArrayEdge .up : ReflectedArray N → _) := by
  apply continuous_pi
  intro i
  simp_rw [section6ArrayEdge_apply]
  exact continuous_apply _

theorem section6ArrayEdge_split_cons {N : ℕ} (A : ReflectedArray (N + 1)) :
    reflectedArrayEdge .up A = Fin.cons (α := fun _ => ℝ) ((section6SplitColumn N A).1 0)
      (reflectedArrayEdge .up (section6SplitColumn N A).2) := by
  funext i
  induction i using Fin.cases with
  | zero => rw [Fin.cons_zero, section6ArrayEdge_apply, section6SplitColumn_apply_left]; rfl
  | succ i =>
    rw [Fin.cons_succ, section6ArrayEdge_apply, section6ArrayEdge_apply, section6SplitColumn_apply_tail]
    rfl

/-- The upper endpoints contributed by the retained array's left edge decrease
as its rows get longer. -/
theorem section6ColumnUpper_antitone {N : ℕ} {A : ReflectedArray N} (hA : ReflectedArrayInterlaces A) :
    Antitone (fun i : Fin N => A ⟨i, (0 : Fin (i.val + 1))⟩) := by
  cases N with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.antitone_iff_succ_le.mpr
    intro j
    have h := (hA (j.val + 1) (by omega) (by have := j.isLt; omega) 0).1.le
    rw [Fin.castSucc_zero] at h
    calc
      A ⟨j.succ, 0⟩ = reflectedArrayRow A (j.val + 2) 0 :=
        (reflectedArrayRow_site A ⟨j.succ, 0⟩).symm
      _ ≤ reflectedArrayRow A (j.val + 1) 0 := h
      _ = A ⟨j.castSucc, 0⟩ := reflectedArrayRow_site A ⟨j.castSucc, 0⟩

private theorem section6TopPinnedFactor_cons_left {N : ℕ} (s : ℝ) (x : Fin N → ℝ) (j : Fin (N + 1)) :
    section6TopPinnedFactor (Fin.cons (α := fun _ => ℝ) s x) ⟨j, 0⟩ =
      if j = Fin.last N then Measure.dirac s else volume := by
  unfold section6TopPinnedFactor
  by_cases h : j = Fin.last N
  · subst j
    rw [dite_eq_left (by simp), ite_eq_left rfl]
    rfl
  · have hj : j.val ≠ N := fun he => h (Fin.ext he)
    rw [dite_eq_right (by change ¬(j.val + 1 = N + 1); omega), ite_eq_right h]

private theorem section6TopPinnedFactor_cons_tail {N : ℕ} (s : ℝ) (x : Fin N → ℝ) (a : ReflectedArraySite N) :
    section6TopPinnedFactor (Fin.cons (α := fun _ => ℝ) s x) ⟨a.1.succ, a.2.succ⟩ = section6TopPinnedFactor x a := by
  unfold section6TopPinnedFactor
  by_cases h : a.1.val + 1 = N
  · rw [dite_eq_left (by simp only [Fin.val_succ]; omega), dite_eq_left h]
    rfl
  · rw [dite_eq_right (by simp only [Fin.val_succ]; omega), dite_eq_right h]

def section6ColumnPinnedFactor {N : ℕ} (s : ℝ) (i : Fin (N + 1)) : Measure ℝ :=
  if i = Fin.last N then Measure.dirac s else volume

instance section6ColumnPinnedFactor_sigmaFinite {N : ℕ} (s : ℝ) (i : Fin (N + 1)) :
    SigmaFinite (section6ColumnPinnedFactor s i) := by
  unfold section6ColumnPinnedFactor
  split_ifs <;> infer_instance

theorem measurePreserving_section6ColumnSnoc {N : ℕ} (s : ℝ) :
    MeasurePreserving (fun u : Fin N → ℝ => Fin.snoc (α := fun _ => ℝ) u s)
      (Measure.pi (fun _ : Fin N => volume)) (Measure.pi (section6ColumnPinnedFactor s)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)
  have he := measurePreserving_piFinSuccAbove (section6ColumnPinnedFactor s) (Fin.last N)
  have hTop : section6ColumnPinnedFactor s (Fin.last N) = Measure.dirac s := by
    simp [section6ColumnPinnedFactor]
  have hLow : (fun i : Fin N => section6ColumnPinnedFactor s ((Fin.last N).succAbove i)) =
      fun _ : Fin N => (volume : Measure ℝ) := by
    funext i
    simp [section6ColumnPinnedFactor, Fin.castSucc_lt_last i |>.ne]
  rw [hTop, hLow] at he
  have hProd : MeasurePreserving (Prod.mk s : (Fin N → ℝ) → ℝ × (Fin N → ℝ))
      (Measure.pi (fun _ : Fin N => (volume : Measure ℝ)))
      ((Measure.dirac s).prod (Measure.pi (fun _ : Fin N => (volume : Measure ℝ)))) :=
    ⟨measurable_prodMk_left, (Measure.dirac_prod s).symm⟩
  have hm := he.symm.comp hProd
  have hFun : e.symm ∘ (Prod.mk s : (Fin N → ℝ) → ℝ × (Fin N → ℝ)) =
      fun u => Fin.snoc (α := fun _ => ℝ) u s := by
    funext u
    exact Fin.insertNth_last' s u
  change MeasurePreserving (e.symm ∘ Prod.mk s) _ _ at hm
  rw [hFun] at hm
  exact hm

private theorem measurableEmbedding_section6ColumnSnoc (N : ℕ) (s : ℝ) :
    MeasurableEmbedding (fun u : Fin N → ℝ => Fin.snoc (α := fun _ => ℝ) u s) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)
  have hFun : e.symm ∘ (Prod.mk s : (Fin N → ℝ) → ℝ × (Fin N → ℝ)) =
      fun u => Fin.snoc (α := fun _ => ℝ) u s := by
    funext u
    exact Fin.insertNth_last' s u
  rw [← hFun]
  exact e.symm.measurableEmbedding.comp (measurableEmbedding_prodMk_left s)

theorem continuous_finCons {T : Type*} [TopologicalSpace T] {N : ℕ}
    {g : T → ℝ} {k : T → Fin N → ℝ} (hg : Continuous g) (hk : Continuous k) :
    Continuous (fun a => Fin.cons (α := fun _ => ℝ) (g a) (k a)) := by
  apply continuous_pi
  intro i
  induction i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hg
  | succ i => simpa only [Fin.cons_succ, comp_def] using (continuous_apply i).comp hk

/-- The exact decomposition of the fixed-top fibre into the retained fibre
and the nested leftmost-column integrals. -/
theorem section6UnnormalizedFibre_cons {N : ℕ} (f : (Fin (N + 1) → ℝ) → ℝ) (hf : Continuous f)
    (x : Fin N → ℝ) (s : ℝ) (hs : ∀ i : Fin N, i.val = 0 → s ≤ x i) :
    section6UnnormalizedFibre f (Fin.cons (α := fun _ => ℝ) s x) =
    ∫ B in section6FibreSet x,
      section6NestedLowerIntegral (section6ColumnBounds N (fun i A => A ⟨i, 0⟩))
        (fun u A => f (Fin.cons (α := fun _ => ℝ) u (reflectedArrayEdge .up A))) s B
      ∂Measure.pi (section6TopPinnedFactor x) := by
  classical
  let e := section6SplitColumn N
  let H := section6FibreSet (Fin.cons (α := fun _ => ℝ) s x)
  let G := section6FibreSet x
  let F := H.indicator (fun A => f (reflectedArrayEdge .up A))
  let μ := Measure.pi (section6ColumnPinnedFactor (N := N) s)
  let ν := Measure.pi (section6TopPinnedFactor x)
  let z (u : Fin N → ℝ) := Fin.snoc (α := fun _ => ℝ) u s
  have hMeas : MeasurePreserving e (Measure.pi (section6TopPinnedFactor (Fin.cons (α := fun _ => ℝ) s x))) (μ.prod ν) := by
    have he := measurePreserving_section6SplitColumn (section6TopPinnedFactor (Fin.cons (α := fun _ => ℝ) s x))
    simp_rw [section6TopPinnedFactor_cons_left, section6TopPinnedFactor_cons_tail] at he
    exact he
  have hInt : Integrable F (Measure.pi (section6TopPinnedFactor (Fin.cons (α := fun _ => ℝ) s x))) := by
    rw [integrable_indicator_iff (measurableSet_section6FibreSet _)]
    obtain ⟨K, hK, hHK⟩ := section6FibreSet_subset_compact (Fin.cons (α := fun _ => ℝ) s x)
    exact ((hf.comp (continuous_section6ArrayEdge _)).continuousOn.integrableOn_compact hK).mono_set hHK
  have hProd := (hMeas.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hInt
  have hSnoc : ∀ B, (∫ c, F (e.symm (c, B)) ∂μ) =
      ∫ u, F (e.symm (z u, B)) ∂Measure.pi (fun _ : Fin N => volume) := by
    intro B
    symm
    exact (measurePreserving_section6ColumnSnoc s).integral_comp
      (measurableEmbedding_section6ColumnSnoc N s) (fun c => F (e.symm (c, B)))
  have hSet (u : Fin N → ℝ) (B : ReflectedArray N) : e.symm (z u, B) ∈ H ↔
      B ∈ G ∧ u ∈ section6ColumnFibre (fun i => B ⟨i, 0⟩) s := by
    change (ReflectedArrayInterlaces (e.symm (z u, B)) ∧
      reflectedArrayTop (e.symm (z u, B)) = Fin.cons (α := fun _ => ℝ) s x) ↔ _
    rw [section6Interlaces_iff_splitColumn, section6ArrayTop_split_cons]
    change (ReflectedArrayInterlaces (e (e.symm (z u, B))).2 ∧ _ ) ∧ _ ↔ _
    rw [MeasurableEquiv.apply_symm_apply]
    change (ReflectedArrayInterlaces B ∧ Section6LeftColumnInterlaces (z u) B) ∧
      Fin.cons (α := fun _ => ℝ) (z u (Fin.last N)) (reflectedArrayTop B) = Fin.cons (α := fun _ => ℝ) s x ↔ _
    simp only [z, Fin.snoc_last]
    have hTop : Fin.cons (α := fun _ => ℝ) s (reflectedArrayTop B) = Fin.cons (α := fun _ => ℝ) s x ↔ reflectedArrayTop B = x := by
      constructor
      · intro h
        funext j
        exact congrFun h j.succ
      · rintro rfl
        rfl
    have hCol : Section6LeftColumnInterlaces (z u) B ↔
        u ∈ section6ColumnFibre (fun i => B ⟨i, 0⟩) s := by
      simp only [Section6LeftColumnInterlaces, section6ColumnFibre, mem_ofPred_eq, z, Fin.snoc_castSucc]
    rw [hTop, hCol]
    change _ ↔ (ReflectedArrayInterlaces B ∧ reflectedArrayTop B = x) ∧ _
    tauto
  have hEdge (u : Fin N → ℝ) (B : ReflectedArray N) :
      reflectedArrayEdge .up (e.symm (z u, B)) = Fin.cons (α := fun _ => ℝ) (z u 0) (reflectedArrayEdge .up B) := by
    rw [section6ArrayEdge_split_cons]
    change Fin.cons (α := fun _ => ℝ) ((e (e.symm (z u, B))).1 0) _ = _
    rw [MeasurableEquiv.apply_symm_apply]
  unfold section6UnnormalizedFibre
  rw [← integral_indicator (measurableSet_section6FibreSet _)]
  change ∫ A, F A ∂Measure.pi (section6TopPinnedFactor (Fin.cons (α := fun _ => ℝ) s x)) = _
  have hFubini := integral_prod_symm _ hProd
  simp only [comp_def] at hFubini
  rw [← hMeas.symm.integral_comp' F, hFubini]
  simp_rw [hSnoc]
  rw [← integral_indicator (measurableSet_section6FibreSet x)]
  apply integral_congr_ae
  filter_upwards with B
  by_cases hB : B ∈ G
  · rw [indicator_of_mem hB]
    have he : (fun u => F (e.symm (z u, B))) =
        (section6ColumnFibre (fun i => B ⟨i, 0⟩) s).indicator
          (fun u : Fin N → ℝ => f (Fin.cons (α := fun _ => ℝ) (z u 0) (reflectedArrayEdge .up B))) := by
      funext u
      unfold F
      rw [indicator_apply, indicator_apply, hSet u B, and_iff_right hB, hEdge]
    rw [he, integral_indicator (measurableSet_section6ColumnFibre _ _)]
    have hAnti := section6ColumnUpper_antitone hB.1
    have hu (i : Fin N) : s ≤ B ⟨i, 0⟩ := by
      have hN : 0 < N := (Nat.zero_le _).trans_lt i.isLt
      let j : Fin N := ⟨N - 1, by omega⟩
      let j₀ : Fin N := ⟨0, hN⟩
      have hTop : B ⟨j, 0⟩ = x j₀ := by
        rw [← show reflectedArrayTop B j₀ = B ⟨j, 0⟩ from
          reflectedArrayEntry_site B ⟨j, 0⟩, hB.2]
      have hij : i ≤ j := by change i.val ≤ N - 1; have := i.isLt; omega
      exact (hs j₀ rfl).trans (hTop ▸ hAnti hij)
    exact integral_section6ColumnFibre_eq_nested N (fun (i : Fin N) (A : ReflectedArray N) => A ⟨i, 0⟩)
      (fun w A => f (Fin.cons (α := fun _ => ℝ) w (reflectedArrayEdge .up A))) B
      (hf.comp (continuous_finCons continuous_id continuous_const)) s hAnti hu
  · rw [indicator_of_notMem hB]
    have he : (fun u => F (e.symm (z u, B))) = fun _ => 0 := by
      funext u
      exact indicator_of_notMem (fun h => hB ((hSet u B).mp h).1) _
    rw [he, integral_zero]

end
end ExactSolIPS
