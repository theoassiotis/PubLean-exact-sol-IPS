module

public import ExactSolIPS.Section6InverseGeometry

/-! The nested integral over the deleted column in the proof of Lemma 6.6. -/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ExactSolIPS
noncomputable section

/-- Read column upper endpoints from the top row down. -/
def section6ColumnBounds {T : Type*} : ∀ n, (Fin n → T) → List T
  | 0, _ => []
  | n + 1, b => b (Fin.last n) :: section6ColumnBounds n (b ∘ Fin.castSucc)

@[simp] theorem length_section6ColumnBounds {T : Type*} (n : ℕ) (b : Fin n → T) :
    (section6ColumnBounds n b).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [section6ColumnBounds, ih]

theorem mem_range_of_mem_section6ColumnBounds {T : Type*} (n : ℕ) (b : Fin n → T)
    {u : T} (hu : u ∈ section6ColumnBounds n b) : u ∈ range b := by
  induction n with
  | zero => simp [section6ColumnBounds] at hu
  | succ n ih =>
    rcases List.mem_cons.mp hu with rfl | hu
    · exact mem_range_self _
    · obtain ⟨j, rfl⟩ := ih (b ∘ Fin.castSucc) hu
      exact mem_range_self j.castSucc

/-- The free entries of the deleted column with its top entry fixed at `s`. -/
def section6ColumnFibre {n : ℕ} (b : Fin n → ℝ) (s : ℝ) : Set (Fin n → ℝ) :=
  {u | ∀ i : Fin n, Fin.snoc (α := fun _ => ℝ) u s i.succ < u i ∧ u i ≤ b i}

theorem measurableSet_section6ColumnFibre {n : ℕ} (b : Fin n → ℝ) (s : ℝ) :
    MeasurableSet (section6ColumnFibre b s) := by
  have hEval (i : Fin (n + 1)) : Measurable fun u : Fin n → ℝ => Fin.snoc (α := fun _ => ℝ) u s i := by
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using measurable_const
    | cast i => simpa only [Fin.snoc_castSucc] using measurable_pi_apply i
  simp only [section6ColumnFibre, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurableSet_lt (hEval i.succ) (measurable_pi_apply i)).inter
    (measurableSet_le (measurable_pi_apply i) measurable_const)

private theorem section6ColumnFibre_subset_box {n : ℕ} (b : Fin n → ℝ) (s : ℝ) :
    section6ColumnFibre b s ⊆ pi univ (fun i => Icc s (b i)) := by
  intro u hu i _
  have hAnti : StrictAnti (Fin.snoc (α := fun _ => ℝ) u s) := Fin.strictAnti_iff_succ_lt.mpr fun j => by
    simpa only [Fin.snoc_castSucc] using (hu j).1
  have hlow := hAnti (Fin.castSucc_lt_last i)
  rw [Fin.snoc_last, Fin.snoc_castSucc] at hlow
  exact ⟨hlow.le, (hu i).2⟩

private theorem continuous_section6ColumnFibre_observable {n : ℕ} (s : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) : Continuous (fun u : Fin n → ℝ => f (Fin.snoc (α := fun _ => ℝ) u s 0)) := by
  cases n with
  | zero => simpa only [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last] using continuous_const
  | succ n =>
    rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl]
    simpa only [Fin.snoc_castSucc, comp_def] using hf.comp (continuous_apply 0)

private theorem section6ColumnFibre_snoc_iff {n : ℕ} (b : Fin (n + 1) → ℝ) (s t : ℝ)
    (u : Fin n → ℝ) : Fin.snoc (α := fun _ => ℝ) u t ∈ section6ColumnFibre b s ↔
      t ∈ Ioc s (b (Fin.last n)) ∧ u ∈ section6ColumnFibre (b ∘ Fin.castSucc) t := by
  have hLast : (Fin.last n).succ = Fin.last (n + 1) := rfl
  have hCast (i : Fin n) : (i.castSucc : Fin (n + 1)).succ = i.succ.castSucc := rfl
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · change s < t ∧ t ≤ b (Fin.last n)
      simpa only [hLast, Fin.snoc_last] using h (Fin.last n)
    · simpa only [hCast, Fin.snoc_castSucc, comp_apply] using h i.castSucc
  · rintro ⟨ht, hu⟩ i
    induction i using Fin.lastCases with
    | last => simpa only [hLast, Fin.snoc_last, mem_Ioc] using ht
    | cast i => simpa only [hCast, Fin.snoc_castSucc, comp_apply] using hu i

private theorem section6ColumnFibre_bottom_snoc {n : ℕ} (u : Fin n → ℝ) (s t : ℝ) :
    Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) u t) s 0 = Fin.snoc (α := fun _ => ℝ) u t 0 := by
  rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, Fin.snoc_castSucc]

/-- Fubini turns the deleted-column section into the exact iterated
interval integral. Antitonicity is provided by the retained interlacing array. -/
theorem integral_section6ColumnFibre_eq_nested {T : Type*} (n : ℕ) (b : Fin n → T → ℝ)
    (f : ℝ → T → ℝ) (v : T) (hf : Continuous (fun u => f u v)) (s : ℝ)
    (hB : Antitone (fun i => b i v)) (hs : ∀ i, s ≤ b i v) :
    (∫ u in section6ColumnFibre (fun i => b i v) s, f (Fin.snoc (α := fun _ => ℝ) u s 0) v
        ∂Measure.pi (fun _ : Fin n => volume)) =
      section6NestedLowerIntegral (section6ColumnBounds n b) f s v := by
  induction n generalizing s with
  | zero =>
    have hSet : section6ColumnFibre (fun i => b i v) s = univ := by
      ext u
      simp [section6ColumnFibre]
    rw [hSet, Measure.restrict_univ]
    simp only [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last, integral_const, Measure.real,
      Measure.pi_univ, Fin.prod_univ_zero, ENNReal.toReal_one, one_smul,
      section6ColumnBounds, section6NestedLowerIntegral]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    let F := (section6ColumnFibre (fun i => b i v) s).indicator (fun u => f (Fin.snoc (α := fun _ => ℝ) u s 0) v)
    have hSet := measurableSet_section6ColumnFibre (fun i => b i v) s
    have hF : Integrable F (Measure.pi (fun _ : Fin (n + 1) => volume)) := by
      rw [integrable_indicator_iff hSet]
      apply IntegrableOn.mono_set _ (section6ColumnFibre_subset_box (fun i => b i v) s)
      exact (continuous_section6ColumnFibre_observable s hf).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun i : Fin (n + 1) => isCompact_Icc)
    have hMeasure : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => volume))
        ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin n => volume)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => volume) (Fin.last n)
    have hInt : Integrable (fun z => F (e.symm z))
        ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin n => volume)) :=
      (hMeasure.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hF
    have hFun (t : ℝ) (u : Fin n → ℝ) : F (e.symm (t,u)) =
        (Ioc s (b (Fin.last n) v)).indicator
          (fun t => (section6ColumnFibre (fun i => b i.castSucc v) t).indicator
            (fun u => f (Fin.snoc (α := fun _ => ℝ) u t 0) v) u) t := by
      change F ((Fin.last n).insertNth t u) = _
      rw [Fin.insertNth_last']
      unfold F
      have he := section6ColumnFibre_snoc_iff (fun i => b i v) s t u
      by_cases ht : t ∈ Ioc s (b (Fin.last n) v)
      · by_cases hu : u ∈ section6ColumnFibre (fun i => b i.castSucc v) t
        · rw [indicator_of_mem (he.mpr ⟨ht, hu⟩), indicator_of_mem ht, indicator_of_mem hu,
            section6ColumnFibre_bottom_snoc]
        · rw [indicator_of_notMem (fun h => hu (he.mp h).2), indicator_of_mem ht, indicator_of_notMem hu]
      · rw [indicator_of_notMem (fun h => ht (he.mp h).1), indicator_of_notMem ht]
    rw [← integral_indicator hSet]
    change ∫ u, F u ∂Measure.pi (fun _ => volume) = _
    rw [← hMeasure.symm.integral_comp' F, integral_prod _ hInt]
    simp_rw [hFun]
    rw [section6ColumnBounds, section6NestedLowerIntegral, intervalIntegral.integral_of_le (hs (Fin.last n)),
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Ioc s (b (Fin.last n) v)
    · simp_rw [indicator_of_mem ht]
      rw [integral_indicator (measurableSet_section6ColumnFibre _ _)]
      exact ih (b ∘ Fin.castSucc) t (fun i j hij => hB (Fin.castSucc_le_castSucc_iff.mpr hij))
        (fun i => ht.2.trans (hB (Fin.castSucc_lt_last i).le))
    · simp_rw [indicator_of_notMem ht, integral_zero]

end
end ExactSolIPS
