module

public import InterlacingDiffusions.Stochastic.DualInterlacingStage
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ExhaustionKilling
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Deterministic choices used for the common autonomous stages. A strict
initial row gives a positive decreasing gap scale, and each stage has
strictly exterior finite walls still inside the physical interval. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.DualInterlacingClock

theorem exists_gapSequence {n : ℕ} {x : Fin (n+1) → ℝ} (hx : StrictMono x) :
    ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ j (i : Fin n), 2*δ j ≤ x i.succ - x i.castSucc := by
  classical
  let d (i : Fin n) := (x i.succ - x i.castSucc)/2
  let S := insert (1 : ℝ) (Finset.univ.image d)
  have hNon : S.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let δ₀ := S.min' hNon
  have hpos : 0 < δ₀ := by
    have hm := S.min'_mem hNon
    rcases Finset.mem_insert.mp hm with h | h
    · change δ₀ = 1 at h
      rw [h]
      exact zero_lt_one
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      change d i = δ₀ at hi
      rw [← hi]
      exact div_pos (sub_pos.mpr (hx i.castSucc_lt_succ)) (by norm_num)
  have hbase (i : Fin n) : 2*δ₀ ≤ x i.succ-x i.castSucc := by
    have hz : d i ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem d (Finset.mem_univ i))
    have hh := S.min'_le (d i) hz
    change δ₀ ≤ (x i.succ-x i.castSucc)/2 at hh
    linarith
  let δ (j : ℕ) : ℝ := δ₀ * (1 / ((j : ℝ)+1))
  have hmono : Antitone δ := by
    intro j k hjk
    apply mul_le_mul_of_nonneg_left _ hpos.le
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have hc : (j : ℝ) ≤ k := by exact_mod_cast hjk
    exact add_le_add_left hc 1
  refine ⟨δ,fun j => mul_pos hpos (one_div_pos.mpr (by positivity)),hmono,?_,?_⟩
  · simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ₀
  · intro j i
    have hh := hmono (Nat.zero_le j)
    have heq : δ 0 = δ₀ := by simp [δ]
    rw [heq] at hh
    exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans (hbase i)

theorem exists_stage_outerChart {n : ℕ} {I : Set ℝ} {y : Fin (n+1) → ℝ}
    (E : ∀ i, ScalarInteriorExhaustion I (y i)) {ι : Type*} [Fintype ι]
    (X₀ : ι → I) (j : ℕ) :
    ∃ L U, L < U ∧ Icc L U ⊆ I ∧
      (∀ i, Icc ((E i).lower j) ((E i).upper j) ⊆ Ioo L U) ∧
      ∀ i, (X₀ i).val ∈ Ioo L U := by
  have hab (i : Fin (n+1)) : (E i).lower j ≤ (E i).upper j :=
    (((E i).lower_initial j).trans ((E i).upper_initial j)).le
  choose l hl using fun i : Fin (n+1) => (E 0).covers ((E i).lower j)
    ((E i).inside j ⟨le_rfl,hab i⟩)
  choose r hr using fun i : Fin (n+1) => (E 0).covers ((E i).upper j)
    ((E i).inside j ⟨hab i,le_rfl⟩)
  choose p hp using fun i : ι => (E 0).covers (X₀ i).val (X₀ i).property
  let k := max (Finset.univ.sup (fun i => max (l i) (r i))) (Finset.univ.sup p)
  have hl' (i : Fin (n+1)) : l i ≤ k :=
    (le_max_left _ _).trans ((Finset.le_sup (f := fun j => max (l j) (r j)) (Finset.mem_univ i)).trans (le_max_left _ _))
  have hr' (i : Fin (n+1)) : r i ≤ k :=
    (le_max_right _ _).trans ((Finset.le_sup (f := fun j => max (l j) (r j)) (Finset.mem_univ i)).trans (le_max_left _ _))
  have hp' (i : ι) : p i ≤ k := (Finset.le_sup (f := p) (Finset.mem_univ i)).trans (le_max_right _ _)
  refine ⟨(E 0).lower k,(E 0).upper k,((E 0).lower_initial k).trans ((E 0).upper_initial k),
    (E 0).inside k,?_,fun i => ScalarStartLaw.stage_inside (hp' i) (hp i)⟩
  intro i q hq
  exact ⟨(ScalarStartLaw.stage_inside (hl' i) (hl i)).1.trans_le hq.1,
    hq.2.trans_lt (ScalarStartLaw.stage_inside (hr' i) (hr i)).2⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : Fin (n+1) → ℝ}
  {E : ∀ i, ScalarInteriorExhaustion I (x i)}
  (F : ∀ i, ScalarInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i) a b (E i))

/-- Continuous path-valued wall, with no modification on the stopped prefix. -/
def wallPath (δ : ℝ) (j : ℕ) (i : Fin (n+1)) (ω : Ω) : C(ℝ≥0,ℝ) :=
  ⟨fun t => walls F δ j t ω i,(continuous_apply i).comp (walls_continuous F δ j ω)⟩

theorem wallPath_apply (δ : ℝ) (j : ℕ) (i : Fin (n+1)) (ω : Ω) (t : ℝ≥0) :
    wallPath F δ j i ω t = walls F δ j t ω i := rfl

theorem wallPath_adapted (δ : ℝ) (j : ℕ) (i : Fin (n+1)) :
    StronglyAdapted ℱ (fun t ω => wallPath F δ j i ω t) := fun t =>
  (continuous_apply i).comp_stronglyMeasurable (walls_adapted F δ j t)

end InterlacingDiffusions.Stochastic.DualInterlacingClock
