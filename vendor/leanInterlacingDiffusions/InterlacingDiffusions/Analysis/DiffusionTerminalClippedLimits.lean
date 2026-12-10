module

public import InterlacingDiffusions.Analysis.DiffusionTerminalClippedFTC
public import InterlacingDiffusions.Analysis.ScalarDiffusionExhaustion
import Mathlib.Tactic

/-! Limits of the finite terminal-X integrals along compact intervals. -/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace InterlacingDiffusions

/-- A nested exhaustion of the scalar interior by compact intervals. -/
structure DiffusionTerminalCompactExhaustion (I : Set ℝ) where
  left : ℕ → ℝ
  right : ℕ → ℝ
  nonempty : ∀ k, left k ≤ right k
  mono : Monotone (fun k => Icc (left k) (right k))
  iUnion_eq : (⋃ k, Icc (left k) (right k)) = I

/-- The scalar lifetime exhaustion provides the very same compact cutoffs for
terminal projection. -/
def ScalarInteriorExhaustion.terminalCompactExhaustion {I : Set ℝ} {a : ℝ}
    (E : ScalarInteriorExhaustion I a) : DiffusionTerminalCompactExhaustion I where
  left := E.lower
  right := E.upper
  nonempty k := ((E.lower_initial k).trans (E.upper_initial k)).le
  mono _ _ h := Icc_subset_Icc (E.lower_antitone h) (E.upper_monotone h)
  iUnion_eq := by
    apply Subset.antisymm
    · exact iUnion_subset E.inside
    · intro u hu
      obtain ⟨k, hk⟩ := E.covers u hu
      exact mem_iUnion.mpr ⟨k, Ioo_subset_Icc_self hk⟩

namespace DiffusionTerminalCompactExhaustion

/-- The finite interval used at stage `k`. -/
def interval {I : Set ℝ} (J : DiffusionTerminalCompactExhaustion I) (k : ℕ) : Set ℝ :=
  Icc (J.left k) (J.right k)

theorem interval_subset {I : Set ℝ} (J : DiffusionTerminalCompactExhaustion I) (k : ℕ) :
    J.interval k ⊆ I := by
  exact (subset_iUnion (fun k => Icc (J.left k) (J.right k)) k).trans J.iUnion_eq.le

theorem measurableSet {I : Set ℝ} (J : DiffusionTerminalCompactExhaustion I) :
    MeasurableSet I := by
  rw [← J.iUnion_eq]
  exact MeasurableSet.iUnion (fun _ => measurableSet_Icc)

theorem eventually_mem {I : Set ℝ} (J : DiffusionTerminalCompactExhaustion I)
    {z : ℝ} (hz : z ∈ I) : ∀ᶠ k in atTop, z ∈ J.interval k := by
  rw [← J.iUnion_eq, mem_iUnion] at hz
  obtain ⟨k, hk⟩ := hz
  filter_upwards [eventually_ge_atTop k] with l hkl
  exact J.mono hkl hk

/-- Local regularity of a scalar terminal primitive along the exhaustion. -/
structure PrimitiveData {I : Set ℝ} (J : DiffusionTerminalCompactExhaustion I)
    (f G : ℝ → ℝ) : Prop where
  continuous_density : ∀ k, ContinuousOn f (J.interval k)
  continuous_primitive : ∀ k, ContinuousOn G (J.interval k)
  hasDerivAt : ∀ k, ∀ u ∈ Ioo (J.left k) (J.right k), HasDerivAt G (f u) u

theorem primitiveData_of_continuousOn {I : Set ℝ} (J : DiffusionTerminalCompactExhaustion I)
    {f G : ℝ → ℝ} (hf : ContinuousOn f I) (hG : ContinuousOn G I)
    (hD : ∀ u ∈ I, HasDerivAt G (f u) u) : J.PrimitiveData f G where
  continuous_density k := hf.mono (J.interval_subset k)
  continuous_primitive k := hG.mono (J.interval_subset k)
  hasDerivAt k u hu := hD u (J.interval_subset k (Ioo_subset_Icc_self hu))

theorem PrimitiveData.integrableOn {I : Set ℝ} {J : DiffusionTerminalCompactExhaustion I}
    {f G : ℝ → ℝ} (h : J.PrimitiveData f G) (k : ℕ) : IntegrableOn f (J.interval k) :=
  (h.continuous_density k).integrableOn_compact isCompact_Icc

end DiffusionTerminalCompactExhaustion

private theorem continuous_columnDifferences {α : Type*} {n : ℕ} :
    Continuous (columnDifferences : Matrix α (Fin (n + 1)) ℝ → Matrix α (Fin (n + 1)) ℝ) := by
  apply continuous_matrix
  intro i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa only [columnDifferences, Matrix.of_apply, Fin.cons_zero, id_eq] using
      (continuous_id.matrix_elem i 0 :
        Continuous (fun A : Matrix α (Fin (n + 1)) ℝ => A i 0))
  · simpa only [columnDifferences, Matrix.of_apply, Fin.cons_succ, id_eq, Pi.sub_def] using
      ((continuous_id.matrix_elem i j.succ).sub (continuous_id.matrix_elem i j.castSucc) :
        Continuous (fun A : Matrix α (Fin (n + 1)) ℝ => A i j.succ - A i j.castSucc))

/-- The finite unequal inverse-fibre integrals converge to the column differences of
the terminal primitive with its left limit subtracted and its total mass appended. -/
theorem tendsto_unequal_terminalIntervalIntegral_of_compact_cutoffs
    {I : Set ℝ} (J : DiffusionTerminalCompactExhaustion I) {f G : ℝ → ℝ}
    (h : J.PrimitiveData f G) {n : ℕ}
    (z : Fin n → ℝ) (hz : Monotone z) (hI : ∀ j, z j ∈ I) (j : Fin (n + 1))
    {L U : ℝ} (hL : Tendsto (fun k => G (J.left k)) atTop (𝓝 L))
    (hU : Tendsto (fun k => G (J.right k)) atTop (𝓝 U)) :
    Tendsto (fun k => ∫ u in inverseFibreInterval z j, f u ∂(volume.restrict (J.interval k)))
      atTop (𝓝 (columnDifferences
        (Matrix.of (fun _ : Unit => Fin.snoc (fun i => G (z i) - L) (U - L))) () j)) := by
  let A (k : ℕ) : Matrix Unit (Fin (n + 1)) ℝ :=
    Matrix.of (fun _ => Fin.snoc (fun i => G (z i) - G (J.left k))
      (G (J.right k) - G (J.left k)))
  let B : Matrix Unit (Fin (n + 1)) ℝ :=
    Matrix.of (fun _ => Fin.snoc (fun i => G (z i) - L) (U - L))
  have hAB : Tendsto A atTop (𝓝 B) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [A, B, Matrix.of_apply, Fin.snoc_last] using hU.sub hL
    · simpa only [A, B, Matrix.of_apply, Fin.snoc_castSucc] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => G (z j)) atTop (𝓝 (G (z j)))).sub hL
  have ht := (continuous_columnDifferences.matrix_elem () j).continuousAt.tendsto.comp hAB
  apply ht.congr'
  filter_upwards [Filter.eventually_all.mpr (fun i => J.eventually_mem (hI i))] with k hk
  exact (diffusionTerminalCDFData_of_compact (J.nonempty k)
    (h.continuous_density k) (h.continuous_primitive k) (h.hasDerivAt k)).inverse_interval z hz hk j
    |>.symm

/-- The finite equal inverse-fibre integrals require only the right primitive limit.
The original primitive normalization is retained. -/
theorem tendsto_equal_terminalIntervalIntegral_of_compact_cutoffs
    {I : Set ℝ} (J : DiffusionTerminalCompactExhaustion I) {f G : ℝ → ℝ}
    (h : J.PrimitiveData f G) {n : ℕ}
    (z : Fin n → ℝ) (hz : Monotone z) (hI : ∀ j, z j ∈ I) (j : Fin n)
    {U : ℝ} (hU : Tendsto (fun k => G (J.right k)) atTop (𝓝 U)) :
    Tendsto (fun k => ∫ u in equalInverseFibreInterval z j, f u ∂(volume.restrict (J.interval k)))
      atTop (𝓝 (((Matrix.of (fun _ : Unit => fun i => U - G (z i))) *
        suffixTransition n) () j)) := by
  let A (k : ℕ) : Matrix Unit (Fin n) ℝ := Matrix.of (fun _ i => G (J.right k) - G (z i))
  let B : Matrix Unit (Fin n) ℝ := Matrix.of (fun _ i => U - G (z i))
  have hAB : Tendsto A atTop (𝓝 B) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact hU.sub tendsto_const_nhds
  have hmul : Continuous (fun M : Matrix Unit (Fin n) ℝ => M * suffixTransition n) :=
    continuous_id.matrix_mul continuous_const
  have ht := (hmul.matrix_elem () j).continuousAt.tendsto.comp hAB
  apply ht.congr'
  filter_upwards [Filter.eventually_all.mpr (fun i => J.eventually_mem (hI i))] with k hk
  exact (diffusionTerminalRightCDFData_of_compact
    (h.continuous_density k) (h.continuous_primitive k) (h.hasDerivAt k)).equal_inverse_interval
      z hz hk j |>.symm

end InterlacingDiffusions
