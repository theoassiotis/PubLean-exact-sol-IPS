module

public import ExactSolIPS.Model
public import Mathlib.Probability.Process.HittingTime

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace ExactSolIPS

noncomputable section

/-- Scalar path exit from an open chart. The value is `⊤` if it never exits. -/
def scalarChartExit {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1)
    (U : Set ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (fun t ω => P.path t ω 0) Uᶜ 0

private theorem le_scalarChartExit {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1)
    (U : Set ℝ) (ω : Ω) (T : ℝ≥0) (h : ∀ t ≤ T, P.path t ω 0 ∈ U) :
    (T : WithTop ℝ≥0) ≤ scalarChartExit P U ω := by
  classical
  unfold scalarChartExit
  rw [hittingAfter_def]
  dsimp only
  split_ifs with hHit
  · rw [WithTop.coe_le_coe]
    refine le_csInf hHit ?_
    intro t ht
    exact le_of_not_ge (fun hle => ht.2 (h t hle))
  · exact le_top

/-- The continuous path on a finite horizon has compact image. An increasing
open cover of the physical interval therefore contains the whole segment in
one chart, making the corresponding exit times cofinal. The result uses
exactly the nonarrival assertion in `IsScalarDiffusion`. -/
theorem scalarChartExit_cofinal {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1)
    {I : Interval} {C₀ : Coefficients} {x : ℝ} (hP : IsScalarDiffusion I C₀ x P)
    (U : ℕ → Set ℝ) (hOpen : ∀ n, IsOpen (U n))
    (hMono : Monotone U) (hCover : I.carrier ⊆ ⋃ n, U n) :
    ∀ᵐ ω ∂P.law, Monotone (fun n => scalarChartExit P (U n) ω) ∧
      ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) < scalarChartExit P (U n) ω := by
  filter_upwards [P.continuous, hP.2] with ω hCont hRange
  have hC : Continuous fun t : ℝ≥0 => P.path t ω 0 := (continuous_apply (0 : Fin 1)).comp hCont
  refine ⟨fun i j hij => hittingAfter_apply_anti _ 0 ω (compl_subset_compl.mpr (hMono hij)), ?_⟩
  intro t
  let T := t + 1
  have hCompact := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image hC
  have hSub : (fun s : ℝ≥0 => P.path s ω 0) '' Icc 0 T ⊆ ⋃ n, U n := by
    rintro y ⟨s, _, rfl⟩
    exact hCover (hRange.2 s)
  have hDirected : Directed (· ⊆ ·) U := fun i j =>
    ⟨max i j, hMono (le_max_left _ _), hMono (le_max_right _ _)⟩
  obtain ⟨n, hn⟩ := hCompact.elim_directed_cover U hOpen hSub hDirected
  exact ⟨n, (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right _ zero_lt_one)).trans_le
    (le_scalarChartExit P (U n) ω T fun s hs => hn ⟨s, ⟨zero_le, hs⟩, rfl⟩)⟩

end
end ExactSolIPS
