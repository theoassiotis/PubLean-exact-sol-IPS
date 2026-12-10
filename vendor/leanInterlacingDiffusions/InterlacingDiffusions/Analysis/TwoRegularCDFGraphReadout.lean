module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A pointwise limit of representatives identifies the actual speed-space
limit of the Neumann graph approximants. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace InterlacingDiffusions.Analysis

/-- A norm-convergent sequence of L² classes has the almost-everywhere
representative determined by the pointwise limit of its actual functions. -/
theorem ae_eq_of_L2_tendsto_and_rep_tendsto {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] {μ : Measure X} (f : ℕ → Lp V 2 μ) (g : Lp V 2 μ)
    (F : ℕ → X → V) (G : X → V)
    (hf : Tendsto f atTop (𝓝 g)) (hRep : ∀ n, (fun x => f n x) =ᵐ[μ] F n)
    (hG : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    (fun x => g x) =ᵐ[μ] G := by
  obtain ⟨m,hm,hLim⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  filter_upwards [hLim, hG, ae_all_iff.mpr hRep] with x hx hx' hp
  have h₁ : Tendsto (fun n => f (m n) x) atTop (𝓝 (g x)) := hx
  have h₂ : Tendsto (fun n => f (m n) x) atTop (𝓝 (G x)) :=
    (hx'.comp hm.tendsto_atTop).congr (fun n => (hp (m n)).symm)
  exact tendsto_nhds_unique h₁ h₂

end InterlacingDiffusions.Analysis
