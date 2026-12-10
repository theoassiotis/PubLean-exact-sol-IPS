module

public import InterlacingDiffusions.Stochastic.C12KilledBackwardExhaustion
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic

/-! Collision-face cutoff limits need only a compact range and a vanishing
gap. A terminal value of the reflected coordinates at a collapsing wall
is unnecessary. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace InterlacingDiffusions.Stochastic

theorem tendsto_zero_of_compact_collision_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K J : Set ℝ} (hK : IsCompact K) (hJ : IsCompact J)
    (F : ℝ → (ι → ℝ) → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (K ×ˢ pi univ (fun _ : ι => J)))
    (i j : ι) (hij : i ≠ j)
    (hZero : ∀ t ∈ K, ∀ x : ι → ℝ, (∀ k, x k ∈ J) → x i = x j → F t x = 0)
    (t : ℕ → ℝ) (x : ℕ → ι → ℝ)
    (hTrace : ∀ᶠ n in atTop, t n ∈ K ∧ ∀ k, x n k ∈ J)
    (hGap : Tendsto (fun n => dist (x n i) (x n j)) atTop (𝓝 0)) :
    Tendsto (fun n => F (t n) (x n)) atTop (𝓝 0) := by
  let D := K ×ˢ pi univ (fun _ : ι => J)
  have hD : IsCompact D := hK.prod (isCompact_univ_pi (fun _ => hJ))
  have hU := Metric.uniformContinuousOn_iff.mp (hD.uniformContinuousOn_of_continuous hF)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδF⟩ := hU ε hε
  have hNear : ∀ᶠ n in atTop, dist (x n i) (x n j) < δ :=
    hGap.eventually (Iio_mem_nhds hδ)
  filter_upwards [hTrace,hNear] with n hn hnδ
  let y := Function.update (x n) j (x n i)
  have hy (k : ι) : y k ∈ J := by
    by_cases h : k = j
    · subst k
      simpa only [y,Function.update_self] using hn.2 i
    · simpa only [y,Function.update_of_ne h] using hn.2 k
  have heq : y i = y j := by
    simp only [y,Function.update_of_ne hij,Function.update_self]
  have hD₁ : (t n,x n) ∈ D := ⟨hn.1,fun k _ => hn.2 k⟩
  have hD₂ : (t n,y) ∈ D := ⟨hn.1,fun k _ => hy k⟩
  have hd : dist (t n,x n) (t n,y) ≤ dist (x n i) (x n j) := by
    rw [Prod.dist_eq,dist_self,max_le_iff]
    refine ⟨dist_nonneg,(dist_pi_le_iff dist_nonneg).mpr ?_⟩
    intro k
    by_cases h : k = j
    · subst k
      simp only [y,Function.update_self,dist_comm (x n j) (x n i),le_rfl]
    · simp only [y,Function.update_of_ne h,dist_self,dist_nonneg]
  have h := hδF (t n,x n) hD₁ (t n,y) hD₂ (hd.trans_lt hnδ)
  simpa only [Function.uncurry,hZero (t n) hn.1 y hy heq] using h

end InterlacingDiffusions.Stochastic
