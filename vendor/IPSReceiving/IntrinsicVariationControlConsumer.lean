import IntrinsicMixedVariationConsumer

/-! Finite variation bounds that survive arbitrary deterministic time shifts.
A compact localization bounds the total variation on each chronological grid. -/

open Filter Function MeasureTheory Set LaguerreGeneral.Internal
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A uniform pathwise finite-variation bound on every chronological grid. -/
def HasBoundedMeshVariation (μ : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (D : ℝ≥0) : Prop :=
  ∀ᵐ ω ∂μ, ∀ (q : ℕ → ℝ≥0), Monotone q → ∀ n,
    (∑ j ∈ Finset.range n, |X (q (j+1)) ω - X (q j) ω|) ≤ (D:ℝ)

theorem HasBoundedMeshVariation.shift {X : ℝ≥0 → Ω → ℝ} {D : ℝ≥0}
    (hX : HasBoundedMeshVariation μ X D) (s : ℝ≥0) :
    HasBoundedMeshVariation μ (fun t ω => X (s+t) ω - X s ω) D := by
  filter_upwards [hX] with ω h q hq n
  have hq' : Monotone (fun j => s+q j) := fun _ _ hij => add_le_add_right (hq hij) s
  simpa only [sub_sub_sub_cancel_right] using h (fun j => s+q j) hq' n

theorem HasBoundedMeshVariation.add {X Y : ℝ≥0 → Ω → ℝ} {D E : ℝ≥0}
    (hX : HasBoundedMeshVariation μ X D) (hY : HasBoundedMeshVariation μ Y E) :
    HasBoundedMeshVariation μ (X+Y) (D+E) := by
  filter_upwards [hX,hY] with ω hX hY q hq n
  calc
    _ ≤ ∑ j ∈ Finset.range n,
        (|X (q (j+1)) ω - X (q j) ω|+|Y (q (j+1)) ω - Y (q j) ω|) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [Pi.add_apply]
      rw [show X (q (j+1)) ω + Y (q (j+1)) ω - (X (q j) ω+Y (q j) ω) =
        (X (q (j+1)) ω - X (q j) ω) + (Y (q (j+1)) ω - Y (q j) ω) by ring]
      exact abs_add_le _ _
    _ ≤ _ := by rw [Finset.sum_add_distrib,NNReal.coe_add]; exact add_le_add (hX q hq n) (hY q hq n)

theorem HasBoundedMeshVariation.neg {X : ℝ≥0 → Ω → ℝ} {D : ℝ≥0}
    (hX : HasBoundedMeshVariation μ X D) : HasBoundedMeshVariation μ (-X) D := by
  filter_upwards [hX] with ω h q hq n
  simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm (X (q _) ω) (X (q _) ω)] using h q hq n

theorem HasBoundedMeshVariation.of_monotone {X : ℝ≥0 → Ω → ℝ} {D : ℝ≥0}
    (hX : ∀ᵐ ω ∂μ, Monotone (X · ω) ∧ ∀ t, X t ω - X 0 ω ≤ (D:ℝ)) :
    HasBoundedMeshVariation μ X D := by
  filter_upwards [hX] with ω h q hq n
  have hMono (j : ℕ) : 0 ≤ X (q (j+1)) ω-X (q j) ω :=
    sub_nonneg.mpr (h.1 (hq (Nat.le_succ _)))
  simp only [abs_of_nonneg (hMono _)]
  have he := Finset.sum_range_sub (fun j => X (q j) ω) n
  rw [he]
  exact (sub_le_sub_left (h.1 bot_le) (X (q n) ω)).trans (h.2 _)

theorem HasBoundedMeshVariation.square_le {X : ℝ≥0 → Ω → ℝ} {D : ℝ≥0}
    (hX : HasBoundedMeshVariation μ X D) (T : ℝ≥0) (n : ℕ) :
    ∀ᵐ ω ∂μ, uniformMeshSquare X T n ω ≤ ((D^2 : ℝ≥0):ℝ) := by
  filter_upwards [hX] with ω h
  simpa only [uniformMeshSquare,NNReal.coe_pow] using uniformQuadraticSum_le_of_variationBound X T n ω D
    (h (uniformItoTime T n) (uniformItoTime_mono T n) (n+1))

/-- Under a continuous modification, the squared increments of a
finite-variation path vanish along the actual sequence of uniform meshes. -/
theorem HasBoundedMeshVariation.square_tendsto_zero {X : ℝ≥0 → Ω → ℝ} {D : ℝ≥0}
    (hX : HasBoundedMeshVariation μ X D) (hXc : ∀ᵐ ω ∂μ, Continuous (X · ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => uniformMeshSquare X T n ω) atTop (𝓝 0) := by
  filter_upwards [hX,hXc] with ω h hc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(D+1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [uniformPathIncrements_eventually_small X T ω hc δ hδ] with n hn
  rw [Real.dist_eq, sub_zero,abs_of_nonneg (uniformMeshSquare_nonneg X T n ω)]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), δ * |uniformMeshIncrement X T n j ω| := by
      unfold uniformMeshSquare brownianQuadraticSum
      apply Finset.sum_le_sum
      intro j hj
      have hsmall := (hn j (Finset.mem_range.mp hj)).le
      rw [dist_comm,Real.dist_eq] at hsmall
      change (uniformMeshIncrement X T n j ω)^2 ≤ _
      rw [← sq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right hsmall (abs_nonneg _)
    _ ≤ δ * (D:ℝ) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h (uniformItoTime T n) (uniformItoTime_mono T n) (n+1)) hδ.le
    _ < ε := by
      unfold δ
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith only [hε]

#print axioms HasBoundedMeshVariation.square_tendsto_zero

end ExactSolIPS
