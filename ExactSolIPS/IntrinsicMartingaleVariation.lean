module

public import ExactSolIPS.IntrinsicMartingaleGrid
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Bounds for the squared-increment sums of a localized intrinsic
martingale. They provide the uniform integrability needed when taking
Taylor expansions over finer deterministic time grids. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory

open scoped NNReal Topology

namespace ExactSolIPS

variable {Ω ι : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ι mΩ}
  {M A : ι → Ω → ℝ}

private theorem grid_sq_sum_eq {x : ℕ → ℝ} (n : ℕ) :
    (∑ j ∈ Finset.range n, (x (j+1)-x j)^2) =
      (x n)^2 - (x 0)^2 - 2 * ∑ j ∈ Finset.range n, x j * (x (j+1)-x j) := by
  calc
    _ = ∑ j ∈ Finset.range n, ((x (j+1))^2 - (x j)^2 -
          2 * (x j * (x (j+1)-x j))) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_sub (fun j => (x j)^2)]

/-- A bounded continuous martingale can have unbounded squared-increment
sums on individual paths. The predictable-grid isometry gives a uniform
square-mean bound as soon as the compensator is increasing and its total
increment is bounded. Continuity is only needed for the later mesh limit. -/
theorem integral_sq_squared_grid_increments_le
    (hM : Martingale M F μ) (hA : Martingale (fun u => M u * M u - A u) F μ)
    (B : ℝ≥0) (hMBound : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (B : ℝ))
    (time : ℕ → ι) (ht : Monotone time) (n : ℕ) (C : ℝ≥0)
    (hMono : ∀ᵐ ω ∂μ, Monotone (fun j => A (time j) ω))
    (hTotal : ∀ᵐ ω ∂μ, A (time n) ω - A (time 0) ω ≤ (C : ℝ)) :
    (∫ ω, (∑ j ∈ Finset.range n, (M (time (j+1)) ω - M (time j) ω)^2)^2 ∂μ) ≤
      8*(B : ℝ)^4 + 8*(B : ℝ)^2*(C : ℝ) := by
  let Q := fun ω => ∑ j ∈ Finset.range n, (M (time (j+1)) ω - M (time j) ω)^2
  let S := fun ω => ∑ j ∈ Finset.range n, M (time j) ω * (M (time (j+1)) ω - M (time j) ω)
  have hMb (t : ι) := hMBound.mono fun _ h => h t
  have hMm (t : ι) : AEStronglyMeasurable (M t) μ :=
    ((hM.stronglyMeasurable t).mono (F.le t)).aestronglyMeasurable
  have hM₂ (t : ι) : MemLp (M t) 2 μ := MemLp.of_bound (hMm t) (B : ℝ) (hMb t)
  have hAm (t : ι) : AEStronglyMeasurable (A t) μ := by
    have he : A t = M t * M t - (M t * M t - A t) := by
      funext ω
      simp
    rw [he]
    exact ((hMm t).mul (hMm t)).sub (((hA.stronglyMeasurable t).mono (F.le t)).aestronglyMeasurable)
  have hW₂ (j : ℕ) : MemLp (M (time j) * (M (time (j+1)) - M (time j))) 2 μ :=
    memLp_two_mul_of_bound (hMm _) ((hM₂ _).sub (hM₂ _)) (B : ℝ) (hMb _)
  have hS₂ : MemLp S 2 μ := memLp_finsetSum _ (fun j _ => hW₂ j)
  have hSi : Integrable (fun ω => (S ω)^2) μ := by
    have hi : Integrable (fun ω => S ω * S ω) μ := hS₂.integrable_mul hS₂
    simpa only [pow_two] using hi
  have hQi : Integrable (fun ω => (Q ω)^2) μ := by
    apply Integrable.mono' (integrable_const (((n : ℝ)*((2 : ℝ)*(B : ℝ))^2)^2))
    · have hQm : AEStronglyMeasurable Q μ := by
        unfold Q
        exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => ((hMm _).sub (hMm _)).pow 2
      exact hQm.pow 2
    · filter_upwards [hMBound] with ω hw
      have hQ0 : 0 ≤ Q ω := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hb (j : ℕ) : (M (time (j+1)) ω - M (time j) ω)^2 ≤ ((2 : ℝ)*(B : ℝ))^2 := by
        have h := (norm_sub_le (M (time (j+1)) ω) (M (time j) ω)).trans
          (add_le_add (hw _) (hw _))
        rw [← two_mul] at h
        exact sq_le_sq.mpr (by simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2*(B : ℝ))])
      have hQ : Q ω ≤ (n : ℝ)*((2 : ℝ)*(B : ℝ))^2 := by
        calc
          _ ≤ ∑ j ∈ Finset.range n, ((2 : ℝ)*(B : ℝ))^2 := Finset.sum_le_sum fun j _ => hb j
          _ = _ := by simp
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ hQ0 hQ 2
  let D (j : ℕ) (ω : Ω) := A (time (j+1)) ω - A (time j) ω
  let V (j : ℕ) (ω : Ω) := (M (time j) ω)^2 * D j ω
  have hSum : (∫ ω, (S ω)^2 ∂μ) = ∑ j ∈ Finset.range n, ∫ ω, V j ω ∂μ :=
    integral_sq_predictable_martingale_grid hM hM₂ hA time ht (fun j => M (time j))
      (fun j => hM.stronglyMeasurable (time j)) (B : ℝ) (fun j => hMb _) n
  have hDi (j : ℕ) (hj : j ∈ Finset.range n) : Integrable (D j) μ := by
    apply Integrable.mono' (integrable_const (C : ℝ)) ((hAm _).sub (hAm _))
    filter_upwards [hMono,hTotal] with ω hω hTot
    have hjn : j+1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have h₀ : A (time j) ω ≤ A (time (j+1)) ω := hω (Nat.le_succ _)
    change ‖A (time (j+1)) ω - A (time j) ω‖ ≤ (C : ℝ)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr h₀)]
    exact (sub_le_sub (hω hjn) (hω (Nat.zero_le j))).trans hTot
  have hVi (j : ℕ) (hj : j ∈ Finset.range n) : Integrable (V j) μ := by
    apply Integrable.bdd_mul (c := (B : ℝ)^2) (hDi j hj) ((hMm _).pow 2)
    filter_upwards [hMb (time j)] with ω hw
    change ‖(M (time j) ω)^2‖ ≤ (B : ℝ)^2
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hSBound : (∫ ω, (S ω)^2 ∂μ) ≤ (B : ℝ)^2*(C : ℝ) := by
    rw [hSum, ← integral_finsetSum (Finset.range n) (fun j hj => hVi j hj)]
    have hInt : Integrable (fun ω => ∑ j ∈ Finset.range n, V j ω) μ :=
      integrable_finsetSum _ (fun j hj => hVi j hj)
    have h := integral_mono_ae hInt (integrable_const ((B : ℝ)^2*(C : ℝ))) (by
      filter_upwards [hMBound,hMono,hTotal] with ω hw hm hc
      calc
        _ ≤ ∑ j ∈ Finset.range n, (B : ℝ)^2 * D j ω := by
          apply Finset.sum_le_sum
          intro j _
          have hb : (M (time j) ω)^2 ≤ (B : ℝ)^2 := sq_le_sq.mpr (by
            simpa only [Real.norm_eq_abs, abs_of_nonneg B.coe_nonneg] using hw (time j))
          exact mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (hm (Nat.le_succ j)))
        _ = (B : ℝ)^2 * (A (time n) ω-A (time 0) ω) := by
          rw [← Finset.mul_sum]
          simp only [D]
          rw [Finset.sum_range_sub (fun j => A (time j) ω)]
        _ ≤ (B : ℝ)^2*(C : ℝ) := mul_le_mul_of_nonneg_left hc (sq_nonneg _))
    simpa using h
  have hEnv : Integrable (fun ω => 8*(B : ℝ)^4 + 8*(S ω)^2) μ :=
    (integrable_const _).add (hSi.const_mul 8)
  have hBound : ∀ᵐ ω ∂μ, (Q ω)^2 ≤ 8*(B : ℝ)^4 + 8*(S ω)^2 := by
    filter_upwards [hMBound] with ω hw
    have hs (t : ι) : (M t ω)^2 ≤ (B : ℝ)^2 := sq_le_sq.mpr (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg B.coe_nonneg] using hw t)
    let X := (M (time n) ω)^2
    let Y := (M (time 0) ω)^2
    have hX : 0 ≤ X := sq_nonneg _
    have hY : 0 ≤ Y := sq_nonneg _
    have hU : (X-Y)^2 ≤ (2*(B : ℝ)^2)^2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (by positivity : 0 ≤ 2*(B : ℝ)^2)]
      exact (abs_sub X Y).trans (by
        rw [abs_of_nonneg hX,abs_of_nonneg hY,two_mul]
        exact add_le_add (hs _) (hs _))
    have he : Q ω = X-Y-2*S ω := grid_sq_sum_eq (x := fun j => M (time j) ω) n
    rw [he]
    nlinarith [sq_nonneg (X-Y+2*S ω)]
  have hRes := integral_mono_ae hQi hEnv hBound
  have hint : (∫ ω, 8*(B : ℝ)^4 + 8*(S ω)^2 ∂μ) =
      8*(B : ℝ)^4 + 8*(∫ ω, (S ω)^2 ∂μ) := by
    rw [show (∫ ω, 8*(B : ℝ)^4 + 8*(S ω)^2 ∂μ) =
      (∫ _ : Ω, 8*(B : ℝ)^4 ∂μ) + (∫ ω, 8*(S ω)^2 ∂μ) from
      integral_add (integrable_const _) (hSi.const_mul 8)]
    have hMul : (∫ ω, 8 * (S ω)^2 ∂μ) = 8 * (∫ ω, (S ω)^2 ∂μ) :=
      integral_const_mul _ _
    rw [hMul, integral_const]
    simp
  rw [hint] at hRes
  exact hRes.trans (by nlinarith only [hSBound])


/-- A bounded pathwise vanishing mesh weight can multiply a family
whose square integrals are uniformly bounded. The product tends to zero
in first mean even when the second factor has no pathwise uniform bound. -/
theorem integral_mul_tendsto_zero_of_ae_mesh_bound
    {W Q : ℕ → Ω → ℝ}
    (hW : ∀ n, AEStronglyMeasurable (W n) μ)
    (hQ : ∀ n, MemLp (Q n) 2 μ)
    (hW0 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ W n ω)
    (hQ0 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Q n ω)
    (B K : ℝ≥0)
    (hB : ∀ n, ∀ᵐ ω ∂μ, W n ω ≤ (B : ℝ))
    (hK : ∀ n, (∫ ω, (Q n ω)^2 ∂μ) ≤ (K : ℝ))
    (hLim : ∀ᵐ ω ∂μ, Tendsto (fun n => W n ω) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, W n ω * Q n ω ∂μ) atTop (𝓝 0) := by
  have hW₂ (n : ℕ) : MemLp (W n) 2 μ := MemLp.of_bound (hW n) (B : ℝ) (by
    filter_upwards [hW0 n,hB n] with ω h0 h
    simpa only [Real.norm_of_nonneg h0] using h)
  have hMoment : Tendsto (fun n => ∫ ω, (W n ω)^2 ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (F := fun n ω => (W n ω)^2)
        (f := fun _ => (0 : ℝ)) (fun _ => (B : ℝ)^2)
        (fun n => (hW n).pow 2) (integrable_const _)
        (fun n => by
          filter_upwards [hW0 n,hB n] with ω h0 h
          change ‖(W n ω)^2‖ ≤ (B : ℝ)^2
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ h0 h 2)
        (hLim.mono fun _ h => by simpa only [zero_pow (by decide : 2 ≠ 0)] using h.pow 2)
  have hHolder : Real.HolderConjugate 2 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hBound (n : ℕ) :
      (∫ ω, W n ω * Q n ω ∂μ) ≤
        Real.sqrt (∫ ω, (W n ω)^2 ∂μ) * Real.sqrt (K : ℝ) := by
    have hWnon : 0 ≤ᵐ[μ] W n := hW0 n
    have hQnon : 0 ≤ᵐ[μ] Q n := hQ0 n
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg hHolder hWnon hQnon
      (by simpa using hW₂ n : MemLp (W n) (ENNReal.ofReal 2) μ)
      (by simpa using hQ n : MemLp (Q n) (ENNReal.ofReal 2) μ)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
    simp only [Real.rpow_two] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hK n)) (Real.sqrt_nonneg _))
  have hUpper : Tendsto (fun n => Real.sqrt (∫ ω, (W n ω)^2 ∂μ) * Real.sqrt (K : ℝ))
      atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hMoment).mul_const (Real.sqrt (K : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ))) hUpper ?_ hBound
  intro n
  apply integral_nonneg_of_ae
  filter_upwards [hW0 n,hQ0 n] with ω hw hq
  exact mul_nonneg hw hq


/-- A Taylor remainder dominated by a vanishing multiple of the squared
mesh increments tends to zero in first mean. -/
theorem integral_norm_tendsto_zero_of_mesh_remainder
    {R Q : ℕ → Ω → ℝ}
    (hR : ∀ n, AEStronglyMeasurable (R n) μ)
    (hQ : ∀ n, MemLp (Q n) 2 μ)
    (hQ0 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Q n ω)
    (B K : ℝ≥0)
    (hB : ∀ n, ∀ᵐ ω ∂μ, ‖R n ω‖ ≤ (B : ℝ)*Q n ω)
    (hK : ∀ n, (∫ ω, (Q n ω)^2 ∂μ) ≤ (K : ℝ))
    (hLim : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, ‖R n ω‖ ≤ ε * Q n ω) :
    Tendsto (fun n => ∫ ω, ‖R n ω‖ ∂μ) atTop (𝓝 0) := by
  let W (n : ℕ) (ω : Ω) := ‖R n ω‖ / (1 + Q n ω)
  let Q' (n : ℕ) (ω : Ω) := 1 + Q n ω
  have hW (n : ℕ) : AEStronglyMeasurable (W n) μ :=
    ((hR n).aemeasurable.norm.div (aemeasurable_const.add (hQ n).aemeasurable)).aestronglyMeasurable
  have hQ' (n : ℕ) : MemLp (Q' n) 2 μ := (memLp_const (1 : ℝ)).add (hQ n)
  have hQ'0 (n : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ Q' n ω :=
    (hQ0 n).mono fun _ h => (add_nonneg zero_le_one h)
  have hWeight (n : ℕ) (C : ℝ) (hC : 0 ≤ C) (ω : Ω) (hq : 0 ≤ Q n ω)
      (h : ‖R n ω‖ ≤ C * Q n ω) : W n ω ≤ C := by
    change ‖R n ω‖ / (1 + Q n ω) ≤ C
    exact (div_le_iff₀ (by linarith)).2 (h.trans (by nlinarith))
  have hW0 (n : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ W n ω := (hQ0 n).mono fun _ hq =>
    div_nonneg (norm_nonneg _) (add_nonneg zero_le_one hq)
  have hWB (n : ℕ) : ∀ᵐ ω ∂μ, W n ω ≤ (B : ℝ) := by
    filter_upwards [hQ0 n, hB n] with ω hq h
    exact hWeight n B B.coe_nonneg ω hq h
  have hK' (n : ℕ) : (∫ ω, (Q' n ω)^2 ∂μ) ≤ ((2*K+2 : ℝ≥0) : ℝ) := by
    have hQ'i : Integrable (fun ω => (Q' n ω)^2) μ := by
      exact (hQ' n).integrable_mul (hQ' n) |>.congr (ae_of_all _ (fun _ => (pow_two _).symm))
    have hQi : Integrable (fun ω => (Q n ω)^2) μ :=
      (hQ n).integrable_mul (hQ n) |>.congr (ae_of_all _ (fun _ => (pow_two _).symm))
    have hEnv : Integrable (fun ω => 2*(Q n ω)^2+2) μ :=
      (hQi.const_mul 2).add (integrable_const 2)
    have hBound := integral_mono hQ'i hEnv fun ω => by unfold Q'; nlinarith [sq_nonneg (Q n ω-1)]
    have hEq : (∫ ω, 2*(Q n ω)^2+2 ∂μ) = 2*(∫ ω, (Q n ω)^2 ∂μ)+2 := by
      calc
        _ = (∫ ω, 2*(Q n ω)^2 ∂μ) + ∫ _ : Ω, (2 : ℝ) ∂μ :=
          integral_add (hQi.const_mul 2) (integrable_const 2)
        _ = _ := by
          have hm : (∫ ω, 2*(Q n ω)^2 ∂μ) = 2*(∫ ω, (Q n ω)^2 ∂μ) := integral_const_mul _ _
          rw [hm]
          simp
    rw [hEq] at hBound
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    exact hBound.trans (by linarith [hK n])
  have hWlim : ∀ᵐ ω ∂μ, Tendsto (fun n => W n ω) atTop (𝓝 0) := by
    filter_upwards [hLim, ae_all_iff.mpr hQ0, ae_all_iff.mpr hW0] with ω hh hq hw
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hh (ε/2) (half_pos hε)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hw n)]
    exact (hWeight _ _ (half_pos hε).le ω (hq n) hn).trans_lt (half_lt_self hε)
  have h := integral_mul_tendsto_zero_of_ae_mesh_bound hW hQ' hW0 hQ'0 B (2*K+2) hWB hK' hWlim
  have he (n : ℕ) : (∫ ω, W n ω*Q' n ω ∂μ) = ∫ ω, ‖R n ω‖ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hQ0 n] with ω hq
    change ‖R n ω‖ / (1+Q n ω) * (1+Q n ω) = _
    exact div_mul_cancel₀ _ (by linarith)
  simpa only [he] using h

#print axioms integral_mul_tendsto_zero_of_ae_mesh_bound
#print axioms integral_sq_squared_grid_increments_le

end ExactSolIPS
