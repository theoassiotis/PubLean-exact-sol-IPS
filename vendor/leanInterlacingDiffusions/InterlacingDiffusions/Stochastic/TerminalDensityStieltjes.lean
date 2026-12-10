module

public import InterlacingDiffusions.Stochastic.FiniteHorizonBayesMartingale
public import InterlacingDiffusions.Reflection.StieltjesMesh
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Move the terminal martingale density into a bounded localized contact
integral against an actual adapted Stieltjes push. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory

namespace InterlacingDiffusions.Reflection

/-- The right-point mesh uses an earlier measurable weight at the same
time as the increment becomes measurable. -/
def uniformStieltjesRightSum (k : StieltjesFunction ℝ≥0) (f : ℝ≥0 → ℝ)
    (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, f (uniformTime T n (i+1)) *
    (k (uniformTime T n (i+1))-k (uniformTime T n i))

private theorem sum_uniformStieltjesIncrements (k : StieltjesFunction ℝ≥0)
    (T : ℝ≥0) {n : ℕ} (hn : n ≠ 0) :
    (∑ i ∈ Finset.range n, (k (uniformTime T n (i+1))-k (uniformTime T n i))) = k T-k 0 := by
  rw [Finset.sum_range_sub (fun i => k (uniformTime T n i))]
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  simp only [uniformTime,div_mul_cancel₀ T hn',Nat.cast_zero,mul_zero]

private theorem abs_uniformStieltjesRightSum_le
    (k : StieltjesFunction ℝ≥0) (f : ℝ≥0 → ℝ) (T : ℝ≥0) (n : ℕ)
    {C D : ℝ≥0} (hf : ∀ t ≤ T, |f t| ≤ (C : ℝ)) (hk : k T-k 0 ≤ (D : ℝ)) :
    |uniformStieltjesRightSum k f T n| ≤ (C : ℝ)*(D : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp only [uniformStieltjesRightSum,Finset.range_zero,Finset.sum_empty,abs_zero]
    positivity
  unfold uniformStieltjesRightSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range n, (C : ℝ) *
        (k (uniformTime T n (i+1))-k (uniformTime T n i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hΔ := sub_nonneg.mpr (k.mono (monotone_uniformTime T n (Nat.le_succ i)))
      rw [abs_mul,abs_of_nonneg hΔ]
      exact mul_le_mul_of_nonneg_right (hf _ (uniformTime_mem T
        (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).2) hΔ
    _ = (C : ℝ)*(k T-k 0) := by rw [← Finset.mul_sum,sum_uniformStieltjesIncrements k T hn]
    _ ≤ _ := mul_le_mul_of_nonneg_left hk C.coe_nonneg

/-- The right-point sums recover the actual continuous Stieltjes primitive. -/
theorem tendsto_uniformStieltjesRightSum (k : StieltjesFunction ℝ≥0) (hk : Continuous k)
    {f : ℝ≥0 → ℝ} {T : ℝ≥0} (hf : ContinuousOn f (Icc 0 T)) :
    Tendsto (uniformStieltjesRightSum k f T) atTop
      (𝓝 (∫ t in Icc 0 T, f t ∂k.measure)) := by
  let V := k T-k 0
  have hV : 0 ≤ V := sub_nonneg.mpr (k.mono zero_le)
  have hDiff : Tendsto (fun n => uniformStieltjesRightSum k f T n - uniformStieltjesSum k f T n)
      atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    let η : ℝ := ε/(V+1)
    have hη : 0 < η := div_pos hε (by linarith)
    obtain ⟨δ,hδ,hcontrol⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).eventually (gt_mem_nhds hδ))
    refine ⟨max N 1,fun n hn => ?_⟩
    have hn0 : n ≠ 0 := by omega
    rw [Real.dist_eq,sub_zero,uniformStieltjesRightSum,uniformStieltjesSum,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ Finset.range n, |f (uniformTime T n (i+1)) *
            (k (uniformTime T n (i+1))-k (uniformTime T n i)) -
          f (uniformTime T n i) * (k (uniformTime T n (i+1))-k (uniformTime T n i))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, η*(k (uniformTime T n (i+1))-k (uniformTime T n i)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hΔ := sub_nonneg.mpr (k.mono (monotone_uniformTime T n (Nat.le_succ i)))
        have hd : dist (uniformTime T n (i+1)) (uniformTime T n i) < δ := by
          rw [uniformTime_dist]
          exact hN n (le_of_max_le_left hn)
        have he := (hcontrol _ (uniformTime_mem T (Nat.succ_le_of_lt hi')) _
          (uniformTime_mem T hi'.le) hd).le
        rw [← sub_mul,abs_mul,abs_of_nonneg hΔ]
        exact mul_le_mul_of_nonneg_right (by simpa only [Real.dist_eq] using he) hΔ
      _ = η*V := by rw [← Finset.mul_sum,sum_uniformStieltjesIncrements k T hn0]
      _ < ε := by
        have he : η*(V+1) = ε := div_mul_cancel₀ _ (by linarith)
        nlinarith
  have h := (tendsto_uniformStieltjesSum k hk hf).add hDiff
  rw [add_zero] at h
  exact h.congr' (Eventually.of_forall fun n => by ring)

end InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

open InterlacingDiffusions.Reflection

private theorem tendsto_integral_uniformStieltjesRightSum
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsFiniteMeasure P]
    (k : Ω → StieltjesFunction ℝ≥0) (g : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hk : ∀ᵐ ω ∂P, Continuous (k ω)) (hg : ∀ᵐ ω ∂P, Continuous (fun t => g t ω))
    (hkm : ∀ t, StronglyMeasurable (fun ω => k ω t)) (hgm : ∀ t, StronglyMeasurable (g t))
    (C D : ℝ≥0) (hC : ∀ᵐ ω ∂P, ∀ t ≤ T, |g t ω| ≤ (C : ℝ))
    (hD : ∀ᵐ ω ∂P, k ω T-k ω 0 ≤ (D : ℝ)) :
    Tendsto (fun n => ∫ ω, uniformStieltjesRightSum (k ω) (fun t => g t ω) T n ∂P)
      atTop (𝓝 (∫ ω, (∫ t in Icc 0 T, g t ω ∂(k ω).measure) ∂P)) := by
  have hMeas (n : ℕ) :
      StronglyMeasurable (fun ω => uniformStieltjesRightSum (k ω) (fun t => g t ω) T n) := by
    have hf := Finset.stronglyMeasurable_sum (Finset.range n) (f := fun i =>
      (g (uniformTime T n (i+1))) *
        ((fun ω => k ω (uniformTime T n (i+1))) - fun ω => k ω (uniformTime T n i)))
      (fun i _ => (hgm _).mul ((hkm _).sub (hkm _)))
    convert hf using 1
    funext ω
    simp [uniformStieltjesRightSum,Finset.sum_apply]
  apply tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ)*(D : ℝ))
    (fun n => (hMeas n).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [hC,hD] with ω hCω hDω
    simpa only [Real.norm_eq_abs] using abs_uniformStieltjesRightSum_le
      (k ω) (fun t => g t ω) T n hCω hDω
  · filter_upwards [hk,hg] with ω hkw hgw
    exact tendsto_uniformStieltjesRightSum (k ω) hkw hgw.continuousOn

/-- For a bounded localized adapted continuous push, its weighted contact
integral under the original measure equals the actual unweighted contact
integral under the terminal martingale density. -/
theorem integral_stieltjes_terminalDensity_eq_integral_weighted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} (W f : ℝ≥0 → Ω → ℝ) (hW : Martingale W ℱ P)
    (hf : StronglyAdapted ℱ f) (k : Ω → StieltjesFunction ℝ≥0)
    (hk : StronglyAdapted ℱ (fun t ω => k ω t)) (T : ℝ≥0) (hWT : 0 ≤ᵐ[P] W T)
    (hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω))
    (hfc : ∀ᵐ ω ∂P, Continuous (fun t => f t ω))
    (hkc : ∀ᵐ ω ∂P, Continuous (k ω))
    (M C D : ℝ≥0)
    (hM : ∀ᵐ ω ∂P, ∀ t ≤ T, |W t ω| ≤ (M : ℝ))
    (hC : ∀ᵐ ω ∂P, ∀ t ≤ T, |f t ω| ≤ (C : ℝ))
    (hD : ∀ᵐ ω ∂P, k ω T-k ω 0 ≤ (D : ℝ)) :
    (∫ ω, (∫ t in Icc 0 T, f t ω ∂(k ω).measure)
      ∂P.withDensity (fun ω => ENNReal.ofReal (W T ω))) =
      ∫ ω, (∫ t in Icc 0 T, W t ω*f t ω ∂(k ω).measure) ∂P := by
  let Q := P.withDensity (fun ω => ENNReal.ofReal (W T ω))
  have hQabs : Q ≪ P := withDensity_absolutelyContinuous _ _
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal (hW.integrable T) hWT]
    exact ENNReal.ofReal_ne_top)
  let g (t : ℝ≥0) (ω : Ω) := W t ω*f t ω
  have hgm : StronglyAdapted ℱ g := fun t => (hW.stronglyMeasurable t).mul (hf t)
  have hgc : ∀ᵐ ω ∂P, Continuous (fun t => g t ω) := by
    filter_upwards [hWc,hfc] with ω hw hfω
    exact hw.mul hfω
  have hgB : ∀ᵐ ω ∂P, ∀ t ≤ T, |g t ω| ≤ ((M*C : ℝ≥0) : ℝ) := by
    filter_upwards [hM,hC] with ω hω hω' t ht
    rw [show g t ω = W t ω*f t ω by rfl,abs_mul,NNReal.coe_mul]
    exact mul_le_mul (hω t ht) (hω' t ht) (abs_nonneg _) M.coe_nonneg
  have hLeft := tendsto_integral_uniformStieltjesRightSum Q k f T
    (hQabs.ae_le hkc) (hQabs.ae_le hfc) (fun t => (hk t).mono (ℱ.le t))
    (fun t => (hf t).mono (ℱ.le t)) C D (hQabs.ae_le hC) (hQabs.ae_le hD)
  have hRight := tendsto_integral_uniformStieltjesRightSum P k g T
    hkc hgc (fun t => (hk t).mono (ℱ.le t)) (fun t => (hgm t).mono (ℱ.le t)) (M*C) D hgB hD
  have hMesh (n : ℕ) :
      (∫ ω, uniformStieltjesRightSum (k ω) (fun t => f t ω) T n ∂Q) =
        ∫ ω, uniformStieltjesRightSum (k ω) (fun t => g t ω) T n ∂P := by
    let a (i : ℕ) := uniformTime T n i
    let b (i : ℕ) := uniformTime T n (i+1)
    let H (i : ℕ) (ω : Ω) := k ω (b i)-k ω (a i)
    have hab (i : ℕ) : a i ≤ b i := monotone_uniformTime T n (Nat.le_succ i)
    have hb (i : ℕ) (hi : i ∈ Finset.range n) : b i ≤ T :=
      (uniformTime_mem T (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).2
    have hHm (i : ℕ) : StronglyMeasurable[ℱ (b i)] (H i) :=
      (hk _).sub ((hk _).mono (ℱ.mono (hab i)))
    have hTerm (i : ℕ) (hi : i ∈ Finset.range n) :
        ∀ᵐ ω ∂P, |H i ω| ≤ (D : ℝ) := by
      filter_upwards [hD] with ω hω
      have hpos : 0 ≤ H i ω := sub_nonneg.mpr ((k ω).mono (hab i))
      rw [abs_of_nonneg hpos]
      exact (sub_le_sub ((k ω).mono (hb i hi)) ((k ω).mono zero_le)).trans hω
    have hFtest (i : ℕ) (hi : i ∈ Finset.range n) :
        ∀ᵐ ω ∂P, ‖f (b i) ω*H i ω‖ ≤ (C : ℝ)*(D : ℝ) := by
      filter_upwards [hC,hTerm i hi] with ω hfω hTω
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hfω _ (hb i hi)) hTω (abs_nonneg _) C.coe_nonneg
    have hGtest (i : ℕ) (hi : i ∈ Finset.range n) :
        ∀ᵐ ω ∂P, ‖g (b i) ω*H i ω‖ ≤ ((M*C : ℝ≥0) : ℝ)*(D : ℝ) := by
      filter_upwards [hgB,hTerm i hi] with ω hgω hTω
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hgω _ (hb i hi)) hTω (abs_nonneg _) (M*C).coe_nonneg
    have hFI (i : ℕ) (hi : i ∈ Finset.range n) : Integrable (fun ω => f (b i) ω*H i ω) Q :=
      Integrable.of_bound (((hf _).mul (hHm i)).mono (ℱ.le (b i))).aestronglyMeasurable
        ((C : ℝ)*(D : ℝ)) (hQabs.ae_le (hFtest i hi))
    have hGI (i : ℕ) (hi : i ∈ Finset.range n) : Integrable (fun ω => g (b i) ω*H i ω) P :=
      Integrable.of_bound (((hgm _).mul (hHm i)).mono (ℱ.le (b i))).aestronglyMeasurable
        (((M*C : ℝ≥0) : ℝ)*(D : ℝ)) (hGtest i hi)
    change (∫ ω, ∑ i ∈ Finset.range n, f (b i) ω*H i ω ∂Q) =
      ∫ ω, ∑ i ∈ Finset.range n, g (b i) ω*H i ω ∂P
    rw [integral_finsetSum _ hFI,integral_finsetSum _ hGI]
    apply Finset.sum_congr rfl
    intro i hi
    have he := setIntegral_terminalDensity_eq_weight_at_time hW (hb i hi) hWT
      ((hf _).mul (hHm i)) (hFtest i hi) (A := univ) MeasurableSet.univ
    simpa only [setIntegral_univ,Q,g,Pi.mul_apply,mul_assoc] using he
  exact tendsto_nhds_unique hLeft (hRight.congr' (Eventually.of_forall fun n => (hMesh n).symm))

end InterlacingDiffusions.Stochastic
