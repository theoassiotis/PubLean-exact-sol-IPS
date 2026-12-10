module

public import InterlacingDiffusions.Stochastic.TerminalDensityStoppedValue
public import InterlacingDiffusions.Stochastic.TerminalDensityStieltjes
public import InterlacingDiffusions.Reflection.StieltjesStopped

/-! Terminal-density transfer of bounded continuous contact tests up to an
actual stopping time. The original martingale may be unbounded elsewhere. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory ProbabilityTheory InterlacingDiffusions.Reflection
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

private theorem tendsto_integral_stoppedStieltjes_rightMesh
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsFiniteMeasure P]
    (ρ : Ω → ℝ≥0) (k : Ω → StieltjesFunction ℝ≥0) (g : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hρT : ∀ ω, ρ ω ≤ T)
    (hk : ∀ᵐ ω ∂P, Continuous (k ω))
    (hg : ∀ᵐ ω ∂P, Continuous (fun t => g (min t (ρ ω)) ω))
    (hkm : ∀ t, StronglyMeasurable (fun ω => k ω (min t (ρ ω))))
    (hgm : ∀ t, StronglyMeasurable (fun ω => g (min t (ρ ω)) ω))
    (C D : ℝ≥0) (hC : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, |g t ω| ≤ (C : ℝ))
    (hD : ∀ᵐ ω ∂P, k ω (ρ ω)-k ω 0 ≤ (D : ℝ)) :
    Tendsto (fun n => ∫ ω, uniformStieltjesRightSum (stoppedStieltjes (k ω) (ρ ω))
      (fun t => g (min t (ρ ω)) ω) T n ∂P)
      atTop (𝓝 (∫ ω, (∫ t in Icc 0 (ρ ω), g t ω ∂(k ω).measure) ∂P)) := by
  have hMeas (n : ℕ) : StronglyMeasurable (fun ω => uniformStieltjesRightSum
      (stoppedStieltjes (k ω) (ρ ω)) (fun t => g (min t (ρ ω)) ω) T n) := by
    have hf := Finset.stronglyMeasurable_sum (Finset.range n) (f := fun i =>
      (fun ω => g (min (uniformTime T n (i+1)) (ρ ω)) ω) *
        ((fun ω => k ω (min (uniformTime T n (i+1)) (ρ ω))) -
          fun ω => k ω (min (uniformTime T n i) (ρ ω))))
      (fun i _ => (hgm _).mul ((hkm _).sub (hkm _)))
    convert hf using 1
    funext ω
    simp [uniformStieltjesRightSum,Finset.sum_apply]
  apply tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ)*(D : ℝ))
    (fun n => (hMeas n).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [hC,hD] with ω hCω hDω
    rw [Real.norm_eq_abs]
    by_cases hn : n = 0
    · subst n
      simp only [uniformStieltjesRightSum,Finset.range_zero,Finset.sum_empty,abs_zero]
      positivity
    let c (i : ℕ) := min (uniformTime T n i) (ρ ω)
    have hΔ (i : ℕ) : 0 ≤ k ω (c (i+1))-k ω (c i) :=
      sub_nonneg.mpr ((k ω).mono (min_le_min (monotone_uniformTime T n (Nat.le_succ i)) le_rfl))
    have hs : (∑ i ∈ Finset.range n, (k ω (c (i+1))-k ω (c i))) = k ω (ρ ω)-k ω 0 := by
      rw [Finset.sum_range_sub (fun i => k ω (c i))]
      have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
      simp only [c,uniformTime,div_mul_cancel₀ T hn',Nat.cast_zero,mul_zero,
        min_eq_right (hρT ω),zero_min]
    change |∑ i ∈ Finset.range n, g (c (i+1)) ω*(k ω (c (i+1))-k ω (c i))| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range n, (C : ℝ)*(k ω (c (i+1))-k ω (c i)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (hΔ i)]
        exact mul_le_mul_of_nonneg_right (hCω _ (min_le_right _ _)) (hΔ i)
      _ = (C : ℝ)*(k ω (ρ ω)-k ω 0) := by rw [← Finset.mul_sum,hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left hDω C.coe_nonneg
  · filter_upwards [hk,hg] with ω hkw hgw
    have h := tendsto_uniformStieltjesRightSum (stoppedStieltjes (k ω) (ρ ω))
      (continuous_stoppedStieltjes _ hkw _) (T := T) hgw.continuousOn
    have hEq := stieltjesPrimitive_stopped_weight (k ω) (fun t => g t ω) (ρ ω) T
    rw [min_eq_right (hρT ω)] at hEq
    change Tendsto _ atTop (𝓝 (stieltjesPrimitive (stoppedStieltjes (k ω) (ρ ω))
      (fun t => g (min t (ρ ω)) ω) T)) at h
    rwa [hEq] at h

/-- The actual stopped contact test under the terminal martingale density equals
its original-measure expectation weighted at each contact. The weight need
only be bounded and continuous on the stopped prefix, with right continuity
of the original process at the stop. -/
theorem integral_stieltjes_stopped_terminalDensity_eq_integral_weighted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} (W f : ℝ≥0 → Ω → ℝ) (hW : Martingale W ℱ P)
    (hWp : IsStronglyProgressive ℱ W) (hf : IsStronglyProgressive ℱ f)
    (k : Ω → StieltjesFunction ℝ≥0) (hk : IsStronglyProgressive ℱ (fun t ω => k ω t))
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) (hWT : 0 ≤ᵐ[P] W T)
    (hWc : ∀ᵐ ω ∂P, Continuous (fun t => W (min t (ρ ω)) ω))
    (hWr : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s => W s ω) (Ici (ρ ω)) (ρ ω))
    (hfc : ∀ᵐ ω ∂P, Continuous (fun t => f (min t (ρ ω)) ω))
    (hkc : ∀ᵐ ω ∂P, Continuous (k ω))
    (M C D : ℝ≥0) (hM : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, |W t ω| ≤ (M : ℝ))
    (hC : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, |f t ω| ≤ (C : ℝ))
    (hD : ∀ᵐ ω ∂P, k ω (ρ ω)-k ω 0 ≤ (D : ℝ)) :
    (∫ ω, (∫ t in Icc 0 (ρ ω), f t ω ∂(k ω).measure)
      ∂P.withDensity (fun ω => ENNReal.ofReal (W T ω))) =
      ∫ ω, (∫ t in Icc 0 (ρ ω), W t ω*f t ω ∂(k ω).measure) ∂P := by
  let Q := P.withDensity (fun ω => ENNReal.ofReal (W T ω))
  have hQabs : Q ≪ P := withDensity_absolutelyContinuous _ _
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal (hW.integrable T) hWT]
    exact ENNReal.ofReal_ne_top)
  let g (t : ℝ≥0) (ω : Ω) := W t ω*f t ω
  have hStop (t : ℝ≥0) : IsStoppingTime ℱ (fun ω => (min t (ρ ω) : WithTop ℝ≥0)) := by
    simpa only [WithTop.coe_min,min_comm] using hρ.min_const t
  have hEval (p : ℝ≥0 → Ω → ℝ) (hp : IsStronglyProgressive ℱ p) (t : ℝ≥0) :
      StronglyMeasurable[(hStop t).measurableSpace] (fun ω => p (min t (ρ ω)) ω) := by
    have he : stoppedValue p (fun ω => (min t (ρ ω) : WithTop ℝ≥0)) =
        (fun ω => p (min t (ρ ω)) ω) := by
      funext ω
      simp only [stoppedValue,← WithTop.coe_min,
        WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
    rw [← he]
    exact (measurable_stoppedValue hp (hStop t)).stronglyMeasurable
  have hMS (t : ℝ≥0) : (hStop t).measurableSpace ≤ mΩ :=
    (hStop t).measurableSpace_le_of_le (fun ω => WithTop.coe_le_coe.mpr (min_le_left _ _))
  have hWprefix : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ContinuousWithinAt (fun s => W s ω) (Ici t) t := by
    filter_upwards [hWc,hWr] with ω hc hr t ht
    rcases lt_or_eq_of_le ht with ht | rfl
    · apply ContinuousAt.continuousWithinAt
      apply (hc.continuousAt (x := t)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [min_eq_left (show s ≤ ρ ω from le_of_lt (mem_Iio.mp hs))]
    · exact hr
  have hgc : ∀ᵐ ω ∂P, Continuous (fun t => g (min t (ρ ω)) ω) := by
    filter_upwards [hWc,hfc] with ω hw hfω
    exact hw.mul hfω
  have hgB : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, |g t ω| ≤ ((M*C : ℝ≥0) : ℝ) := by
    filter_upwards [hM,hC] with ω hω hω' t ht
    rw [show g t ω = W t ω*f t ω by rfl,abs_mul,NNReal.coe_mul]
    exact mul_le_mul (hω t ht) (hω' t ht) (abs_nonneg _) M.coe_nonneg
  have hLeft := tendsto_integral_stoppedStieltjes_rightMesh Q ρ k f T hρT
    (hQabs.ae_le hkc) (hQabs.ae_le hfc) (fun t => (hEval _ hk t).mono (hMS t))
    (fun t => (hEval _ hf t).mono (hMS t)) C D (hQabs.ae_le hC) (hQabs.ae_le hD)
  have hRight := tendsto_integral_stoppedStieltjes_rightMesh P ρ k g T hρT hkc hgc
    (fun t => (hEval _ hk t).mono (hMS t))
    (fun t => ((hEval _ hWp t).mul (hEval _ hf t)).mono (hMS t)) (M*C) D hgB hD
  have hMesh (n : ℕ) :
      (∫ ω, uniformStieltjesRightSum (stoppedStieltjes (k ω) (ρ ω))
        (fun t => f (min t (ρ ω)) ω) T n ∂Q) =
        ∫ ω, uniformStieltjesRightSum (stoppedStieltjes (k ω) (ρ ω))
          (fun t => g (min t (ρ ω)) ω) T n ∂P := by
    let a (i : ℕ) := uniformTime T n i
    let b (i : ℕ) := uniformTime T n (i+1)
    let A (i : ℕ) (ω : Ω) := min (a i) (ρ ω)
    let B (i : ℕ) (ω : Ω) := min (b i) (ρ ω)
    let H (i : ℕ) (ω : Ω) := k ω (B i ω)-k ω (A i ω)
    have hab (i : ℕ) (ω : Ω) : A i ω ≤ B i ω :=
      min_le_min (monotone_uniformTime T n (Nat.le_succ i)) le_rfl
    have hHm (i : ℕ) : StronglyMeasurable[(hStop (b i)).measurableSpace] (H i) :=
      (hEval _ hk _).sub ((hEval _ hk _).mono ((hStop (a i)).measurableSpace_mono
        (hStop (b i)) (fun ω => WithTop.coe_le_coe.mpr (hab i ω))))
    have hTerm (i : ℕ) : ∀ᵐ ω ∂P, |H i ω| ≤ (D : ℝ) := by
      filter_upwards [hD] with ω hω
      have hpos : 0 ≤ H i ω := sub_nonneg.mpr ((k ω).mono (hab i ω))
      rw [abs_of_nonneg hpos]
      exact (sub_le_sub ((k ω).mono (min_le_right _ _)) ((k ω).mono zero_le)).trans hω
    have hFtest (i : ℕ) : ∀ᵐ ω ∂P, ‖f (B i ω) ω*H i ω‖ ≤ ((C*D : ℝ≥0) : ℝ) := by
      filter_upwards [hC,hTerm i] with ω hfω hTω
      rw [Real.norm_eq_abs,abs_mul,NNReal.coe_mul]
      exact mul_le_mul (hfω _ (min_le_right _ _)) hTω (abs_nonneg _) C.coe_nonneg
    have hGtest (i : ℕ) : ∀ᵐ ω ∂P, ‖g (B i ω) ω*H i ω‖ ≤ ((M*C : ℝ≥0) : ℝ)*(D : ℝ) := by
      filter_upwards [hgB,hTerm i] with ω hgω hTω
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hgω _ (min_le_right _ _)) hTω (abs_nonneg _) (M*C).coe_nonneg
    have hFI (i : ℕ) : Integrable (fun ω => f (B i ω) ω*H i ω) Q :=
      Integrable.of_bound (((hEval _ hf _).mul (hHm i)).mono (hMS (b i))).aestronglyMeasurable
        ((C*D : ℝ≥0) : ℝ) (hQabs.ae_le (hFtest i))
    have hGI (i : ℕ) : Integrable (fun ω => g (B i ω) ω*H i ω) P :=
      Integrable.of_bound ((((hEval _ hWp _).mul (hEval _ hf _)).mul (hHm i)).mono
        (hMS (b i))).aestronglyMeasurable (((M*C : ℝ≥0) : ℝ)*(D : ℝ)) (hGtest i)
    change (∫ ω, ∑ i ∈ Finset.range n, f (B i ω) ω*H i ω ∂Q) =
      ∫ ω, ∑ i ∈ Finset.range n, g (B i ω) ω*H i ω ∂P
    rw [integral_finsetSum _ (fun i _ => hFI i),integral_finsetSum _ (fun i _ => hGI i)]
    apply Finset.sum_congr rfl
    intro i _
    have hCont : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s => W s ω) (Ici (B i ω)) (B i ω) :=
      hWprefix.mono fun ω hω => hω _ (min_le_right _ _)
    have he := integral_terminalDensity_eq_weight_at_rightContinuous_stop W hW (B i)
      (hStop (b i)) T (fun ω => (min_le_right _ _).trans (hρT ω)) hWT hCont
      (fun ω => f (B i ω) ω*H i ω) ((hEval _ hf _).mul (hHm i)) (C*D) (hFtest i)
    simpa only [Q,g,mul_assoc] using he
  exact tendsto_nhds_unique hLeft (hRight.congr' (Eventually.of_forall fun n => (hMesh n).symm))

end InterlacingDiffusions.Stochastic
