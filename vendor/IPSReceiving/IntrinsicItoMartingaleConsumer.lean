import IntrinsicItoMeshConsumer

/-! A bounded real intrinsic martingale with an absolutely continuous
compensator satisfies the scalar C² Dynkin identity on earlier events. -/

open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem indicatorBound {Z : Ω → ℝ} (U : Set Ω) (B : ℝ≥0)
    (hZ : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ (B : ℝ)) :
    ∀ᵐ ω ∂μ, ‖U.indicator Z ω‖ ≤ (B : ℝ) := by
  filter_upwards [hZ] with ω hω
  by_cases hw : ω ∈ U
  · rwa [indicator_of_mem hw]
  · simp only [indicator_of_notMem hw, norm_zero, B.coe_nonneg]

/-- The first-order term has mean zero on any earlier observable event. -/
theorem setIntegral_weighted_martingaleIncrement_zero
    (hM : Martingale M F μ) (hM₂ : ∀ u, MemLp (M u) 2 μ)
    {s t : ℝ≥0} (hst : s ≤ t) {U : Set Ω} (hU : MeasurableSet[F s] U)
    {Z : Ω → ℝ} (hZ : StronglyMeasurable[F s] Z) (B : ℝ≥0)
    (hZb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ (B : ℝ)) :
    (∫ ω in U, Z ω * (M t ω - M s ω) ∂μ) = 0 := by
  have hZm : StronglyMeasurable[F s] (U.indicator Z) := hZ.indicator hU
  have hZ₂ : MemLp (U.indicator Z) 2 μ :=
    MemLp.of_bound (hZm.mono (F.le s)).aestronglyMeasurable B (indicatorBound U B hZb)
  rw [← integral_indicator (F.le s U hU)]
  simpa only [indicator_mul_left, Pi.sub_apply] using integral_mul_eq_zero_of_condExp_zero
    hZm hZ₂ ((hM₂ t).sub (hM₂ s)) (martingaleIncrement_condExp_zero hM hst)

/-- The compensated second-order term on every earlier event has exactly
the corresponding increment of the clock. -/
theorem setIntegral_weighted_martingaleIncrement_square
    (hM : Martingale M F μ) (hM₂ : ∀ u, MemLp (M u) 2 μ)
    (hA : Martingale (fun u => M u * M u - A u) F μ)
    {s t : ℝ≥0} (hst : s ≤ t) {U : Set Ω} (hU : MeasurableSet[F s] U)
    {Z : Ω → ℝ} (hZ : StronglyMeasurable[F s] Z) (B : ℝ≥0)
    (hZb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ (B : ℝ)) :
    (∫ ω in U, Z ω * (M t ω - M s ω)^2 ∂μ) =
      ∫ ω in U, Z ω * (A t ω - A s ω) ∂μ := by
  rw [← integral_indicator (F.le s U hU), ← integral_indicator (F.le s U hU)]
  simpa only [indicator_mul_left, pow_two] using
    integral_weighted_martingaleIncrement_covariance hM hM hM₂ hM₂ hA hst
      (hZ.indicator hU) (indicatorBound U B hZb)

theorem memLp_two_boundedUniformQuadraticSum
    (X : ℝ≥0 → Ω → ℝ) (hXm : ∀ t, AEStronglyMeasurable (X t) μ)
    (B : ℝ≥0) (hXb : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω‖ ≤ (B : ℝ)) (T : ℝ≥0) (n : ℕ) :
    MemLp (brownianQuadraticSum X (uniformItoTime T n) (n+1)) 2 μ := by
  unfold brownianQuadraticSum
  apply memLp_finsetSum
  intro j _
  apply MemLp.of_bound (((hXm _).sub (hXm _)).pow 2) ((2 * (B : ℝ))^2)
  filter_upwards [hXb] with ω hw
  change ‖(X (uniformItoTime T n (j+1)) ω - X (uniformItoTime T n j) ω)^2‖ ≤ _
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hw _) (hw _))) 2

/-- Bounds for the intrinsic clock and square-mean mesh increments. -/
theorem boundedIntrinsicMartingale_uniformQuadraticSum_bound
    (hM : Martingale M F μ) (hComp : Martingale (fun u => M u * M u - A u) F μ)
    (B : ℝ≥0) (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (B : ℝ))
    (rate : Ω → ℝ → ℝ)
    (hA : ∀ᵐ ω ∂μ, ∀ t, A t ω = timeIntegralPrimitive (rate ω) t)
    (hi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (rate ω) volume u v)
    (C : ℝ≥0) (hcb : ∀ᵐ ω ∂μ, ∀ u, 0 ≤ rate ω u ∧ rate ω u ≤ (C : ℝ))
    (T : ℝ≥0) :
    ∀ n, (∫ ω, (brownianQuadraticSum M (uniformItoTime T n) (n+1) ω)^2 ∂μ) ≤
      ((8*B^4+8*B^2*(C*T) : ℝ≥0) : ℝ) := by
  let clockBound : ℝ≥0 := C*T
  let squareBound : ℝ≥0 := 8*B^4+8*B^2*clockBound
  have hClockMono : ∀ᵐ ω ∂μ, Monotone (fun t => A t ω) := by
    filter_upwards [hA,hi,hcb] with ω hω hI hB s t hst
    change A s ω ≤ A t ω
    rw [← sub_nonneg, hω t, hω s, timeIntegralPrimitive_increment _ hI _ _ hst]
    exact setIntegral_nonneg measurableSet_Ioc fun u _ => (hB u).1
  have hNormRate : ∀ᵐ ω ∂μ, ∀ u, ‖rate ω u‖ ≤ (C : ℝ) :=
    hcb.mono fun _ h u => by rw [Real.norm_of_nonneg (h u).1]; exact (h u).2
  have hTotal : ∀ᵐ ω ∂μ, A T ω - A 0 ω ≤ (clockBound : ℝ) := by
    filter_upwards [hA,hi,hNormRate] with ω hω hI hB
    have h := boundedRate_meshVariation_le (rate ω) hI C hB T 0
    have hOne : |timeIntegralPrimitive (rate ω) T - timeIntegralPrimitive (rate ω) 0| ≤
        (C : ℝ)*(T : ℝ) := by
      simpa only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.zero_add,
        uniformItoTime_zero, uniformItoTime_last] using h
    rw [hω T, hω 0]
    exact (le_abs_self _).trans hOne
  have hQB (n : ℕ) :
      (∫ ω, (brownianQuadraticSum M (uniformItoTime T n) (n+1) ω)^2 ∂μ) ≤ (squareBound : ℝ) := by
    have h := integral_sq_squared_grid_increments_le hM hComp B hMb
      (uniformItoTime T n) (uniformItoTime_mono T n) (n+1) clockBound
      (hClockMono.mono fun _ hm => hm.comp (uniformItoTime_mono T n))
      (by simpa only [uniformItoTime_zero,uniformItoTime_last] using hTotal)
    simpa only [squareBound,brownianQuadraticSum,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_pow,
      NNReal.coe_ofNat] using h
  exact hQB

/-- Use the intrinsic bracket and an actual bounded rate to replace all
second-order terms in the conditional Taylor expansion. -/
theorem boundedIntrinsicMartingale_dynkin_at_zero
    (hM : Martingale M F μ) (hComp : Martingale (fun u => M u * M u - A u) F μ)
    (hMc : ∀ᵐ ω ∂μ, Continuous (fun t => M t ω))
    (B : ℝ≥0) (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (B : ℝ))
    (rate : Ω → ℝ → ℝ)
    (hA : ∀ᵐ ω ∂μ, ∀ t, A t ω = timeIntegralPrimitive (rate ω) t)
    (hi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (rate ω) volume u v)
    (C : ℝ≥0) (hcb : ∀ᵐ ω ∂μ, ∀ u, 0 ≤ rate ω u ∧ rate ω u ≤ (C : ℝ))
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (D E : ℝ≥0)
    (hf' : ∀ x, ‖deriv f x‖ ≤ (D : ℝ))
    (hf'' : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (E : ℝ))
    (T : ℝ≥0) (U : Set Ω) (hU : MeasurableSet[F 0] U) :
    (∫ ω in U, f (M T ω) - f (M 0 ω) ∂μ) =
      (1/2 : ℝ) * (∫ ω in U, (∫ r in Ioc (0 : ℝ) (T : ℝ),
        iteratedDeriv 2 f (M r.toNNReal ω) * rate ω r) ∂μ) := by
  let ν := μ.restrict U
  let W (t : ℝ≥0) (ω : Ω) := iteratedDeriv 2 f (M t ω)
  let clockBound : ℝ≥0 := C*T
  let squareBound : ℝ≥0 := 8*B^4+8*B^2*clockBound
  have hMm (t : ℝ≥0) : AEStronglyMeasurable (M t) μ :=
    ((hM.stronglyMeasurable t).mono (F.le t)).aestronglyMeasurable
  have hM₂ (t : ℝ≥0) : MemLp (M t) 2 μ := MemLp.of_bound (hMm t) B
    (hMb.mono fun _ h => h t)
  have hAm (t : ℝ≥0) : StronglyMeasurable[F t] (A t) := by
    have ee : A t = M t * M t - (M t * M t - A t) := by funext ω; simp
    rw [ee]
    exact ((hM.stronglyMeasurable t).mul (hM.stronglyMeasurable t)).sub (hComp.stronglyMeasurable t)
  have hAi (t : ℝ≥0) : Integrable (A t) μ := by
    have ee : A t = M t * M t - (M t * M t - A t) := by funext ω; simp
    rw [ee]
    exact ((hM₂ t).integrable_mul (hM₂ t)).sub (hComp.integrable t)
  have hNormRate : ∀ᵐ ω ∂μ, ∀ u, ‖rate ω u‖ ≤ (C : ℝ) :=
    hcb.mono fun _ h u => by rw [Real.norm_of_nonneg (h u).1]; exact (h u).2
  have hQB := boundedIntrinsicMartingale_uniformQuadraticSum_bound hM hComp B hMb rate hA hi C hcb T
  have hR := setIntegral_uniformTaylorRemainder_tendsto_zero M hMm hMc f hf E squareBound hf'' T
    (memLp_two_boundedUniformQuadraticSum M hMm B hMb T) hQB U
  have hCont₁ : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hCont₂ : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  have hWb : ∀ᵐ ω ∂μ, ∀ t, ‖W t ω‖ ≤ (E : ℝ) := ae_of_all _ fun _ _ => hf'' _
  have hWm (t : ℝ≥0) : StronglyMeasurable[F t] (W t) :=
    hCont₂.comp_stronglyMeasurable (hM.stronglyMeasurable t)
  have hWeighted := setIntegral_uniformWeightedPrimitive_tendsto rate A W hA hi C E hNormRate
    (hMc.mono fun _ hc => hCont₂.comp hc) hWb
    (fun t => ((hAm t).mono (F.le t)).aestronglyMeasurable)
    (fun t => ((hWm t).mono (F.le t)).aestronglyMeasurable) T U
  let L (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n+1),
    deriv f (M (uniformItoTime T n j) ω) *
      (M (uniformItoTime T n (j+1)) ω - M (uniformItoTime T n j) ω)
  let Q (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n+1),
    W (uniformItoTime T n j) ω *
      (M (uniformItoTime T n (j+1)) ω - M (uniformItoTime T n j) ω)^2
  let J (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n+1),
    W (uniformItoTime T n j) ω *
      (A (uniformItoTime T n (j+1)) ω - A (uniformItoTime T n j) ω)
  let R (n : ℕ) (ω : Ω) := secondOrderTaylorSum f (fun j => M (uniformItoTime T n j) ω) (n+1)
  have hLi (n j : ℕ) :
      Integrable (fun ω => deriv f (M (uniformItoTime T n j) ω) *
        (M (uniformItoTime T n (j+1)) ω - M (uniformItoTime T n j) ω)) μ :=
    ((hM.integrable _).sub (hM.integrable _)).bdd_mul
      (hCont₁.comp_aestronglyMeasurable (hMm _)) (ae_of_all _ fun ω => hf' _)
  have hQi (n j : ℕ) : Integrable (fun ω => W (uniformItoTime T n j) ω *
      (M (uniformItoTime T n (j+1)) ω - M (uniformItoTime T n j) ω)^2) μ := by
    let inc := M (uniformItoTime T n (j+1)) - M (uniformItoTime T n j)
    have h₂ : MemLp inc 2 μ := (hM₂ _).sub (hM₂ _)
    have hI : Integrable (fun ω => (inc ω)^2) μ := by
      have := h₂.integrable_mul h₂
      exact this.congr (ae_of_all _ (fun _ => (pow_two _).symm))
    exact hI.bdd_mul (((hWm _).mono (F.le _)).aestronglyMeasurable) (hWb.mono fun _ h => h _)
  have hJi (n j : ℕ) : Integrable (fun ω => W (uniformItoTime T n j) ω *
      (A (uniformItoTime T n (j+1)) ω - A (uniformItoTime T n j) ω)) μ :=
    ((hAi _).sub (hAi _)).bdd_mul (((hWm _).mono (F.le _)).aestronglyMeasurable)
      (hWb.mono fun _ h => h _)
  have hL (n : ℕ) : (∫ ω, L n ω ∂ν) = 0 := by
    unfold L
    rw [integral_finsetSum _ (fun j _ => (hLi n j).restrict)]
    apply Finset.sum_eq_zero
    intro j _
    exact setIntegral_weighted_martingaleIncrement_zero hM hM₂
      (uniformItoTime_mono T n (Nat.le_succ _))
      (F.mono bot_le U hU) (hCont₁.comp_stronglyMeasurable (hM.stronglyMeasurable _))
      D (ae_of_all _ fun ω => hf' _)
  have hQ (n : ℕ) : (∫ ω, Q n ω ∂ν) = (∫ ω, J n ω ∂ν) := by
    unfold Q J
    rw [integral_finsetSum _ (fun j _ => (hQi n j).restrict),
      integral_finsetSum _ (fun j _ => (hJi n j).restrict)]
    apply Finset.sum_congr rfl
    intro j _
    exact setIntegral_weighted_martingaleIncrement_square hM hM₂ hComp
      (uniformItoTime_mono T n (Nat.le_succ _)) (F.mono bot_le U hU)
      (hWm _) E (hWb.mono fun _ h => h _)
  have hTaylor (n : ℕ) (ω : Ω) :
      f (M T ω) - f (M 0 ω) = L n ω + (1/2 : ℝ)*Q n ω + R n ω := by
    simpa only [uniformItoTime_zero,uniformItoTime_last,L,Q,R,W] using
      secondOrderTaylorSum_mesh_identity f (fun j => M (uniformItoTime T n j) ω) (n+1)
  have hTesti (t : ℝ≥0) : Integrable (fun ω => f (M t ω)) μ := by
    obtain ⟨L,hL⟩ := (isCompact_Icc : IsCompact (Icc (-(B : ℝ)) (B : ℝ))).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    apply Integrable.mono' (integrable_const L) (hf.continuous.comp_aestronglyMeasurable (hMm t))
    filter_upwards [hMb] with ω hh
    apply hL
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hh t)
  have hEq (n : ℕ) :
      (∫ ω, f (M T ω) - f (M 0 ω) ∂ν) = (1/2 : ℝ)*(∫ ω, J n ω ∂ν)+(∫ ω, R n ω ∂ν) := by
    have hLn : Integrable (L n) ν := (integrable_finsetSum _ (fun j _ => hLi n j)).restrict
    have hQn : Integrable (Q n) ν := (integrable_finsetSum _ (fun j _ => hQi n j)).restrict
    have hQn' : Integrable (fun ω => (1/2 : ℝ)*Q n ω) ν := hQn.const_mul _
    have hR' (ω : Ω) :
        R n ω = f (M T ω) - f (M 0 ω) - L n ω - (1/2 : ℝ)*Q n ω := by
      linarith only [hTaylor n ω]
    have hRn : Integrable (R n) ν := ((((hTesti T).sub (hTesti 0)).restrict.sub hLn).sub hQn').congr
      (ae_of_all _ fun ω => (hR' ω).symm)
    calc
      _ = ∫ ω, (L n ω + (1/2 : ℝ)*Q n ω) + R n ω ∂ν :=
        integral_congr_ae (ae_of_all _ (hTaylor n))
      _ = (∫ ω, L n ω + (1/2 : ℝ)*Q n ω ∂ν) + ∫ ω, R n ω ∂ν :=
        integral_add (hLn.add hQn') hRn
      _ = _ := by
        rw [show (∫ ω, L n ω + (1/2 : ℝ)*Q n ω ∂ν) =
          (∫ ω, L n ω ∂ν) + ∫ ω, (1/2 : ℝ)*Q n ω ∂ν from integral_add hLn hQn',
          integral_const_mul, hL n, hQ n, zero_add]
  have hLimit := (hWeighted.const_mul (1/2 : ℝ)).add hR
  have hConst : Tendsto (fun _ : ℕ => ∫ ω, f (M T ω) - f (M 0 ω) ∂ν) atTop
      (𝓝 (∫ ω, f (M T ω) - f (M 0 ω) ∂ν)) := tendsto_const_nhds
  have hLimit' : Tendsto (fun n => (1/2 : ℝ)*(∫ ω, J n ω ∂ν)+(∫ ω, R n ω ∂ν)) atTop
      (𝓝 ((1/2 : ℝ)*(∫ ω in U, (∫ r in Ioc (0 : ℝ) (T : ℝ),
        iteratedDeriv 2 f (M r.toNNReal ω) * rate ω r) ∂μ))) := by
    simpa only [J,R,ν,W,add_zero] using hLimit
  exact tendsto_nhds_unique hConst (hLimit'.congr fun n => (hEq n).symm)

#print axioms boundedIntrinsicMartingale_dynkin_at_zero

end ExactSolIPS
