import IntrinsicItoDriftMeshConsumer

/-! Conditional Taylor expansion for intrinsic continuous dynamics with
a finite-variation part. The linear finite-variation term retains its
own pathwise integration convention. -/

open Set Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {X M A V : ℝ≥0 → Ω → ℝ}

/-- With a bounded state, martingale part, bracket rate, and finite
variation on the interval, the conditional Taylor expansion has exactly
the drift integral and the second-order bracket term. -/
theorem boundedIntrinsicFiniteVariation_dynkin_at_zero
    (hM : Martingale M F μ) (hComp : Martingale (fun u => M u * M u - A u) F μ)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    (hVa : StronglyAdapted F V)
    (B Bx : ℝ≥0)
    (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (B : ℝ))
    (hXb : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω‖ ≤ (Bx : ℝ))
    {initial : Ω → ℝ}
    (hXV : ∀ᵐ ω ∂μ, ∀ t, X t ω = initial ω + (V t ω + M t ω))
    (rate : Ω → ℝ → ℝ)
    (hA : ∀ᵐ ω ∂μ, ∀ t, A t ω = timeIntegralPrimitive (rate ω) t)
    (hi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (rate ω) volume u v)
    (C : ℝ≥0) (hcb : ∀ᵐ ω ∂μ, ∀ u, 0 ≤ rate ω u ∧ rate ω u ≤ (C : ℝ))
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (D E : ℝ≥0)
    (hf' : ∀ x, ‖deriv f x‖ ≤ (D : ℝ))
    (hf'' : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (E : ℝ))
    (T : ℝ≥0) (U : Set Ω) (hU : MeasurableSet[F 0] U)
    (Vb : ℝ≥0)
    (hVb : ∀ n, ∀ᵐ ω ∂μ, (∑ j ∈ Finset.range (n+1),
      |V (uniformItoTime T n (j+1)) ω - V (uniformItoTime T n j) ω|) ≤ (Vb : ℝ))
    (hVc : ∀ᵐ ω ∂μ, Tendsto (fun n => brownianQuadraticSum V
      (uniformItoTime T n) (n+1) ω) atTop (𝓝 0))
    (Ldrift : ℝ)
    (hLinear : Tendsto (fun n => ∫ ω in U, ∑ j ∈ Finset.range (n+1),
      deriv f (X (uniformItoTime T n j) ω) *
        (V (uniformItoTime T n (j+1)) ω - V (uniformItoTime T n j) ω) ∂μ) atTop (𝓝 Ldrift)) :
    (∫ ω in U, f (X T ω) - f (X 0 ω) ∂μ) =
      Ldrift + (1/2 : ℝ) * (∫ ω in U, (∫ r in Ioc (0 : ℝ) (T : ℝ),
        iteratedDeriv 2 f (X r.toNNReal ω) * rate ω r) ∂μ) := by
  let ν := μ.restrict U
  let W (t : ℝ≥0) (ω : Ω) := iteratedDeriv 2 f (X t ω)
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
  have hXm (t : ℝ≥0) : AEStronglyMeasurable (X t) μ :=
    ((hXa t).mono (F.le t)).aestronglyMeasurable
  have hVm (t : ℝ≥0) : AEStronglyMeasurable (V t) μ :=
    ((hVa t).mono (F.le t)).aestronglyMeasurable
  have hVQ (n : ℕ) : ∀ᵐ ω ∂μ, brownianQuadraticSum V (uniformItoTime T n) (n+1) ω ≤
      ((Vb^2 : ℝ≥0) : ℝ) := by
    filter_upwards [hVb n] with ω hω
    simpa only [NNReal.coe_pow] using uniformQuadraticSum_le_of_variationBound V T n ω Vb hω
  have hMQ₂ := memLp_two_boundedUniformQuadraticSum M hMm B hMb T
  have hXQB (n : ℕ) := integral_sq_uniformQuadraticSum_finiteVariation_le X M V T n
    squareBound (Vb^2) hXV (hVQ n) (hMQ₂ n) (hQB n)
  have hR := setIntegral_uniformTaylorRemainder_tendsto_zero X hXm hXc f hf E
    (8*squareBound+8*(Vb^2)^2) hf'' T
    (memLp_two_boundedUniformQuadraticSum X hXm Bx hXb T) hXQB U
  have hCont₁ : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hCont₂ : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  have hWb : ∀ᵐ ω ∂μ, ∀ t, ‖W t ω‖ ≤ (E : ℝ) := ae_of_all _ fun _ _ => hf'' _
  have hWm (t : ℝ≥0) : StronglyMeasurable[F t] (W t) :=
    hCont₂.comp_stronglyMeasurable (hXa t)
  have hWeighted := setIntegral_uniformWeightedPrimitive_tendsto rate A W hA hi C E hNormRate
    (hXc.mono fun _ hc => hCont₂.comp hc) hWb
    (fun t => ((hAm t).mono (F.le t)).aestronglyMeasurable)
    (fun t => ((hWm t).mono (F.le t)).aestronglyMeasurable) T U
  have hPerturb := setIntegral_uniformQuadraticPerturbation_tendsto_zero X M V W T
    E (Vb^2) squareBound hXV hXm hMm hVm
    (fun t => ((hWm t).mono (F.le t)).aestronglyMeasurable) hWb hVQ hVc hMQ₂ hQB U
  let L (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n+1),
    deriv f (X (uniformItoTime T n j) ω) *
      (M (uniformItoTime T n (j+1)) ω - M (uniformItoTime T n j) ω)
  let Q (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n+1),
    W (uniformItoTime T n j) ω *
      (M (uniformItoTime T n (j+1)) ω - M (uniformItoTime T n j) ω)^2
  let J (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n+1),
    W (uniformItoTime T n j) ω *
      (A (uniformItoTime T n (j+1)) ω - A (uniformItoTime T n j) ω)
  let R (n : ℕ) (ω : Ω) := secondOrderTaylorSum f (fun j => X (uniformItoTime T n j) ω) (n+1)
  let Lv (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n+1),
    deriv f (X (uniformItoTime T n j) ω) *
      (V (uniformItoTime T n (j+1)) ω - V (uniformItoTime T n j) ω)
  let Qx (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n+1),
    W (uniformItoTime T n j) ω *
      (X (uniformItoTime T n (j+1)) ω - X (uniformItoTime T n j) ω)^2
  let P (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n+1),
    W (uniformItoTime T n j) ω *
      ((X (uniformItoTime T n (j+1)) ω - X (uniformItoTime T n j) ω)^2 -
        (M (uniformItoTime T n (j+1)) ω - M (uniformItoTime T n j) ω)^2)
  have hLi (n j : ℕ) :
      Integrable (fun ω => deriv f (X (uniformItoTime T n j) ω) *
        (M (uniformItoTime T n (j+1)) ω - M (uniformItoTime T n j) ω)) μ :=
    ((hM.integrable _).sub (hM.integrable _)).bdd_mul
      (hCont₁.comp_aestronglyMeasurable (hXm _)) (ae_of_all _ fun ω => hf' _)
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
      (F.mono bot_le U hU) (hCont₁.comp_stronglyMeasurable (hXa _))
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
  have hTesti (t : ℝ≥0) : Integrable (fun ω => f (X t ω)) μ := by
    obtain ⟨L,hL⟩ := (isCompact_Icc : IsCompact (Icc (-(Bx : ℝ)) (Bx : ℝ))).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    apply Integrable.mono' (integrable_const L) (hf.continuous.comp_aestronglyMeasurable (hXm t))
    filter_upwards [hXb] with ω hh
    apply hL
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hh t)
  have hP (n : ℕ) (ω : Ω) : P n ω = Qx n ω - Q n ω := by
    unfold P Qx Q
    simp only [mul_sub,Finset.sum_sub_distrib]
  have hTaylor (n : ℕ) : ∀ᵐ ω ∂μ,
      f (X T ω) - f (X 0 ω) = (L n ω + Lv n ω) + (1/2 : ℝ)*(Q n ω + P n ω) + R n ω := by
    filter_upwards [hXV] with ω hx
    have hΔ (j : ℕ) : X (uniformItoTime T n (j+1)) ω - X (uniformItoTime T n j) ω =
        (M (uniformItoTime T n (j+1)) ω - M (uniformItoTime T n j) ω) +
        (V (uniformItoTime T n (j+1)) ω - V (uniformItoTime T n j) ω) := by
      rw [hx (uniformItoTime T n (j+1)),hx (uniformItoTime T n j)]
      ring
    have hL' : (∑ j ∈ Finset.range (n+1), deriv f (X (uniformItoTime T n j) ω) *
          (X (uniformItoTime T n (j+1)) ω - X (uniformItoTime T n j) ω)) = L n ω + Lv n ω := by
      simp only [hΔ, mul_add, Finset.sum_add_distrib, L, Lv]
    have hTaylor' : f (X T ω) - f (X 0 ω) =
        (L n ω + Lv n ω) + (1/2 : ℝ)*Qx n ω + R n ω := by
      simpa only [uniformItoTime_zero,uniformItoTime_last,hL',Qx,R,W] using
        secondOrderTaylorSum_mesh_identity f (fun j => X (uniformItoTime T n j) ω) (n+1)
    rw [hTaylor',hP]
    ring
  have hLvi (n : ℕ) : Integrable (Lv n) μ := by
    have hm : AEStronglyMeasurable (Lv n) μ := by
      unfold Lv
      apply Finset.aestronglyMeasurable_fun_sum
      intro j _
      exact (hCont₁.comp_aestronglyMeasurable (hXm _)).mul ((hVm _).sub (hVm _))
    apply Integrable.mono' (integrable_const ((D:ℝ)*(Vb:ℝ))) hm
    filter_upwards [hVb n] with ω hω
    unfold Lv
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun j _ => ?_)).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hω D.coe_nonneg)
    rw [norm_mul,Real.norm_eq_abs (V _ _ - V _ _)]
    exact mul_le_mul_of_nonneg_right (hf' _) (abs_nonneg _)
  have hQxi (n : ℕ) : Integrable (Qx n) μ := by
    unfold Qx
    apply integrable_finsetSum
    intro j _
    let inc := X (uniformItoTime T n (j+1)) - X (uniformItoTime T n j)
    have hX₂ (t : ℝ≥0) : MemLp (X t) 2 μ := MemLp.of_bound (hXm t) Bx
      (hXb.mono fun _ h => h t)
    have h₂ : MemLp inc 2 μ := (hX₂ _).sub (hX₂ _)
    have hI : Integrable (fun ω => (inc ω)^2) μ := by
      simpa only [pow_two,Pi.mul_def] using h₂.integrable_mul h₂
    exact hI.bdd_mul (((hWm _).mono (F.le _)).aestronglyMeasurable) (hWb.mono fun _ h => h _)
  have hEq (n : ℕ) :
      (∫ ω, f (X T ω) - f (X 0 ω) ∂ν) =
        (∫ ω, Lv n ω ∂ν) + (1/2 : ℝ)*((∫ ω, J n ω ∂ν) + ∫ ω, P n ω ∂ν) +
          (∫ ω, R n ω ∂ν) := by
    have hLn : Integrable (L n) ν := (integrable_finsetSum _ (fun j _ => hLi n j)).restrict
    have hQn : Integrable (Q n) ν := (integrable_finsetSum _ (fun j _ => hQi n j)).restrict
    have hPn : Integrable (P n) ν := ((hQxi n).restrict.sub hQn).congr
      (ae_of_all _ fun ω => (hP n ω).symm)
    have hLin := hLn.add (hLvi n).restrict
    have hQuad := (hQn.add hPn).const_mul (1/2 : ℝ)
    have hRn : Integrable (R n) ν := ((((hTesti T).sub (hTesti 0)).restrict.sub hLin).sub hQuad).congr
      (ae_restrict_of_ae ((hTaylor n).mono fun ω h => by
        change f (X T ω) - f (X 0 ω) - (L n ω + Lv n ω) -
          (1/2 : ℝ)*(Q n ω + P n ω) = R n ω
        linarith only [h]))
    calc
      _ = ∫ ω, ((L n ω + Lv n ω) + (1/2 : ℝ)*(Q n ω + P n ω)) + R n ω ∂ν :=
        integral_congr_ae (ae_restrict_of_ae (hTaylor n))
      _ = (∫ ω, (L n ω + Lv n ω) + (1/2 : ℝ)*(Q n ω + P n ω) ∂ν) + ∫ ω, R n ω ∂ν :=
        by simpa only [Pi.add_apply] using integral_add (hLin.add hQuad) hRn
      _ = ((∫ ω, L n ω + Lv n ω ∂ν) + ∫ ω, (1/2 : ℝ)*(Q n ω + P n ω) ∂ν) +
          ∫ ω, R n ω ∂ν := by
        rw [show (∫ ω, (L n ω + Lv n ω) + (1/2 : ℝ)*(Q n ω + P n ω) ∂ν) = _ from
          by simpa only [Pi.add_apply] using integral_add hLin hQuad]
      _ = _ := by
        rw [integral_add hLn (hLvi n).restrict,integral_const_mul,integral_add hQn hPn,hL n,hQ n,zero_add]
  have hLimit := (hLinear.add ((hWeighted.add hPerturb).const_mul (1/2 : ℝ))).add hR
  have hConst : Tendsto (fun _ : ℕ => ∫ ω, f (X T ω) - f (X 0 ω) ∂ν) atTop
      (𝓝 (∫ ω, f (X T ω) - f (X 0 ω) ∂ν)) := tendsto_const_nhds
  have hLimit' : Tendsto (fun n => (∫ ω, Lv n ω ∂ν) +
      (1/2 : ℝ)*((∫ ω, J n ω ∂ν) + ∫ ω, P n ω ∂ν) + (∫ ω, R n ω ∂ν)) atTop
      (𝓝 (Ldrift + (1/2 : ℝ)*(∫ ω in U, (∫ r in Ioc (0 : ℝ) (T : ℝ),
        iteratedDeriv 2 f (X r.toNNReal ω) * rate ω r) ∂μ))) := by
    simpa only [J,R,P,Lv,ν,W,add_zero] using hLimit
  exact tendsto_nhds_unique hConst (hLimit'.congr fun n => (hEq n).symm)

#print axioms boundedIntrinsicFiniteVariation_dynkin_at_zero

end ExactSolIPS
