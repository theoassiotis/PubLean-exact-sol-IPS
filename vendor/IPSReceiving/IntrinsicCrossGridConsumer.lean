import IntrinsicMixedTransformConsumer

/-! Earlier-event identities for mixed products on the intrinsic grids. -/

open Filter Function MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {M N A W : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem integrable_uniformWeightedMixedSum
    (hMm : ∀ t, MemLp (M t) 2 μ) (hNm : ∀ t, MemLp (N t) 2 μ)
    (hWm : ∀ t, AEStronglyMeasurable (W t) μ) (B : ℝ≥0)
    (hWb : ∀ᵐ ω ∂μ, ∀ t, ‖W t ω‖ ≤ (B:ℝ)) (T : ℝ≥0) (n : ℕ) :
    Integrable (fun ω => ∑ j ∈ Finset.range (n+1), W (uniformItoTime T n j) ω *
      (uniformMeshIncrement M T n j ω * uniformMeshIncrement N T n j ω)) μ := by
  apply integrable_finsetSum
  intro j _
  have hM : MemLp (uniformMeshIncrement M T n j) 2 μ := (hMm _).sub (hMm _)
  have hN : MemLp (uniformMeshIncrement N T n j) 2 μ := (hNm _).sub (hNm _)
  exact (hM.integrable_mul hN).bdd_mul (hWm _) (hWb.mono fun _ h => h _)

/-- Each terminal product increment equals the expected mixed increments
over the entire grid, when tested on an earlier event. -/
theorem setIntegral_productSub_eq_uniformMixedSum
    (hM : Martingale M F μ) (hN : Martingale N F μ)
    (hM₂ : ∀ t, MemLp (M t) 2 μ) (hN₂ : ∀ t, MemLp (N t) 2 μ)
    (B C : ℝ≥0) (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (B:ℝ))
    (hNb : ∀ᵐ ω ∂μ, ∀ t, ‖N t ω‖ ≤ (C:ℝ))
    (T : ℝ≥0) (U : Set Ω) (hU : MeasurableSet[F 0] U) (n : ℕ) :
    (∫ ω in U, M T ω * N T ω - M 0 ω * N 0 ω ∂μ) =
      ∫ ω in U, ∑ j ∈ Finset.range (n+1),
        uniformMeshIncrement M T n j ω * uniformMeshIncrement N T n j ω ∂μ := by
  let t := uniformItoTime T n
  let Δ (X : ℝ≥0 → Ω → ℝ) (j : ℕ) := uniformMeshIncrement X T n j
  let D (j : ℕ) (ω : Ω) := (M (t (j+1)) ω * N (t (j+1)) ω - M (t j) ω * N (t j) ω)
  have hPoint (j : ℕ) (ω : Ω) :
      D j ω = (M (t j) ω * Δ N j ω + N (t j) ω * Δ M j ω) + Δ M j ω * Δ N j ω := by
    unfold D Δ uniformMeshIncrement t
    ring
  have hDi (j : ℕ) : Integrable (D j) (μ.restrict U) :=
    (((hM₂ _).integrable_mul (hN₂ _)).sub ((hM₂ _).integrable_mul (hN₂ _))).restrict
  have hCada (j : ℕ) : (∫ ω in U, D j ω ∂μ) = ∫ ω in U, Δ M j ω * Δ N j ω ∂μ := by
    have hM' : MemLp (Δ M j) 2 μ := (hM₂ _).sub (hM₂ _)
    have hN' : MemLp (Δ N j) 2 μ := (hN₂ _).sub (hN₂ _)
    have h₁ := ((hM₂ (t j)).integrable_mul hN').restrict (s := U)
    have h₂ := ((hN₂ (t j)).integrable_mul hM').restrict (s := U)
    have h₃ := (hM'.integrable_mul hN').restrict (s := U)
    rw [show (∫ ω in U, D j ω ∂μ) =
        ∫ ω in U, (M (t j) ω * Δ N j ω + N (t j) ω * Δ M j ω) + Δ M j ω * Δ N j ω ∂μ from
          integral_congr_ae (ae_of_all _ (hPoint j))]
    have he := integral_add (h₁.add h₂) h₃
    simp only [Pi.add_apply,Pi.mul_apply] at he
    rw [he]
    have h := integral_add h₁ h₂
    simp only [Pi.mul_apply] at h
    rw [h]
    have hstep : t j ≤ t (j+1) := uniformItoTime_mono T n (Nat.le_succ _)
    have hU' : MeasurableSet[F (t j)] U := F.mono bot_le _ hU
    have h₁z := setIntegral_weighted_martingaleIncrement_zero hN hN₂ hstep hU'
      (hM.stronglyMeasurable (t j)) B (hMb.mono fun _ h => h _)
    have h₂z := setIntegral_weighted_martingaleIncrement_zero hM hM₂ hstep hU'
      (hN.stronglyMeasurable (t j)) C (hNb.mono fun _ h => h _)
    simp only [Δ,uniformMeshIncrement,t] at h₁z h₂z ⊢
    rw [h₁z,h₂z,zero_add,zero_add]
  have hDsum (ω : Ω) : (∑ j ∈ Finset.range (n+1), D j ω) = M T ω*N T ω-M 0 ω*N 0 ω := by
    simpa only [D,t,uniformItoTime_zero,uniformItoTime_last] using
      Finset.sum_range_sub (fun j => M (t j) ω * N (t j) ω) (n+1)
  have hProd (j : ℕ) : Integrable (fun ω => Δ M j ω * Δ N j ω) (μ.restrict U) := by
    have hM' : MemLp (Δ M j) 2 μ := (hM₂ _).sub (hM₂ _)
    have hN' : MemLp (Δ N j) 2 μ := (hN₂ _).sub (hN₂ _)
    exact (hM'.integrable_mul hN').restrict
  calc
    _ = ∫ ω in U, ∑ j ∈ Finset.range (n+1), D j ω ∂μ :=
      integral_congr_ae (ae_of_all _ fun ω => (hDsum ω).symm)
    _ = ∑ j ∈ Finset.range (n+1), ∫ ω in U, D j ω ∂μ :=
      integral_finsetSum _ (fun j _ => hDi j)
    _ = _ := by
      simp_rw [hCada]
      exact (integral_finsetSum _ (fun j _ => hProd j)).symm

/-- The exact mixed clock compensator controls earlier-event mixed
quadratic sums with any bounded continuous adapted weight. -/
theorem setIntegral_uniformWeightedMixedSum_tendsto
    (hM : Martingale M F μ) (hN : Martingale N F μ)
    (hM₂ : ∀ t, MemLp (M t) 2 μ) (hN₂ : ∀ t, MemLp (N t) 2 μ)
    (hComp : Martingale (fun t => M t*N t-A t) F μ)
    (hWa : StronglyAdapted F W) (hWc : ∀ᵐ ω ∂μ, Continuous (fun t => W t ω))
    (B : ℝ≥0) (hWb : ∀ᵐ ω ∂μ, ∀ t, ‖W t ω‖ ≤ (B:ℝ))
    (rate : Ω → ℝ → ℝ)
    (hA : ∀ᵐ ω ∂μ, ∀ t, A t ω = timeIntegralPrimitive (rate ω) t)
    (hi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (rate ω) volume u v)
    (C : ℝ≥0) (hcb : ∀ᵐ ω ∂μ, ∀ u, ‖rate ω u‖ ≤ (C:ℝ))
    (T : ℝ≥0) (U : Set Ω) (hU : MeasurableSet[F 0] U) :
    Tendsto (fun n => ∫ ω in U, ∑ j ∈ Finset.range (n+1), W (uniformItoTime T n j) ω *
      (uniformMeshIncrement M T n j ω * uniformMeshIncrement N T n j ω) ∂μ) atTop
      (𝓝 (∫ ω in U, (∫ r in Ioc (0 : ℝ) (T : ℝ), W r.toNNReal ω * rate ω r) ∂μ)) := by
  have hAm (t : ℝ≥0) : StronglyMeasurable[F t] (A t) := by
    have ee : A t = M t * N t - (M t * N t - A t) := by funext ω; simp
    rw [ee]
    exact ((hM.stronglyMeasurable t).mul (hN.stronglyMeasurable t)).sub (hComp.stronglyMeasurable t)
  have hAi (t : ℝ≥0) : Integrable (A t) μ := by
    have ee : A t = M t * N t - (M t * N t - A t) := by funext ω; simp
    rw [ee]
    exact ((hM₂ t).integrable_mul (hN₂ t)).sub (hComp.integrable t)
  have hWm (t : ℝ≥0) : AEStronglyMeasurable (W t) μ :=
    ((hWa t).mono (F.le t)).aestronglyMeasurable
  have hLim := setIntegral_uniformWeightedPrimitive_tendsto rate A W hA hi C B hcb hWc hWb
    (fun t => ((hAm t).mono (F.le t)).aestronglyMeasurable) hWm T U
  refine hLim.congr fun n => ?_
  rw [integral_finsetSum _ (fun j _ => ?_), integral_finsetSum _ (fun j _ => ?_)]
  · apply Finset.sum_congr rfl
    intro j _
    let s := uniformItoTime T n j
    let t := uniformItoTime T n (j+1)
    have hU' : MeasurableSet[F s] U := F.mono bot_le _ hU
    have hp := integral_weighted_martingaleIncrement_covariance hM hN hM₂ hN₂ hComp
      (uniformItoTime_mono T n (Nat.le_succ j)) ((hWa s).indicator hU') (K := (B:ℝ)) (by
        filter_upwards [hWb] with ω h
        by_cases he : ω ∈ U
        · rw [indicator_of_mem he]; exact h s
        · simp only [indicator_of_notMem he,norm_zero,B.coe_nonneg])
    rw [← integral_indicator (F.le s U hU'), ← integral_indicator (F.le s U hU')]
    simp only [uniformMeshIncrement,indicator_mul_left] at hp ⊢
    exact hp.symm
  · have hm : MemLp (uniformMeshIncrement M T n j) 2 μ := (hM₂ _).sub (hM₂ _)
    have hn : MemLp (uniformMeshIncrement N T n j) 2 μ := (hN₂ _).sub (hN₂ _)
    exact ((hm.integrable_mul hn).bdd_mul (hWm _) (hWb.mono fun _ h => h _)).restrict
  · exact ((hAi _).sub (hAi _)).bdd_mul (hWm _) (hWb.mono fun _ h => h _) |>.restrict

/-- A candidate mixed clock is the compensation whenever the unweighted
mixed increment sums converge against every earlier event. -/
theorem martingale_compensatedProduct_of_uniformMixedLimit
    (hM : Martingale M F μ) (hN : Martingale N F μ)
    (hM₂ : ∀ t, MemLp (M t) 2 μ) (hN₂ : ∀ t, MemLp (N t) 2 μ)
    (B C : ℝ≥0) (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (B:ℝ))
    (hNb : ∀ᵐ ω ∂μ, ∀ t, ‖N t ω‖ ≤ (C:ℝ))
    (hAa : StronglyAdapted F A) (hAi : ∀ t, Integrable (A t) μ)
    (hLim : ∀ s t : ℝ≥0, s ≤ t → ∀ U : Set Ω, MeasurableSet[F s] U →
      Tendsto (fun n => ∫ ω in U, ∑ j ∈ Finset.range (n+1),
        uniformMeshIncrement (fun r => M (s+r)) (t-s) n j ω *
        uniformMeshIncrement (fun r => N (s+r)) (t-s) n j ω ∂μ) atTop
        (𝓝 (∫ ω in U, A t ω - A s ω ∂μ))) :
    Martingale (fun t => M t*N t-A t) F μ := by
  let Z (t : ℝ≥0) := M t*N t-A t
  have hZa : StronglyAdapted F Z := fun t =>
    ((hM.stronglyMeasurable t).mul (hN.stronglyMeasurable t)).sub (hAa t)
  have hZi (t : ℝ≥0) : Integrable (Z t) μ :=
    ((hM₂ t).integrable_mul (hN₂ t)).sub (hAi t)
  refine ⟨hZa,fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hZi t)
    (fun _ _ _ => (hZi s).integrableOn) ?_ (hZa s).aestronglyMeasurable).symm⟩
  intro U hU _
  let G : Filtration ℝ≥0 mΩ :=
    ⟨fun r => F (s+r),fun _ _ h => F.mono (add_le_add_right h s),fun r => F.le (s+r)⟩
  have hG₀ : G 0 = F s := by change F (s+0) = F s; rw [add_zero]
  have hShift (X : ℝ≥0 → Ω → ℝ) (hX : Martingale X F μ) :
      Martingale (fun r => X (s+r)) G μ :=
    ⟨fun r => hX.stronglyMeasurable (s+r),fun _ _ h => hX.condExp_ae_eq (add_le_add_right h s)⟩
  have he := setIntegral_productSub_eq_uniformMixedSum (hShift M hM) (hShift N hN)
    (fun t => hM₂ (s+t)) (fun t => hN₂ (s+t)) B C
    (hMb.mono fun _ h t => h (s+t)) (hNb.mono fun _ h t => h (s+t)) (t-s) U (hG₀.symm ▸ hU)
  have he' (n : ℕ) : (∫ ω in U, M t ω * N t ω - M s ω * N s ω ∂μ) =
      ∫ ω in U, ∑ j ∈ Finset.range (n+1),
        uniformMeshIncrement (fun r => M (s+r)) (t-s) n j ω *
        uniformMeshIncrement (fun r => N (s+r)) (t-s) n j ω ∂μ := by
    simpa only [add_zero,add_tsub_cancel_of_le hst] using he n
  have hconst : Tendsto (fun _ : ℕ => ∫ ω in U, M t ω*N t ω-M s ω*N s ω ∂μ) atTop
      (𝓝 (∫ ω in U, M t ω*N t ω-M s ω*N s ω ∂μ)) := tendsto_const_nhds
  have heq := tendsto_nhds_unique hconst ((hLim s t hst U hU).congr fun n => (he' n).symm)
  have step (r : ℝ≥0) : (∫ ω in U, Z r ω ∂μ) =
      (∫ ω in U, M r ω*N r ω ∂μ) - ∫ ω in U, A r ω ∂μ :=
    integral_sub (((hM₂ r).integrable_mul (hN₂ r)).integrableOn) (hAi r).integrableOn
  have hh : (∫ ω in U, M t ω*N t ω-M s ω*N s ω ∂μ) =
      (∫ ω in U, M t ω*N t ω ∂μ) - ∫ ω in U, M s ω*N s ω ∂μ := by
    have ht : Integrable (M t*N t) (μ.restrict U) := ((hM₂ t).integrable_mul (hN₂ t)).restrict
    have hs : Integrable (M s*N s) (μ.restrict U) := ((hM₂ s).integrable_mul (hN₂ s)).restrict
    simpa only [Pi.mul_apply] using integral_sub ht hs
  rw [hh,integral_sub (hAi t).integrableOn (hAi s).integrableOn] at heq
  change (∫ ω in U, Z s ω ∂μ) = ∫ ω in U, Z t ω ∂μ
  rw [step s,step t]
  linarith only [heq]

#print axioms martingale_compensatedProduct_of_uniformMixedLimit
#print axioms setIntegral_productSub_eq_uniformMixedSum
#print axioms setIntegral_uniformWeightedMixedSum_tendsto

end ExactSolIPS
