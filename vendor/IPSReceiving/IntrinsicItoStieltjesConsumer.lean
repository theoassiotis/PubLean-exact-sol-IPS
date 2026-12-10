import IntrinsicItoDriftConsumer
import InterlacingDiffusions.Stochastic.ScalarItoFiniteVariation

/-! The exact signed Stieltjes term in the conditional Taylor expansion of
intrinsic reflected dynamics. -/

open Filter Set MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {X M A J : ℝ≥0 → Ω → ℝ}

/-- Bounded variation of a stopped nondecreasing regulator is its total
increment. Combining the two signs and Lebesgue drift gives the exact
uniform cap needed by intrinsic finite-grid Itô. -/
theorem timePrimitive_add_stieltjes_meshVariation_bound
    (d : ℝ → ℝ) (hi : ∀ s t, IntervalIntegrable d volume s t) (D : ℝ≥0)
    (hD : ∀ r, ‖d r‖ ≤ (D:ℝ))
    (kL kU : StieltjesFunction ℝ≥0) (T : ℝ≥0) (n : ℕ) :
    let V := fun t : ℝ≥0 => timeIntegralPrimitive d t + (kL t-kU t)
    (∑ j ∈ Finset.range (n+1), |V (uniformItoTime T n (j+1)) - V (uniformItoTime T n j)|) ≤
      (D:ℝ)*(T:ℝ) + (kL T-kL 0) + (kU T-kU 0) := by
  intro V
  let t := uniformItoTime T n
  have ht (j : ℕ) : t j ≤ t (j+1) := uniformItoTime_mono T n (Nat.le_succ _)
  let L (j : ℕ) := kL (t (j+1)) - kL (t j)
  let R (j : ℕ) := kU (t (j+1)) - kU (t j)
  let V₀ (j : ℕ) := |timeIntegralPrimitive d (t (j+1))-timeIntegralPrimitive d (t j)|
  have hL (j : ℕ) : 0 ≤ L j := sub_nonneg.mpr (kL.mono (ht j))
  have hR (j : ℕ) : 0 ≤ R j := sub_nonneg.mpr (kU.mono (ht j))
  have hOne (j : ℕ) : |V (t (j+1)) - V (t j)| ≤ V₀ j + L j + R j := by
    have he : V (t (j+1)) - V (t j) =
        (timeIntegralPrimitive d (t (j+1))-timeIntegralPrimitive d (t j)) + L j - R j := by
      unfold V L R
      ring
    rw [he]
    calc
      _ ≤ |(timeIntegralPrimitive d (t (j+1))-timeIntegralPrimitive d (t j)) + L j| + |R j| :=
        abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (hR j)]
        gcongr
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (hL j)])
  have hSum (k : ℝ≥0 → ℝ) :
      (∑ j ∈ Finset.range (n+1), (k (t (j+1)) - k (t j))) = k T - k 0 := by
    simpa only [t,uniformItoTime_zero,uniformItoTime_last] using
      (Finset.sum_range_sub (fun j => k (t j)) (n+1))
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (V₀ j + L j + R j) := Finset.sum_le_sum (fun j _ => hOne j)
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib,L,R,hSum]
      exact add_le_add (add_le_add (boundedRate_meshVariation_le d hi D hD T n) le_rfl) le_rfl

/-- The exact scalar Itô expectation across a compact interval when the
finite-variation part includes the two continuous Stieltjes regulators. -/
theorem boundedIntrinsicStieltjes_dynkin_at_zero
    (hM : Martingale M F μ) (hComp : Martingale (fun u => M u * M u - A u) F μ)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    (hJa : StronglyAdapted F J)
    (B Bx : ℝ≥0)
    (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (B : ℝ))
    (hXb : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω‖ ≤ (Bx : ℝ))
    (rate : Ω → ℝ → ℝ)
    (hA : ∀ᵐ ω ∂μ, ∀ t, A t ω = timeIntegralPrimitive (rate ω) t)
    (hi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (rate ω) volume u v)
    (C : ℝ≥0) (hcb : ∀ᵐ ω ∂μ, ∀ u, 0 ≤ rate ω u ∧ rate ω u ≤ (C : ℝ))
    (drift : Ω → ℝ → ℝ)
    (hJ : ∀ᵐ ω ∂μ, ∀ t, J t ω = timeIntegralPrimitive (drift ω) t)
    (hdi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (drift ω) volume u v)
    (Dr : ℝ≥0) (hdb : ∀ᵐ ω ∂μ, ∀ u, ‖drift ω u‖ ≤ (Dr : ℝ))
    (kL kU : Ω → StieltjesFunction ℝ≥0)
    (hkLc : ∀ᵐ ω ∂μ, Continuous (kL ω)) (hkUc : ∀ᵐ ω ∂μ, Continuous (kU ω))
    (hKa : StronglyAdapted F (fun t ω => kL ω t-kU ω t))
    {initial : Ω → ℝ}
    (hXJ : ∀ᵐ ω ∂μ, ∀ t, X t ω = initial ω + ((J t ω + (kL ω t-kU ω t)) + M t ω))
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (D E : ℝ≥0)
    (hf' : ∀ x, ‖deriv f x‖ ≤ (D : ℝ))
    (hf'' : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (E : ℝ))
    (T : ℝ≥0) (U : Set Ω) (hU : MeasurableSet[F 0] U)
    (K : ℝ≥0) (hKb : ∀ᵐ ω ∂μ, (kL ω T-kL ω 0)+(kU ω T-kU ω 0) ≤ (K:ℝ)) :
    (∫ ω in U, f (X T ω) - f (X 0 ω) ∂μ) =
      (∫ ω in U,
        (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv f (X r.toNNReal ω) * drift ω r) +
        ((∫ r in Icc (0 : ℝ≥0) T, deriv f (X r ω) ∂(kL ω).measure) -
         ∫ r in Icc (0 : ℝ≥0) T, deriv f (X r ω) ∂(kU ω).measure) ∂μ) +
      (1/2 : ℝ) * (∫ ω in U, (∫ r in Ioc (0 : ℝ) (T : ℝ),
        iteratedDeriv 2 f (X r.toNNReal ω) * rate ω r) ∂μ) := by
  let V (t : ℝ≥0) (ω : Ω) := J t ω + (kL ω t-kU ω t)
  let W (t : ℝ≥0) (ω : Ω) := deriv f (X t ω)
  let L (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n+1), W (uniformItoTime T n j) ω *
    (V (uniformItoTime T n (j+1)) ω - V (uniformItoTime T n j) ω)
  let L₀ (ω : Ω) :=
    (∫ r in Ioc (0 : ℝ) (T : ℝ), W r.toNNReal ω * drift ω r) +
    ((∫ r in Icc (0 : ℝ≥0) T, W r ω ∂(kL ω).measure) - ∫ r in Icc (0 : ℝ≥0) T, W r ω ∂(kU ω).measure)
  let Vb : ℝ≥0 := Dr*T+K
  have hVa : StronglyAdapted F V := hJa.add hKa
  have hVb (n : ℕ) : ∀ᵐ ω ∂μ, (∑ j ∈ Finset.range (n+1),
      |V (uniformItoTime T n (j+1)) ω - V (uniformItoTime T n j) ω|) ≤ (Vb:ℝ) := by
    filter_upwards [hJ,hdi,hdb,hKb] with ω hj hi hb hk
    have h := timePrimitive_add_stieltjes_meshVariation_bound (drift ω) hi Dr hb (kL ω) (kU ω) T n
    apply le_trans (by simpa only [V,hj] using h)
    simp only [Vb,NNReal.coe_add,NNReal.coe_mul]
    linarith only [hk]
  have hVc : ∀ᵐ ω ∂μ, Tendsto (fun n => brownianQuadraticSum V
      (uniformItoTime T n) (n+1) ω) atTop (𝓝 0) := by
    filter_upwards [hJ,hdi,hkLc,hkUc] with ω hj hi hl hu
    simpa only [brownianQuadraticSum,V,hj] using
      timePrimitive_add_stieltjesNet_uniformIto_square_tendsto (drift ω) hi (kL ω) (kU ω) hl hu T
  have hCont : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hLm (n : ℕ) : AEStronglyMeasurable (L n) μ := by
    unfold L
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    exact ((hCont.comp_stronglyMeasurable ((hXa _).mono (F.le _))).aestronglyMeasurable).mul
      (((hVa _).mono (F.le _)).aestronglyMeasurable.sub ((hVa _).mono (F.le _)).aestronglyMeasurable)
  have hLb (n : ℕ) : ∀ᵐ ω ∂μ, ‖L n ω‖ ≤ (D:ℝ)*(Vb:ℝ) := by
    filter_upwards [hVb n] with ω hω
    unfold L
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun j =>
      (D:ℝ)*|V (uniformItoTime T n (j+1)) ω - V (uniformItoTime T n j) ω|)
        (fun j _ => ?_)).trans ?_)
    · rw [norm_mul,Real.norm_eq_abs (V _ _ - V _ _)]
      exact mul_le_mul_of_nonneg_right (hf' _) (abs_nonneg _)
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hω D.coe_nonneg
  have hLc : ∀ᵐ ω ∂μ, Tendsto (fun n => L n ω) atTop (𝓝 (L₀ ω)) := by
    filter_upwards [hJ,hdi,hkLc,hkUc,hXc] with ω hj hi hl hu hx
    have hw : Continuous (fun t => W t ω) := hCont.comp hx
    have hD := timeIntegralPrimitive_weightedSum_tendsto (drift ω) hi (fun t => W t ω) hw T
    have hS := stieltjesNet_uniformIto_weightedSum_tendsto (kL ω) (kU ω) hl hu
      (fun t => W t ω) T hw.continuousOn
    convert hD.add hS using 1
    funext n
    unfold L V
    simp only [hj]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hLinear := tendsto_integral_of_dominated_convergence (μ := μ.restrict U)
    (fun _ => (D:ℝ)*(Vb:ℝ)) (fun n => (hLm n).restrict) (integrable_const _)
    (fun n => ae_restrict_of_ae (hLb n)) (ae_restrict_of_ae hLc)
  exact boundedIntrinsicFiniteVariation_dynkin_at_zero hM hComp hXa hXc hVa B Bx hMb hXb
    hXJ rate hA hi C hcb f hf D E hf' hf'' T U hU Vb hVb hVc _ hLinear

#print axioms boundedIntrinsicStieltjes_dynkin_at_zero

end ExactSolIPS
