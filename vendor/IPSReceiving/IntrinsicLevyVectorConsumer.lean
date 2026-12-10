import IntrinsicLevyLocalizationConsumer
import ExactSolIPS.IntrinsicBrownianCharacteristic
import IntrinsicCompletionConsumer

/-! Polarization of the exact diagonal bracket condition for the
vector Lévy test. -/

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {X Y : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem stoppedProcess_aeContinuous
    (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω)) (τ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂μ, Continuous (fun t => stoppedProcess X τ t ω) := by
  filter_upwards [hXc] with ω h
  cases he : τ ω using WithTop.recTopCoe with
  | top =>
    simp only [stoppedProcess,he,min_eq_left le_top]
    change Continuous (fun t => X t ω)
    exact h
  | coe u =>
    simp only [stoppedProcess,he,← WithTop.coe_min]
    change Continuous (fun t => X (min t u) ω)
    exact h.comp (continuous_id.min continuous_const)

private theorem IsLocalMartingale.addContinuous
    (hX : IsLocalMartingale μ F X) (hY : IsLocalMartingale μ F Y)
    (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω))
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A) :
    IsLocalMartingale μ F (X+Y) := by
  obtain ⟨τ,hτ,hcoτ,hMτ⟩ := hX
  obtain ⟨σ,hσ,hcoσ,hMσ⟩ := hY
  let η (n : ℕ) (ω : Ω) := min (τ n ω) (σ n ω)
  refine ⟨η,fun n => (hτ n).min (hσ n),?_,?_⟩
  · filter_upwards [hcoτ,hcoσ] with ω hx hy
    refine ⟨fun a b hab => min_le_min (hx.1 hab) (hy.1 hab),fun t => ?_⟩
    obtain ⟨a,ha⟩ := hx.2 t
    obtain ⟨b,hb⟩ := hy.2 t
    exact ⟨max a b,lt_min (ha.trans_le (hx.1 (le_max_left _ _)))
      (hb.trans_le (hy.1 (le_max_right _ _)))⟩
  · intro n
    have hx := ExactSolIPS.Martingale.stoppedProcess_of_ae_continuous_paths (hMτ n)
      (stoppedProcess_aeContinuous hXc _) hNull (hσ n)
    have hy := ExactSolIPS.Martingale.stoppedProcess_of_ae_continuous_paths (hMσ n)
      (stoppedProcess_aeContinuous hYc _) hNull (hτ n)
    rw [stoppedProcess_stoppedProcess'] at hx hy
    have he : (fun ω => min (σ n ω) (τ n ω)) = η n := by funext ω; exact min_comm _ _
    have he' : (fun ω => min (τ n ω) (σ n ω)) = η n := rfl
    rw [he] at hx
    rw [he'] at hy
    exact hx.add hy

omit [IsProbabilityMeasure μ] in
private theorem IsLocalMartingale.constMul (hX : IsLocalMartingale μ F X) (c : ℝ) :
    IsLocalMartingale μ F (fun t ω => c * X t ω) := by
  obtain ⟨τ,hτ,hCover,hM⟩ := hX
  refine ⟨τ,hτ,hCover,fun n => ?_⟩
  exact (hM n).smul c

omit [IsProbabilityMeasure μ] in
private theorem IsLocalMartingale.real_zero : IsLocalMartingale μ F (0 : ℝ≥0 → Ω → ℝ) := by
  refine ⟨fun _ _ => ⊤,fun _ _ => by simp,ae_of_all _ fun _ => ⟨monotone_const, fun t => ?_⟩,
    fun _ => martingale_zero ℝ F μ⟩
  exact ⟨0, WithTop.coe_lt_top t⟩

private theorem IsLocalMartingale.finiteSumContinuous {ι : Type*} (S : Finset ι)
    (V : ι → ℝ≥0 → Ω → ℝ)
    (hV : ∀ i ∈ S, IsLocalMartingale μ F (V i))
    (hVc : ∀ i ∈ S, ∀ᵐ ω ∂μ, Continuous (fun t => V i t ω))
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A) :
    IsLocalMartingale μ F (∑ i ∈ S, V i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocalMartingale.real_zero
  | insert k S hk ih =>
    rw [Finset.sum_insert hk]
    apply IsLocalMartingale.addContinuous (hV k (Finset.mem_insert_self _ _))
      (ih (fun j hj => hV j (Finset.mem_insert_of_mem hj)) (fun j hj => hVc j (Finset.mem_insert_of_mem hj)))
      (hVc k (Finset.mem_insert_self _ _)) _ hNull
    have hAll (j : ι) : ∀ᵐ ω ∂μ, j ∈ S → Continuous (fun t => V j t ω) := by
      by_cases hj : j ∈ S
      · exact (hVc j (Finset.mem_insert_of_mem hj)).mono fun _ h _ => h
      · exact ae_of_all _ fun _ hh => (hj hh).elim
    have hFinite : ∀ᵐ ω ∂μ, ∀ j ∈ S, Continuous (fun t => V j t ω) := by
      classical
      exact (S.eventually_all).2 (fun j hj => (hAll j).mono (fun _ h => h hj))
    filter_upwards [hFinite] with ω hω
    simp only [Finset.sum_apply]
    exact continuous_finsetSum _ hω

/-- A fixed real linear combination of the normalized vector martingales
has the scalar deterministic bracket rate equal to the squared Euclidean
norm of its coefficients. -/
theorem intrinsicLinearCombination_constantBracket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → ℝ≥0 → Ω → ℝ)
    (hV : ∀ i, IsLocalMartingale μ F (V i))
    (hVc : ∀ i, ∀ᵐ ω ∂μ, Continuous (fun t => V i t ω))
    (hComp : ∀ i j, IsLocalMartingale μ F
      (fun t ω => V i t ω * V j t ω - if i = j then (t:ℝ) else 0))
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (ξ : ι → ℝ) :
    let W := fun t ω => ∑ i, ξ i * V i t ω
    IsLocalMartingale μ F W ∧ IsLocalMartingale μ F
      (fun t ω => W t ω * W t ω - (∑ i, (ξ i)^2)*(t:ℝ)) := by
  classical
  intro W
  let term (i j : ι) (t : ℝ≥0) (ω : Ω) :=
    (ξ i * ξ j) * (V i t ω * V j t ω - if i = j then (t:ℝ) else 0)
  have hterm (i j : ι) : IsLocalMartingale μ F (term i j) :=
    (hComp i j).constMul _
  have htermC (i j : ι) : ∀ᵐ ω ∂μ, Continuous (fun t => term i j t ω) := by
    filter_upwards [hVc i, hVc j] with ω hi hj
    by_cases h : i=j
    · subst i
      simp only [term,ite_true]
      exact continuous_const.mul ((hj.mul hj).sub NNReal.continuous_coe)
    · simp only [term,h,ite_false]
      exact continuous_const.mul ((hi.mul hj).sub continuous_const)
  have hS : IsLocalMartingale μ F (∑ p : ι × ι, term p.1 p.2) :=
    IsLocalMartingale.finiteSumContinuous Finset.univ (fun p : ι × ι => term p.1 p.2)
      (fun p _ => hterm p.1 p.2) (fun p _ => htermC p.1 p.2) hNull
  have hW : IsLocalMartingale μ F (∑ i, fun t ω => ξ i * V i t ω) :=
    IsLocalMartingale.finiteSumContinuous Finset.univ
      (fun i t ω => ξ i * V i t ω) (fun i _ => (hV i).constMul (ξ i))
      (fun i _ => (hVc i).mono fun _ hc => continuous_const.mul hc) hNull
  have hWe : W = ∑ i, fun t ω => ξ i * V i t ω := by
    funext t ω
    simp only [W,Finset.sum_apply]
  refine ⟨hWe.symm ▸ hW,?_⟩
  have he : (fun t ω => W t ω * W t ω - (∑ i, (ξ i)^2)*(t:ℝ)) =
      ∑ p : ι × ι, term p.1 p.2 := by
    funext t ω
    simp only [W,Finset.sum_apply,Fintype.sum_prod_type,term,mul_sub,Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,pow_two]
  exact he.symm ▸ hS


/-- On a basis whose initial filtration contains all null sets, the intrinsic
diagonal bracket identifies the conditional law of every vector increment. -/
theorem intrinsicVector_gaussianIncrementCharacteristic_of_constantBracket
    {ι : Type*} [Fintype ι] [DecidableEq ι] (V : ℝ≥0 → Ω → ι → ℝ)
    (hV : ∀ i, IsLocalMartingale μ F (fun t ω => V t ω i))
    (hVa : StronglyAdapted F V) (hVc : ∀ᵐ ω ∂μ, Continuous (fun t => V t ω))
    (hV0 : V 0 =ᵐ[μ] 0)
    (hComp : ∀ i j, IsLocalMartingale μ F
      (fun t ω => V t ω i * V t ω j - if i = j then (t : ℝ) else 0))
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A) :
    HasGaussianIncrementCharacteristic V F μ := by
  apply hasGaussianIncrementCharacteristic_of_trigonometricDynkin hVa hVc
  intro ξ f hf s t hst U hU
  let W : ℝ≥0 → Ω → ℝ := fun r ω => ∑ i, ξ i * V r ω i
  let k : ℝ≥0 := ⟨∑ i, (ξ i) ^ 2, Finset.sum_nonneg fun i _ => sq_nonneg (ξ i)⟩
  have hW := intrinsicLinearCombination_constantBracket (fun i r ω => V r ω i) hV
    (fun i => hVc.mono fun _ hc => (continuous_apply i).comp hc) hComp hNull ξ
  have hWa : StronglyAdapted F W := by
    intro r
    apply Measurable.stronglyMeasurable
    have := (hVa r).measurable
    fun_prop
  have hWc : ∀ᵐ ω ∂μ, Continuous (fun r => W r ω) :=
    hVc.mono (fun _ hc => continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).comp hc))
  have hW0 : ∀ᵐ ω ∂μ, W 0 ω = 0 := by
    filter_upwards [hV0] with ω hω
    change V 0 ω = 0 at hω
    simp [W, hω]
  have hSmooth : ContDiff ℝ 2 f := by
    rcases hf with rfl | rfl
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
  have hEvalBound : ∀ x, ‖f x‖ ≤ (1 : ℝ) := by
    intro x
    rcases hf with rfl | rfl
    · simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one x
    · simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one x
  have hDerivBound : ∀ x, ‖deriv f x‖ ≤ (1 : ℝ) := by
    intro x
    rcases hf with rfl | rfl
    · simpa only [Real.deriv_cos, norm_neg, Real.norm_eq_abs] using Real.abs_sin_le_one x
    · simpa only [Real.deriv_sin, Real.norm_eq_abs] using Real.abs_cos_le_one x
  have hSecond : iteratedDeriv 2 f = fun x => -f x := by
    rcases hf with rfl | rfl
    · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, Real.deriv_cos']
      funext x
      simpa only [Pi.neg_def, Real.deriv_sin] using (deriv.neg (f := Real.sin) (x := x))
    · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, Real.deriv_sin,
        Real.deriv_cos']
  have hSecondBound : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (1 : ℝ) := by
    simpa only [hSecond, norm_neg] using hEvalBound
  exact intrinsicConstantBracket_dynkin hW.1 hWa hWc hW0 k hW.2 hNull
    f hSmooth 1 1 1 hEvalBound hDerivBound hSecondBound s t hst U hU


/-- The characteristic identity descends from the complete augmented basis to
the original process and its original filtration. The ambient sample space
need not be complete. -/
theorem intrinsicVector_gaussianIncrementCharacteristic
    {ι : Type*} [Fintype ι] [DecidableEq ι] (V : ℝ≥0 → Ω → ι → ℝ)
    (hV : ∀ i, IsLocalMartingale μ F (fun t ω => V t ω i))
    (hVa : StronglyAdapted F V) (hVc : ∀ᵐ ω ∂μ, Continuous (fun t => V t ω))
    (hV0 : V 0 =ᵐ[μ] 0)
    (hComp : ∀ i j, IsLocalMartingale μ F
      (fun t ω => V t ω i * V t ω j - if i = j then (t : ℝ) else 0)) :
    HasGaussianIncrementCharacteristic V F μ := by
  let Fc := completionFiltration F μ
  let G := nullAugmentedFiltration Fc μ.completion
  let Vc (t : ℝ≥0) (ω : NullMeasurableSpace Ω μ) := V t ω
  have : IsProbabilityMeasure μ.completion := completion_probability μ
  have hVC (i : ι) : IsLocalMartingale μ.completion G (fun t ω => Vc t ω i) :=
    localMartingale_completedNullAugmentation (hV i)
  have hVaC : StronglyAdapted G Vc := fun t =>
    (hVa t).mono (le_nullAugmentedFiltration Fc μ.completion t)
  have hVcC : ∀ᵐ ω ∂μ.completion, Continuous (fun t => Vc t ω) := hVc
  have hV0C : Vc 0 =ᵐ[μ.completion] 0 := hV0
  have hCompC (i j : ι) : IsLocalMartingale μ.completion G
      (fun t ω => Vc t ω i * Vc t ω j - if i = j then (t : ℝ) else 0) :=
    localMartingale_completedNullAugmentation (hComp i j)
  have hCG : HasGaussianIncrementCharacteristic Vc G μ.completion :=
    intrinsicVector_gaussianIncrementCharacteristic_of_constantBracket Vc hVC hVaC hVcC hV0C
      hCompC (nullAugmentedFiltration_null_initial Fc μ.completion)
  intro s t hst U hU ξ
  have hUC : MeasurableSet[G s] U := le_nullAugmentedFiltration Fc μ.completion s U hU
  let g (ω : Ω) : ℂ := Complex.exp
    (Complex.ofReal (∑ i, ξ i * (V t ω i - V s ω i)) * Complex.I)
  have hUm : MeasurableSet U := F.le s U hU
  have hg : Measurable g := by
    have := ((hVa t).mono (F.le t)).measurable
    have := ((hVa s).mono (F.le s)).measurable
    fun_prop
  have hIntegral : (∫ ω : NullMeasurableSpace Ω μ in U, g ω ∂μ.completion) =
      ∫ ω in U, g ω ∂μ := by
    rw [← integral_indicator hUm.nullMeasurableSet, ← integral_indicator hUm]
    have hPres := measurePreserving_completion_id (μ := μ)
    have hgInd : AEStronglyMeasurable (U.indicator g) (μ.completion.map (completionForget μ)) :=
      hPres.map_eq.symm ▸ (hg.indicator hUm).aestronglyMeasurable
    have hTransport := (integral_map hPres.measurable.aemeasurable hgInd).symm
    rw [hPres.map_eq] at hTransport
    exact hTransport
  have hEval := hCG hst hUC ξ
  change (∫ ω : NullMeasurableSpace Ω μ in U, g ω ∂μ.completion) =
    Complex.ofReal (μ U).toReal *
      Complex.exp (Complex.ofReal (-((↑(t - s) : ℝ) * ∑ i, (ξ i) ^ 2) / 2)) at hEval
  rw [hIntegral] at hEval
  exact hEval

/-- The original normalized local martingales themselves are independent
Brownian drivers, with joint increments independent of the original past. -/
theorem intrinsicVector_brownian_of_constantBracket
    {ι : Type*} [Fintype ι] [DecidableEq ι] (V : ℝ≥0 → Ω → ι → ℝ)
    (hV : ∀ i, IsLocalMartingale μ F (fun t ω => V t ω i))
    (hVa : StronglyAdapted F V) (hVc : ∀ᵐ ω ∂μ, Continuous (fun t => V t ω))
    (hV0 : V 0 =ᵐ[μ] 0)
    (hComp : ∀ i j, IsLocalMartingale μ F
      (fun t ω => V t ω i * V t ω j - if i = j then (t : ℝ) else 0)) :
    (∀ i, IsBrownianReal (fun t ω => V t ω i) μ) ∧
      iIndepFun (fun i ω t => V t ω i) μ ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
        Indep (MeasurableSpace.comap (V t - V s) inferInstance) (F s) μ) := by
  have h := intrinsicVector_gaussianIncrementCharacteristic V hV hVa hVc hV0 hComp
  exact ⟨h.isBrownianReal hVa hV0 hVc, h.iIndepFun_paths hVa hV0, fun {s t} hst =>
    h.indep_increment hVa (s := s) (t := t) hst⟩

/-- Scalar Lévy characterization in the exact driver form used by the
interior scalar family, on the original possibly incomplete basis. -/
theorem intrinsicScalar_brownian_of_constantBracket
    (hX : IsLocalMartingale μ F X) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω)) (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0)
    (hComp : IsLocalMartingale μ F (fun t ω => X t ω * X t ω - (t : ℝ))) :
    IsBrownianReal X μ ∧
      (∀ s t : ℝ≥0, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω => X t ω - X s ω) inferInstance) (F s) μ) := by
  let V (t : ℝ≥0) (ω : Ω) (_ : Fin 1) := X t ω
  have hVa : StronglyAdapted F V := by
    intro t
    have hEmbed : Continuous (fun x : ℝ => fun _ : Fin 1 => x) :=
      continuous_pi fun _ => continuous_id
    exact hEmbed.comp_stronglyMeasurable (hXa t)
  have hVc : ∀ᵐ ω ∂μ, Continuous (fun t => V t ω) :=
    hXc.mono fun _ hc => continuous_pi fun _ => hc
  have hV0 : V 0 =ᵐ[μ] 0 := by
    filter_upwards [hX0] with ω hω
    exact funext (fun _ => hω)
  have hCompV (i j : Fin 1) : IsLocalMartingale μ F
      (fun t ω => V t ω i * V t ω j - if i = j then (t : ℝ) else 0) := by
    simp only [V, Subsingleton.elim i j, ite_true]
    exact hComp
  have h := intrinsicVector_gaussianIncrementCharacteristic V (fun _ => hX) hVa hVc hV0 hCompV
  exact ⟨h.isBrownianReal hVa hV0 hVc 0, fun _ _ hst => h.indep_increment_coord hVa hst 0⟩

#print axioms intrinsicLinearCombination_constantBracket
#print axioms intrinsicVector_gaussianIncrementCharacteristic
#print axioms intrinsicVector_brownian_of_constantBracket
#print axioms intrinsicScalar_brownian_of_constantBracket
#print axioms intrinsicVector_gaussianIncrementCharacteristic_of_constantBracket

end ExactSolIPS
