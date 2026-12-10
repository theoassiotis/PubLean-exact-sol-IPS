import IntrinsicReflectedTransformDataConsumer
import IntrinsicScalarLampertiStoppedConsumer
import InterlacingDiffusions.Analysis.ScalarLamperti

/-! The normalized residuals on a genuine compact reflected prefix have
the same stopped unit clock and exact zero off-diagonal covariations. -/

open Filter Function MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic InterlacingDiffusions.Reflection
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ}

/-- Lamperti residual with the actual signed Stieltjes term. -/
def reflectedLampertiResidual (a b : ℝ → ℝ) (c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (kL kU : Ω → StieltjesFunction ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  let φ := scalarLampertiPrimitive a c
  let w (s : ℝ≥0) := deriv φ (X s ω)
  φ (X t ω) - φ (X 0 ω) -
    vandermondeTimePrimitive (fun r ξ => scalarDiffusionGenerator a b φ (X r ξ)) t ω -
    stieltjesNetPrimitive (kL ω) (kU ω) w t

/-- The bounded reflected Lamperti equations and their literal mixed
compensators, without introducing a Brownian input into the local proof. -/
theorem intrinsicReflected_lamperti_stopped_martingales
    {ι : Type*} [DecidableEq ι]
    (X M : ι → ℝ≥0 → Ω → ℝ) (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    {a : ℝ → ℝ} (b : ι → ℝ → ℝ) (ha : Continuous a) (hb : ∀ i, Continuous (b i))
    {I : Set ℝ} (R : ∀ i, ScalarDiffusionRegularOn a (b i) I)
    (i₀ : ι) {c l u : ℝ} (hc : c ∈ I) (hlu : l ≤ u) (hseg : Icc l u ⊆ I)
    (hNull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[F 0] S)
    (hXa : ∀ i, StronglyAdapted F (X i)) (hXc : ∀ i ω, Continuous (X i · ω))
    (hMa : ∀ i, StronglyAdapted F (M i)) (hMc : ∀ i, ∀ᵐ ω ∂μ, Continuous (M i · ω))
    (hMl : ∀ i, IsLocalMartingale μ F (M i))
    (hComp : ∀ i j, IsLocalMartingale μ F (fun t ω => M i t ω*M j t ω -
      if i=j then vandermondeTimePrimitive (fun r ξ => 2*a (X i r ξ)) t ω else 0))
    (hKc : ∀ i ω, Continuous (kL i ω) ∧ Continuous (kU i ω))
    (hK0 : ∀ i ω, kL i ω 0 = 0 ∧ kU i ω 0 = 0)
    (hKa : ∀ i, StronglyAdapted F (fun t ω => kL i ω t-kU i ω t))
    (hEq : ∀ i, ∀ᵐ ω ∂μ, ∀ t, X i t ω = X i 0 ω +
      ((vandermondeTimePrimitive (fun r ξ => b i (X i r ξ)) t ω +
        (kL i ω t-kU i ω t))+M i t ω))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (T K : ℝ≥0) (hτT : ∀ ω, τ ω ≤ T)
    (hRange : ∀ i ω t, t ≤ τ ω → X i t ω ∈ Icc l u)
    (hK : ∀ i ω t, t ≤ τ ω → kL i ω t ≤ (K:ℝ) ∧ kU i ω t ≤ (K:ℝ)) :
    let U (i : ι) := reflectedLampertiResidual a (b i) c (X i) (kL i) (kU i)
    (∀ i, Martingale (finiteStoppedReal (U i) τ) F μ) ∧
    ∀ i j, Martingale (fun t ω => finiteStoppedReal (U i) τ t ω*finiteStoppedReal (U j) τ t ω -
      if i=j then ((min t (τ ω) : ℝ≥0):ℝ) else 0) F μ := by
  intro U
  let q (z : ℝ) := 2*a z
  let qι (i : ι) := vandermondeStoppedRate (X i) q 0 τ
  let bι (i : ι) := vandermondeStoppedRate (X i) (b i) 0 τ
  let Y (i : ι) := finiteStoppedReal (X i) τ
  let N (i : ι) := finiteStoppedReal (M i) τ
  let L (i : ι) (ω : Ω) := stoppedStieltjes (kL i ω) (τ ω)
  let V (i : ι) (ω : Ω) := stoppedStieltjes (kU i ω) (τ ω)
  have hq : Continuous q := continuous_const.mul ha
  have hBounds (g : ℝ → ℝ) (hg : Continuous g) : ∃ D : ℝ≥0,
      ∀ i ω t, t ≤ τ ω → ‖g (X i t ω)‖ ≤ (D:ℝ) := by
    obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc l u) hg.continuousOn
    exact ⟨⟨max D 0,le_max_right _ _⟩,fun i ω t ht =>
      (hD _ (hRange i ω t ht)).trans (le_max_left _ _)⟩
  obtain ⟨Bx,hBx⟩ := hBounds id continuous_id
  obtain ⟨C,hC⟩ := hBounds q hq
  choose D hD using (fun i => hBounds (b i) (hb i))
  let B (i : ι) : ℝ≥0 := 2*Bx+D i*T+(K+K)
  have hYa (i : ι) : StronglyAdapted F (Y i) := by
    change StronglyAdapted F (finiteStoppedReal (X i) τ)
    rw [finiteStoppedReal_eq]
    exact (hXa i).stoppedProcess (hXc i) hτ
  have hYc (i : ι) (ω : Ω) : Continuous (Y i · ω) :=
    (hXc i ω).comp (continuous_id.min continuous_const)
  have hYb (i : ι) : ∀ᵐ ω ∂μ, ∀ t, ‖Y i t ω‖ ≤ (Bx : ℝ) :=
    ae_of_all _ fun ω t => hBx i ω _ (min_le_right _ _)
  have hLc (i : ι) (ω : Ω) : Continuous (L i ω) :=
    (hKc i ω).1.comp (continuous_id.min continuous_const)
  have hVc (i : ι) (ω : Ω) : Continuous (V i ω) :=
    (hKc i ω).2.comp (continuous_id.min continuous_const)
  have hLV (i : ι) :
      StronglyAdapted F (fun t ω => L i ω t - V i ω t) := by
    change StronglyAdapted F (finiteStoppedReal (fun t ω => kL i ω t-kU i ω t) τ)
    rw [finiteStoppedReal_eq]
    exact (hKa i).stoppedProcess (fun ω => (hKc i ω).1.sub (hKc i ω).2) hτ
  have hKL (i : ι) (ω : Ω) (t : ℝ≥0) : L i ω t-L i ω 0 ≤ (K:ℝ) := by
    simpa only [L,stoppedStieltjes_apply,zero_min,(hK0 i ω).1,sub_zero] using
      (hK i ω (min t (τ ω)) (min_le_right _ _)).1
  have hKV (i : ι) (ω : Ω) (t : ℝ≥0) : V i ω t-V i ω 0 ≤ (K:ℝ) := by
    simpa only [V,stoppedStieltjes_apply,zero_min,(hK0 i ω).2,sub_zero] using
      (hK i ω (min t (τ ω)) (min_le_right _ _)).2
  have hYE (i : ι) : ∀ᵐ ω ∂μ, ∀ t, Y i t ω = Y i 0 ω +
      ((vandermondeTimePrimitive (bι i) t ω+(L i ω t-V i ω t))+N i t ω) := by
    filter_upwards [hEq i] with ω he t
    simp only [Y,N,finiteStoppedReal,L,V,stoppedStieltjes_apply,zero_min,bι,stoppedTimePrimitive_at_zero]
    exact he _
  have hNb (i : ι) : ∀ᵐ ω ∂μ, ∀ t, ‖N i t ω‖ ≤ (B i:ℝ) := by
    filter_upwards [hYE i,hYb i] with ω he hy t
    let D₀ := vandermondeTimePrimitive (bι i) t ω
    have hD₀ : ‖D₀‖ ≤ (D i:ℝ)*(T:ℝ) := by
      unfold D₀ bι
      rw [stoppedTimePrimitive_at_zero]
      apply (norm_stoppedTimePrimitive_le (X i) (b i) τ (D i) (hD i i) t ω).trans
      exact mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.mpr ((min_le_right _ _).trans (hτT ω))) (D i).coe_nonneg
    have hKL' : ‖L i ω t‖ ≤ (K:ℝ) := by
      have h₀ := (L i ω).mono (show (0:ℝ≥0) ≤ t from bot_le)
      have hZ : L i ω 0 = 0 := by simp [L,(hK0 i ω).1]
      rw [hZ] at h₀
      rw [Real.norm_of_nonneg h₀]
      simpa only [hZ,sub_zero] using hKL i ω t
    have hKV' : ‖V i ω t‖ ≤ (K:ℝ) := by
      have h₀ := (V i ω).mono (show (0:ℝ≥0) ≤ t from bot_le)
      have hZ : V i ω 0 = 0 := by simp [V,(hK0 i ω).2]
      rw [hZ] at h₀
      rw [Real.norm_of_nonneg h₀]
      simpa only [hZ,sub_zero] using hKV i ω t
    have hn : N i t ω = Y i t ω - Y i 0 ω - (D₀+(L i ω t-V i ω t)) := by
      unfold D₀
      linarith only [he t]
    rw [hn]
    have h := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hy t) (hy 0)))
      ((norm_add_le _ _).trans (add_le_add hD₀ ((norm_sub_le _ _).trans (add_le_add hKL' hKV')))))
    simpa only [B,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,two_mul,add_assoc] using h
  have hN (i : ι) : Martingale (N i) F μ :=
    boundedStopped_intrinsic_martingale hNull (hMl i) (hMa i) (hMc i) hτ (B i) (hNb i)
  let A (i j : ι) (t : ℝ≥0) (ω : Ω) :=
    if i=j then vandermondeTimePrimitive (fun r ξ => q (X i r ξ)) t ω else 0
  let As (i j : ι) (t : ℝ≥0) (ω : Ω) :=
    if i=j then vandermondeTimePrimitive (qι i) t ω else 0
  have hAs (i j : ι) : As i j = finiteStoppedReal (A i j) τ := by
    funext t ω
    by_cases he : i=j
    · subst j
      simpa only [As,A,ite_true,finiteStoppedReal,qι] using
        stoppedTimePrimitive_at_zero (X i) q τ t ω
    · simp only [As,A,he,ite_false,finiteStoppedReal]
  have hAa (i j : ι) : StronglyAdapted F (A i j) := by
    by_cases he : i=j
    · simpa only [A,he,ite_true] using vandermondeTimePrimitive_adapted
        (vandermondeState_isStronglyProgressive (hXa i) (hXc i) hq.measurable)
    · simp only [A,he,ite_false]
      exact fun _ => stronglyMeasurable_const
  have hAc (i j : ι) : ∀ᵐ ω ∂μ, Continuous (A i j · ω) := by
    apply ae_of_all
    intro ω
    by_cases he : i=j
    · subst j
      simp only [A,ite_true]
      exact vandermondeTimePrimitive_continuous (fun t =>
        (hq.comp ((hXc i ω).comp continuous_real_toNNReal)).intervalIntegrable 0 ↑t)
    · simp only [A,he,ite_false]
      exact continuous_const
  have hAb (i j : ι) : ∀ᵐ ω ∂μ, ∀ t, ‖finiteStoppedReal (A i j) τ t ω‖ ≤ ((C*T : ℝ≥0):ℝ) := by
    apply ae_of_all
    intro ω t
    by_cases he : i=j
    · subst j
      simp only [finiteStoppedReal,A,ite_true,NNReal.coe_mul]
      apply (norm_stoppedTimePrimitive_le (X i) q τ C (hC i) t ω).trans
      exact mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.mpr ((min_le_right _ _).trans (hτT ω))) C.coe_nonneg
    · simp only [finiteStoppedReal,A,he,ite_false,norm_zero,NNReal.coe_nonneg]
  have hNC (i j : ι) : Martingale (fun t ω => N i t ω*N j t ω-As i j t ω) F μ := by
    rw [hAs i j]
    exact boundedStopped_intrinsic_compensatedProduct hNull (hComp i j) (hMa i) (hMa j) (hAa i j)
      (hMc i) (hMc j) (hAc i j) hτ (B i) (B j) (C*T) (hNb i) (hNb j) (hAb i j)
  let φ := scalarLampertiPrimitive a c
  obtain ⟨f,hf,hfS,⟨F₁,F₂,hf₁,hf₂⟩,hfe⟩ :=
    exists_scalar_C2_segment_extension (R i₀).isOpen ((R i₀).lampertiPrimitive_contDiffOn hc) hlu hseg
  obtain ⟨Fb,hfb⟩ := continuous_compactSupport_real_bound f hf.continuous hfS
  have hloc (i : ι) (t : ℝ≥0) (ω : Ω) : f =ᶠ[𝓝 (Y i t ω)] φ :=
    hfe _ (hRange i ω _ (min_le_right _ _))
  have hfpos (i : ι) (ω : Ω) (t : ℝ≥0) : 0 ≤ deriv f (Y i t ω) := by
    rw [(hloc i t ω).deriv_eq]
    change 0 ≤ deriv (scalarLampertiPrimitive a c) (X i (min t (τ ω)) ω)
    rw [((R i).hasDerivAt_lampertiPrimitive hc
      (hseg (hRange i ω (min t (τ ω)) (min_le_right _ _)))).deriv]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hqP (i : ι) : IsStronglyProgressive F (qι i) :=
    stronglyProgressive_stoppedRate_zero (hXa i) (hXc i) hq.measurable hτ
  have hbP (i : ι) : IsStronglyProgressive F (bι i) :=
    stronglyProgressive_stoppedRate_zero (hXa i) (hXc i) (hb i).measurable hτ
  have hqm (i : ι) : Measurable (uncurry (qι i)) :=
    measurable_stoppedRate_zero (hXa i) (hXc i) hq.measurable hτ
  have hbm (i : ι) : Measurable (uncurry (bι i)) :=
    measurable_stoppedRate_zero (hXa i) (hXc i) (hb i).measurable hτ
  have hqB (i : ι) (t : ℝ≥0) (ω : Ω) : 0 ≤ qι i t ω ∧ qι i t ω ≤ (C:ℝ) :=
    ⟨stoppedRate_nonneg_of_prefix (X i) q τ (fun ω t ht =>
      mul_nonneg (by norm_num) ((R i).positive _ (hseg (hRange i ω t ht))).le) t ω,
      (le_abs_self _).trans (stoppedRate_norm_le_of_prefix (X i) q τ C (hC i) t ω)⟩
  have hbB (i : ι) (ω : Ω) (t : ℝ≥0) : ‖bι i t ω‖ ≤ (D i:ℝ) :=
    stoppedRate_norm_le_of_prefix (X i) (b i) τ (D i) (hD i i) t ω
  have hCap (i : ι) (ω : Ω) (t : ℝ≥0) (ht : T < t) : qι i t ω = 0 ∧ bι i t ω = 0 := by
    have hStop : ¬ t ≤ τ ω := not_le_of_gt ((hτT ω).trans_lt ht)
    simp only [qι,bι,vandermondeStoppedRate,zero_add,tsub_zero,hStop,and_false,ite_false,and_self]
  let β (i : ι) (t : ℝ≥0) (ω : Ω) := deriv f (Y i t ω)*bι i t ω +
    (1/2:ℝ)*iteratedDeriv 2 f (Y i t ω)*qι i t ω
  let Z (i : ι) (t : ℝ≥0) (ω : Ω) := f (Y i t ω)-f (Y i 0 ω) -
    vandermondeTimePrimitive (β i) t ω -
    signedStieltjesIntegral (L i) (V i) (fun r ξ => deriv f (Y i r ξ)) t ω
  have hPack (i : ι) : ∃ H : BoundedIntrinsicTransform μ F,
      H.X = Y i ∧ H.M = N i ∧ H.f = f ∧ H.U = Z i :=
    boundedIntrinsicStieltjes_transformData (qι i) (bι i) (hqP i) (hbP i) (hqm i) (hbm i)
      C (D i) T (hqB i) (hbB i) (hCap i) (hN i) (by simpa only [As,ite_true] using hNC i i)
      (hYa i) (hYc i) (B i) Bx (hNb i) (hYb i) (L i) (V i) (hLc i) (hVc i)
      (hLV i) K (hKL i) (hKV i) (hYE i) f hf Fb F₁ F₂ hfb hf₁ hf₂ (hfpos i)
  choose H hHX hHM hHf hHU using hPack
  have hβ (i : ι) : β i = vandermondeStoppedRate (X i) (scalarDiffusionGenerator a (b i) φ) 0 τ := by
    funext t ω
    by_cases he : 0 < t ∧ t ≤ τ ω
    · have hFirst := (hloc i t ω).deriv_eq
      have hSecond := (hloc i t ω).iteratedDeriv_eq 2
      have hIter : iteratedDeriv 2 φ = deriv (deriv φ) := by
        rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
      unfold β
      rw [hFirst,hSecond,hIter]
      simp only [bι,qι,vandermondeStoppedRate,zero_add,tsub_zero,he.1,he.2,and_self,ite_true,
        Y,finiteStoppedReal,min_eq_left he.2,scalarDiffusionGenerator,q]
      ring
    · simp only [β,bι,qι,vandermondeStoppedRate,zero_add,tsub_zero,he,ite_false,mul_zero,add_zero]
  have hZU (i : ι) : Z i = finiteStoppedReal (U i) τ := by
    funext t ω
    have hwStopped : (fun r : ℝ≥0 => deriv f (Y i r ω)) =
        fun r => (fun s : ℝ≥0 => deriv φ (X i s ω)) (min r (τ ω)) := by
      funext r
      exact (hloc i r ω).deriv_eq
    have hSt : signedStieltjesIntegral (L i) (V i) (fun r ξ => deriv f (Y i r ξ)) t ω =
        stieltjesNetPrimitive (kL i ω) (kU i ω) (fun r : ℝ≥0 => deriv φ (X i r ω)) (min t (τ ω)) := by
      change stieltjesNetPrimitive (L i ω) (V i ω) (fun r => deriv f (Y i r ω)) t = _
      rw [hwStopped]
      exact stieltjesNetPrimitive_stopped_weight (kL i ω) (kU i ω)
        (fun r => deriv φ (X i r ω)) (τ ω) t
    have hFe (r : ℝ≥0) : f (Y i r ω) = φ (Y i r ω) := (hloc i r ω).self_of_nhds
    unfold Z
    rw [hβ i,hSt,stoppedTimePrimitive_at_zero,hFe t,hFe 0]
    simp only [Y,finiteStoppedReal,zero_min,U,reflectedLampertiResidual,φ]
  refine ⟨fun i => ?_,fun i j => ?_⟩
  · have hh := (H i).Umartingale
    rwa [hHU i,hZU i] at hh
  · let γ (ω : Ω) (r : ℝ) := if i=j then qι i r.toNNReal ω else 0
    let clock (t : ℝ≥0) (ω : Ω) := if i=j then ((min t (τ ω) : ℝ≥0):ℝ) else 0
    have hmγ : ∀ ω, Measurable (γ ω) := fun ω => by
      by_cases he : i=j
      · simp only [γ,ite_eq_left he]
        exact (hqm i).comp (measurable_real_toNNReal.prodMk (measurable_const (a := ω)))
      · simp only [γ,he,ite_false]
        exact measurable_const
    have hbγ : ∀ ω r, ‖γ ω r‖ ≤ (C:ℝ) := fun ω r => by
      by_cases he : i=j
      · simpa only [γ,ite_eq_left he,Real.norm_of_nonneg (hqB i r.toNNReal ω).1] using
          (hqB i r.toNNReal ω).2
      · simp only [γ,he,ite_false,norm_zero,C.coe_nonneg]
    have hiγ : ∀ᵐ ω ∂μ, ∀ r s, IntervalIntegrable (γ ω) volume r s := ae_of_all _ fun ω r s => by
      apply (intervalIntegrable_const (c := (C:ℝ))).mono_fun (hmγ ω).aestronglyMeasurable
      exact ae_of_all _ fun r => by simpa only [Real.norm_of_nonneg C.coe_nonneg] using hbγ ω r
    have hAe : ∀ᵐ ω ∂μ, ∀ t, As i j t ω = timeIntegralPrimitive (γ ω) t := ae_of_all _ fun ω t => by
      by_cases he : i=j
      · simpa only [As,γ,he,ite_true] using timePrimitive_eq_Ioc (qι i) t ω
      · simp [As,γ,he,timeIntegralPrimitive]
    have hcS : StronglyAdapted F clock := by
      by_cases he : i=j
      · simp only [clock,he,ite_true]
        intro t
        have ht : Measurable[F t] (fun ω => min t (τ ω)) := by
          have hm := (hτ.min_const t).measurable_of_le (fun ω => min_le_right _ _) |>.untopD 0
          simpa only [← WithTop.coe_min,WithTop.untopD_coe,min_comm] using hm
        exact (NNReal.continuous_coe.measurable.comp ht).stronglyMeasurable
      · simp only [clock,he,ite_false]
        exact fun _ => stronglyMeasurable_const
    have hcI (t : ℝ≥0) : Integrable (clock t) μ := by
      apply Integrable.of_bound ((hcS t).mono (F.le t)).aestronglyMeasurable (t:ℝ)
      apply ae_of_all
      intro ω
      by_cases he : i=j
      · simp only [clock,he,ite_true,Real.norm_of_nonneg (min t (τ ω)).coe_nonneg]
        exact NNReal.coe_le_coe.mpr (min_le_left _ _)
      · simp only [clock,he,ite_false,norm_zero,t.coe_nonneg]
    let weight (ω : Ω) (r : ℝ) := (H i).dPath r.toNNReal ω*(H j).dPath r.toNNReal ω*γ ω r
    have hw (ω : Ω) : Continuous (fun r : ℝ => (H i).dPath r.toNNReal ω * (H j).dPath r.toNNReal ω) := by
      have hd : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
      unfold BoundedIntrinsicTransform.dPath
      rw [hHf i,hHf j,hHX i,hHX j]
      exact (hd.comp ((hYc i ω).comp continuous_real_toNNReal)).mul
        (hd.comp ((hYc j ω).comp continuous_real_toNNReal))
    have hwI : ∀ᵐ ω ∂μ, ∀ r s, IntervalIntegrable (weight ω) volume r s := by
      filter_upwards [hiγ] with ω hi r s
      exact (hi r s).continuousOn_mul (hw ω).continuousOn
    have hwE : ∀ᵐ ω ∂μ, ∀ t, clock t ω = timeIntegralPrimitive (weight ω) t := by
      apply ae_of_all
      intro ω t
      by_cases he : i=j
      · subst j
        simp only [clock,ite_true]
        have hRate (r : ℝ) : weight ω r = vandermondeStoppedRate (X i) (fun _ => 1) 0 τ r.toNNReal ω := by
          unfold weight BoundedIntrinsicTransform.dPath
          rw [hHX i,hHf i]
          by_cases h : 0 < r.toNNReal ∧ r.toNNReal ≤ τ ω
          · have hfd : deriv f (X i r.toNNReal ω) = deriv φ (X i r.toNNReal ω) := by
              simpa only [Y,finiteStoppedReal,min_eq_left h.2] using (hloc i r.toNNReal ω).deriv_eq
            simp only [γ,ite_true,qι,vandermondeStoppedRate,zero_add,tsub_zero,
              h.1,h.2,and_self,Y,finiteStoppedReal,min_eq_left h.2,q,← pow_two]
            rw [hfd]
            exact lamperti_deriv_sq_mul_two_a (R i) hc (hseg (hRange i ω _ h.2))
          · simp only [γ,ite_true,qι,vandermondeStoppedRate,zero_add,tsub_zero,h,ite_false,mul_zero]
        have hEq := (timePrimitive_eq_Ioc
          (vandermondeStoppedRate (X i) (fun _ => 1) 0 τ) t ω).symm
        rw [funext hRate,hEq,stoppedTimePrimitive_at_zero]
        simp [vandermondeTimePrimitive]
      · simp [clock,he,weight,γ,timeIntegralPrimitive]
    have hRaw : Martingale (fun t => (H i).M t*(H j).M t-As i j t) F μ := by
      rw [hHM i,hHM j]
      exact hNC i j
    have ht := (H i).martingale_compensatedProduct (H j) (As i j) clock γ C hRaw hAe hiγ
      (ae_of_all _ hbγ) hcS hcI hwE hwI
    rw [hHU i,hHU j,hZU i,hZU j] at ht
    exact ht

#print axioms intrinsicReflected_lamperti_stopped_martingales

end ExactSolIPS
