import RepulsiveWeakLampertiStoppedConsumer
import RepulsiveWeakLampertiClocksConsumer
import IntrinsicLevyVectorConsumer

/-! Weak Brownian coordinates for (25) by the actual Lamperti residual.
Localization controls physical endpoints and accumulated absolute drift. -/

open Set Filter Function MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ}

private theorem stoppedTimePrimitive_vector {E : Type*}
    (X : ℝ≥0 → Ω → E) (g : E → ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    vandermondeTimePrimitive (vandermondeStoppedRate X g 0 τ) t ω =
      vandermondeTimePrimitive (fun r ξ => g (X r ξ)) (min t (τ ω)) ω := by
  have h := vandermondeTimePrimitive_stoppedRate_eq X g 0 t τ ω
  rw [zero_add,NNReal.coe_zero] at h
  exact h.trans (intervalIntegral.integral_of_le (min t (τ ω)).coe_nonneg).symm

private theorem intervalIntegrable_stoppedRate_vector {E : Type*}
    (X : ℝ≥0 → Ω → E) (g : E → ℝ) (τ : Ω → ℝ≥0) (ω : Ω)
    (hi : ∀ v w, IntervalIntegrable (fun r => g (X r.toNNReal ω)) volume v w)
    (v w : ℝ) :
    IntervalIntegrable (fun r => vandermondeStoppedRate X g 0 τ r.toNNReal ω) volume v w := by
  have he : (fun r : ℝ => vandermondeStoppedRate X g 0 τ r.toNNReal ω) =
      (Ioc (0 : ℝ) (τ ω : ℝ)).indicator (fun r => g (X r.toNNReal ω)) := by
    funext r
    by_cases hr : 0 < r
    · have hpos := Real.toNNReal_pos.mpr hr
      have hle : r.toNNReal ≤ τ ω ↔ r ≤ (τ ω : ℝ) := Real.toNNReal_le_iff_le_coe
      simp only [vandermondeStoppedRate,zero_add,tsub_zero,hpos,true_and,hle,indicator,mem_Ioc,hr,true_and]
    · have hz : r.toNNReal = 0 := Real.toNNReal_eq_zero.mpr (not_lt.mp hr)
      simp only [vandermondeStoppedRate,zero_add,tsub_zero,hz,lt_self_iff_false,false_and,ite_false,
        indicator,mem_Ioc,hr,false_and]
  rw [he]
  exact intervalIntegrable_iff.mpr ((hi v w).def'.indicator measurableSet_Ioc)

private theorem stronglyProgressive_stoppedRate_vector {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]
    (X : ℝ≥0 → Ω → E) (hXa : StronglyAdapted F X) (hXc : ∀ ω, Continuous (X · ω))
    (g : E → ℝ) (hg : Measurable g) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    IsStronglyProgressive F (vandermondeStoppedRate X g 0 τ) := by
  have he : MatrixBougerol.CanonicalItoTimeShift.shiftedFiltration F 0 = F := by
    apply Filtration.ext
    funext t
    change F (0+t) = F t
    rw [zero_add]
  simpa only [he] using vandermondeStoppedRate_isStronglyProgressive hXa hXc hg 0 hτ

/-- The original weak-start Lamperti residual, with its literal two
Lebesgue primitives. -/
def weakLampertiResidual {ι : Type*} (a : ℝ → ℝ) (c : ℝ)
    (X : ℝ≥0 → Ω → ι → ℝ) (g : ι → (ι → ℝ) → ℝ)
    (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let φ := scalarLampertiPrimitive a c
  φ (X t ω i)-φ (X 0 ω i)-
    vandermondeTimePrimitive (fun r ξ => deriv φ (X r ξ i)*g i (X r ξ)) t ω-
    (1/2 : ℝ)*vandermondeTimePrimitive (fun r ξ => deriv (deriv φ) (X r ξ i)*(2*a (X r ξ i))) t ω

/-- Continuity and adaptation of the residual require only local
integrability of the original drift on each path. -/
theorem weakLampertiResidual_stronglyAdapted_continuous
    {ι : Type*} [Fintype ι] {a d : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a d I) {c : ℝ} (hc : c ∈ I)
    (X : ℝ≥0 → Ω → ι → ℝ) (g : ι → (ι → ℝ) → ℝ)
    (hXa : StronglyAdapted F X) (hXc : ∀ ω, Continuous (X · ω))
    (hXI : ∀ ω t i, X t ω i ∈ I) (hg : ∀ i, Measurable (g i))
    (hgi : ∀ i ω v w, IntervalIntegrable (fun r => g i (X r.toNNReal ω)) volume v w) (i : ι) :
    StronglyAdapted F (weakLampertiResidual a c X g i) ∧
      ∀ ω, Continuous (weakLampertiResidual a c X g i · ω) := by
  classical
  let φ := scalarLampertiPrimitive a c
  let β (z : ℝ) := deriv (deriv φ) z*(2*a z)
  have hφ : ContDiffOn ℝ 2 φ I := R.lampertiPrimitive_contDiffOn hc
  have hφ' : ContDiffOn ℝ 1 (deriv φ) I := hφ.deriv_of_isOpen R.isOpen (by norm_num)
  have hβ : ContinuousOn β I := (hφ'.continuousOn_deriv_of_isOpen R.isOpen le_rfl).mul
    (continuousOn_const.mul R.diffusion.continuousOn)
  have hProgressive (f : ℝ → ℝ) (hf : ContinuousOn f I) :
      IsStronglyProgressive F (fun t ω => f (X t ω i)) := by
    have hm : Measurable (I.indicator f) :=
      hf.measurable_piecewise continuous_const.continuousOn R.isOpen.measurableSet
    have he : (fun t ω => f (X t ω i)) = fun t ω => I.indicator f (X t ω i) := by
      funext t ω
      exact (indicator_of_mem (hXI ω t i) f).symm
    rw [he]
    exact vandermondeState_isStronglyProgressive (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
      (fun ω => (continuous_apply i).comp (hXc ω)) hm
  have hGa := vandermondeState_isStronglyProgressive hXa hXc (hg i)
  have hDa := vandermondeTimePrimitive_adapted ((hProgressive _ hφ'.continuousOn).mul hGa)
  have hBa := vandermondeTimePrimitive_adapted (hProgressive _ hβ)
  have hFa := (hProgressive _ hφ.continuousOn).stronglyAdapted
  refine ⟨fun t => (((hFa t).sub ((hFa 0).mono (F.mono bot_le))).sub (hDa t)).sub ((hBa t).const_mul _),?_⟩
  intro ω
  have hDcont : Continuous (fun t => deriv φ (X t ω i)) :=
    hφ'.continuousOn.comp_continuous ((continuous_apply i).comp (hXc ω)) (fun t => hXI ω t i)
  have hBcont : Continuous (fun t => β (X t ω i)) :=
    hβ.comp_continuous ((continuous_apply i).comp (hXc ω)) (fun t => hXI ω t i)
  have hFcont := hφ.continuousOn.comp_continuous ((continuous_apply i).comp (hXc ω)) (fun t => hXI ω t i)
  exact ((hFcont.sub continuous_const).sub (vandermondeTimePrimitive_continuous
    (fun t => (hgi i ω 0 t).continuousOn_mul (hDcont.comp continuous_real_toNNReal).continuousOn))).sub
      ((vandermondeTimePrimitive_continuous
        (fun t => (hBcont.comp continuous_real_toNNReal).intervalIntegrable 0 t)).const_mul _)

/-- Intrinsic vector dynamics with the exact variance `2a` produce the
Gaussian unit-noise law of the Lamperti residual on the same filtration. -/
theorem weakLampertiResidual_gaussianIncrementCharacteristic
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {a d : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a d I)
    (ha : Continuous a) {c : ℝ} (hc : c ∈ I)
    (X : ℝ≥0 → Ω → ι → ℝ) (g : ι → (ι → ℝ) → ℝ) (x : ι → ℝ)
    (hXa : StronglyAdapted F X) (hXc : ∀ ω, Continuous (X · ω))
    (hX0 : ∀ ω, X 0 ω = x) (hXI : ∀ ω t i, X t ω i ∈ I)
    (hg : ∀ i, Measurable (g i))
    (hgi : ∀ i ω v w, IntervalIntegrable (fun r => g i (X r.toNNReal ω)) volume v w)
    (M : ι → ℝ≥0 → Ω → ℝ)
    (hMa : ∀ i, StronglyAdapted F (M i))
    (hMc : ∀ i, ∀ᵐ ω ∂μ, Continuous (M i · ω))
    (hM : ∀ i, IsLocalMartingale μ F (M i))
    (hEq : ∀ i, ∀ᵐ ω ∂μ, ∀ t, X t ω i = X 0 ω i+
      (vandermondeTimePrimitive (fun r ξ => g i (X r ξ)) t ω+M i t ω))
    (hComp : ∀ i j, IsLocalMartingale μ F (fun t ω => M i t ω*M j t ω-
      if i=j then vandermondeTimePrimitive (fun r ξ => 2*a (X r ξ i)) t ω else 0))
    (hNull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[F 0] S) :
    let V (t : ℝ≥0) (ω : Ω) (i : ι) := weakLampertiResidual a c X g i t ω
    StronglyAdapted F V ∧ (V 0 =ᵐ[μ] 0) ∧ (∀ᵐ ω ∂μ, Continuous (V · ω)) ∧
      HasGaussianIncrementCharacteristic V F μ := by
  classical
  let : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  intro V
  let Xi (i : ι) (t : ℝ≥0) (ω : Ω) := X t ω i
  have hXia (i : ι) : StronglyAdapted F (Xi i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hXic (i : ι) (ω : Ω) : Continuous (Xi i · ω) := (continuous_apply i).comp (hXc ω)
  have hbp (i : ι) := vandermondeState_isStronglyProgressive hXa hXc (hg i)
  obtain ⟨l,u,τ,hChart,hτ,hMono,hCof,hCap,hRange,hAbs⟩ :=
    exists_intrinsicAbsoluteDrift_commonClocks R.isOpen R.ordConnected hc Xi
      (fun i t ω => g i (X t ω)) x hXia hXic (fun i ω => congrFun (hX0 ω) i)
      (fun i ω t => hXI ω t i) (fun i => hX0 (Classical.arbitrary Ω) ▸ hXI (Classical.arbitrary Ω) 0 i)
      hbp hgi
  have hStopped (n : ℕ) :
      (∀ i, Martingale (finiteStoppedReal (weakLampertiResidual a c X g i) (τ n)) F μ) ∧
      ∀ i j, Martingale (fun t ω => finiteStoppedReal (weakLampertiResidual a c X g i) (τ n) t ω*
        finiteStoppedReal (weakLampertiResidual a c X g j) (τ n) t ω-
        if i=j then ((min t (τ n ω) : ℝ≥0) : ℝ) else 0) F μ := by
    let T := scalarInteriorHorizon n
    let Y (i : ι) := finiteStoppedReal (Xi i) (τ n)
    let N (i : ι) := finiteStoppedReal (M i) (τ n)
    let b (i : ι) := vandermondeStoppedRate X (g i) 0 (τ n)
    let q (i : ι) := vandermondeStoppedRate (Xi i) (fun z => 2*a z) 0 (τ n)
    let qY (i : ι) := vandermondeStoppedRate (Y i) (fun z => 2*a z) 0 (τ n)
    have hYrange (i : ι) (ω : Ω) (t : ℝ≥0) : Y i t ω ∈ Icc (l n) (u n) :=
      hRange n i ω _ (min_le_right _ _)
    have hqEq (i : ι) : q i = qY i := by
      funext t ω
      by_cases h : 0 < t ∧ t ≤ τ n ω
      · simp only [q,qY,Y,vandermondeStoppedRate,zero_add,tsub_zero,h,and_self,ite_true,finiteStoppedReal,min_eq_left h.2]
      · simp only [q,qY,vandermondeStoppedRate,zero_add,tsub_zero,h,ite_false]
    obtain ⟨B₀,hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_id.continuousOn : ContinuousOn (fun z : ℝ => z) (Icc (l n) (u n)))
    let Bx : ℝ≥0 := ⟨max B₀ 0,le_max_right _ _⟩
    have hYb (i : ι) (ω : Ω) (t : ℝ≥0) : ‖Y i t ω‖ ≤ (Bx : ℝ) :=
      (hB₀ _ (hYrange i ω t)).trans (le_max_left _ _)
    have hX0b (i : ι) (ω : Ω) : ‖X 0 ω i‖ ≤ (Bx : ℝ) := by
      simpa only [Y,finiteStoppedReal,Xi,zero_min] using hYb i ω 0
    have hbi (i : ι) (ω : Ω) (v w : ℝ) : IntervalIntegrable (fun r => b i r.toNNReal ω) volume v w :=
      intervalIntegrable_stoppedRate_vector X (g i) (τ n) ω (hgi i ω) v w
    have hbCap (i : ι) (ω : Ω) (t : ℝ≥0) :
        (∫ r in Ioc (0 : ℝ) (t : ℝ), |b i r.toNNReal ω|) ≤ (T : ℝ) := by
      have he : (fun r ξ => |b i r ξ|) = vandermondeStoppedRate X (fun z => |g i z|) 0 (τ n) := by
        funext r ξ
        by_cases h : 0 < r ∧ r ≤ τ n ξ
        · simp only [b,vandermondeStoppedRate,zero_add,tsub_zero,h,and_self,ite_true]
        · simp only [b,vandermondeStoppedRate,zero_add,tsub_zero,h,ite_false,abs_zero]
      rw [← intervalIntegral.integral_of_le t.coe_nonneg]
      change vandermondeTimePrimitive (fun r ξ => |b i r ξ|) t ω ≤ _
      rw [he,stoppedTimePrimitive_vector,vandermondeTimePrimitive,
        intervalIntegral.integral_of_le (min t (τ n ω)).coe_nonneg]
      exact hAbs n i ω _ (min_le_right _ _)
    have hbN (i : ι) : ∀ᵐ ω ∂μ, ∀ t, ‖N i t ω‖ ≤ ((2*Bx+T : ℝ≥0) : ℝ) := by
      filter_upwards [hEq i] with ω he t
      have he' := he (min t (τ n ω))
      have hJnorm : ‖vandermondeTimePrimitive (fun r ξ => g i (X r ξ)) (min t (τ n ω)) ω‖ ≤ (T : ℝ) := by
        rw [← stoppedTimePrimitive_vector X (g i) (τ n) t ω,vandermondeTimePrimitive,intervalIntegral.integral_of_le t.coe_nonneg]
        exact (norm_integral_le_integral_norm _).trans (by simpa only [Real.norm_eq_abs] using hbCap i ω t)
      have hId : N i t ω = Y i t ω-X 0 ω i-
          vandermondeTimePrimitive (fun r ξ => g i (X r ξ)) (min t (τ n ω)) ω := by
        dsimp only [N,Y,finiteStoppedReal,Xi]
        linarith only [he']
      rw [hId]
      have h := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (hYb i ω t) (hX0b i ω))) hJnorm)
      simpa only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,two_mul] using h
    have hNM (i : ι) : Martingale (N i) F μ := boundedStopped_intrinsic_martingale hNull (hM i)
      (hMa i) (hMc i) (hτ n) (2*Bx+T) (hbN i)
    have hYa (i : ι) : StronglyAdapted F (Y i) := by
      rw [show Y i = finiteStoppedReal (Xi i) (τ n) from rfl,finiteStoppedReal_eq]
      exact (hXia i).stoppedProcess (hXic i) (hτ n)
    have hYc (i : ι) (ω : Ω) : Continuous (Y i · ω) :=
      (hXic i ω).comp (continuous_id.min continuous_const)
    have hbP (i : ι) : IsStronglyProgressive F (b i) :=
      stronglyProgressive_stoppedRate_vector X hXa hXc (g i) (hg i) (τ n) (hτ n)
    have hYE (i : ι) : ∀ᵐ ω ∂μ, ∀ t, Y i t ω = Y i 0 ω+
        (vandermondeTimePrimitive (b i) t ω+N i t ω) := by
      filter_upwards [hEq i] with ω he t
      simp only [Y,N,finiteStoppedReal,zero_min,Xi,b,stoppedTimePrimitive_vector]
      exact he _
    obtain ⟨C₀,hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_const.mul ha).continuousOn
    let C : ℝ≥0 := ⟨max C₀ 0,le_max_right _ _⟩
    have hC (i : ι) (ω : Ω) (t : ℝ≥0) (ht : t ≤ τ n ω) : ‖2*a (Xi i t ω)‖ ≤ (C : ℝ) :=
      (hC₀ _ (hRange n i ω t ht)).trans (le_max_left _ _)
    let A (i j : ι) (t : ℝ≥0) (ω : Ω) := if i=j then
      vandermondeTimePrimitive (fun r ξ => 2*a (X r ξ i)) t ω else 0
    have hNC (i j : ι) : Martingale (fun t ω => N i t ω*N j t ω-
        if i=j then vandermondeTimePrimitive (qY i) t ω else 0) F μ := by
      have hAa : StronglyAdapted F (A i j) := by
        by_cases he : i=j
        · subst j
          simp only [A,ite_true]
          exact vandermondeTimePrimitive_adapted (vandermondeState_isStronglyProgressive (hXia i) (hXic i)
            (continuous_const.mul ha).measurable)
        · simp only [A,he,ite_false]; exact fun _ => stronglyMeasurable_const
      have hAc : ∀ᵐ ω ∂μ, Continuous (A i j · ω) := ae_of_all _ fun ω => by
        by_cases he : i=j
        · subst j
          simp only [A,ite_true]
          exact vandermondeTimePrimitive_continuous (fun t =>
            ((continuous_const.mul ha).comp ((hXic i ω).comp continuous_real_toNNReal)).intervalIntegrable 0 t)
        · simp only [A,he,ite_false]; exact continuous_const
      have hAb : ∀ᵐ ω ∂μ, ∀ t, ‖finiteStoppedReal (A i j) (τ n) t ω‖ ≤ ((C*T : ℝ≥0) : ℝ) := ae_of_all _ fun ω t => by
        by_cases he : i=j
        · subst j
          simp only [A,ite_true,finiteStoppedReal]
          apply le_trans (norm_stoppedTimePrimitive_le (Xi i) (fun z => 2*a z) (τ n) C (hC i) t ω)
          exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ((min_le_right _ _).trans (hCap n ω))) C.coe_nonneg
        · simp only [A,he,ite_false,finiteStoppedReal,norm_zero,NNReal.coe_nonneg]
      have h := boundedStopped_intrinsic_compensatedProduct hNull (hComp i j) (hMa i) (hMa j) hAa
        (hMc i) (hMc j) hAc (hτ n) (2*Bx+T) (2*Bx+T) (C*T) (hbN i) (hbN j) hAb
      have he : finiteStoppedReal (A i j) (τ n) = fun t ω =>
          if i=j then vandermondeTimePrimitive (qY i) t ω else 0 := by
        funext t ω
        by_cases he : i=j
        · subst j
          simp only [finiteStoppedReal,A,ite_true]
          rw [← hqEq i]
          exact (stoppedTimePrimitive_at_zero (Xi i) (fun z => 2*a z) (τ n) t ω).symm
        · simp only [finiteStoppedReal,A,he,ite_false]
      rw [he] at h
      exact h
    have hLocal := intrinsicAbsoluteDriftCap_lamperti_stopped_martingales Y N b R ha hc
      (hChart n).1 (hChart n).2 hYa hYc hbP (fun i => ae_of_all _ (hbi i)) (τ n) (hτ n)
      T T (2*Bx+T) Bx (hCap n) hYrange (fun i => ae_of_all _ (hbCap i)) hNM (hbN)
      (fun i => ae_of_all _ (hYb i)) hYE hNC
    let U (i : ι) (t : ℝ≥0) (ω : Ω) := scalarLampertiPrimitive a c (Y i t ω)-scalarLampertiPrimitive a c (Y i 0 ω)-
      vandermondeTimePrimitive (fun r ξ => deriv (scalarLampertiPrimitive a c) (Y i r ξ)*b i r ξ) t ω-
      (1/2 : ℝ)*vandermondeTimePrimitive (fun r ξ => deriv (deriv (scalarLampertiPrimitive a c)) (Y i r ξ)*qY i r ξ) t ω
    have hU (i : ι) : U i = finiteStoppedReal (weakLampertiResidual a c X g i) (τ n) := by
      funext t ω
      let φ := scalarLampertiPrimitive a c
      have hD : (fun r ξ => deriv φ (Y i r ξ)*b i r ξ) =
          vandermondeStoppedRate X (fun z => deriv φ (z i)*g i z) 0 (τ n) := by
        funext r ξ
        by_cases h : 0 < r ∧ r ≤ τ n ξ
        · simp only [b,vandermondeStoppedRate,zero_add,tsub_zero,h,and_self,ite_true,Y,finiteStoppedReal,min_eq_left h.2,Xi]
        · simp only [b,vandermondeStoppedRate,zero_add,tsub_zero,h,ite_false,mul_zero]
      have hQ : (fun r ξ => deriv (deriv φ) (Y i r ξ)*qY i r ξ) =
          vandermondeStoppedRate X (fun z => deriv (deriv φ) (z i)*(2*a (z i))) 0 (τ n) := by
        funext r ξ
        by_cases h : 0 < r ∧ r ≤ τ n ξ
        · simp only [qY,vandermondeStoppedRate,zero_add,tsub_zero,h,and_self,ite_true,Y,finiteStoppedReal,min_eq_left h.2,Xi]
        · simp only [qY,vandermondeStoppedRate,zero_add,tsub_zero,h,ite_false,mul_zero]
      change φ (Y i t ω)-φ (Y i 0 ω)-vandermondeTimePrimitive _ t ω-(1/2 : ℝ)*vandermondeTimePrimitive _ t ω = _
      rw [hD,hQ,stoppedTimePrimitive_vector,stoppedTimePrimitive_vector]
      simp only [Y,finiteStoppedReal,Xi,weakLampertiResidual,zero_min,φ]
    change (∀ i, Martingale (U i) F μ) ∧ ∀ i j, Martingale (fun t ω => U i t ω*U j t ω-
      if i=j then ((min t (τ n ω) : ℝ≥0) : ℝ) else 0) F μ at hLocal
    simpa only [hU] using hLocal
  have hReg (i : ι) := weakLampertiResidual_stronglyAdapted_continuous R hc X g hXa hXc hXI hg hgi i
  have hVa : StronglyAdapted F V := by
    intro t
    let : MeasurableSpace Ω := F t
    exact (Measurable.of_eval (fun i => ((hReg i).1 t).measurable) : Measurable (V t)).stronglyMeasurable
  have hVc : ∀ᵐ ω ∂μ, Continuous (V · ω) := ae_of_all _ fun ω => continuous_pi fun i => (hReg i).2 ω
  have hV0 : V 0 =ᵐ[μ] 0 := ae_of_all _ fun ω => by
    funext i
    simp [V,weakLampertiResidual,vandermondeTimePrimitive]
  have hτCof : ∀ᵐ ω ∂μ, Monotone (fun n => (τ n ω : WithTop ℝ≥0)) ∧
      ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) < (τ n ω : WithTop ℝ≥0) :=
    ae_of_all _ fun ω => ⟨fun _ _ hn => WithTop.coe_le_coe.mpr (hMono ω hn),
      fun t => let ⟨n,hn⟩ := hCof ω t; ⟨n,WithTop.coe_lt_coe.mpr hn⟩⟩
  have hVL (i : ι) : IsLocalMartingale μ F (fun t ω => V t ω i) := by
    refine ⟨fun n ω => (τ n ω : WithTop ℝ≥0),hτ,hτCof,fun n => ?_⟩
    exact finiteStoppedReal_eq _ _ ▸ (hStopped n).1 i
  have hVC (i j : ι) : IsLocalMartingale μ F (fun t ω => V t ω i*V t ω j-if i=j then (t : ℝ) else 0) := by
    refine ⟨fun n ω => (τ n ω : WithTop ℝ≥0),hτ,hτCof,fun n => ?_⟩
    rw [← finiteStoppedReal_eq]
    exact (hStopped n).2 i j
  exact ⟨hVa,hV0,hVc,intrinsicVector_gaussianIncrementCharacteristic_of_constantBracket V hVL hVa hVc hV0 hVC hNull⟩

#print axioms weakLampertiResidual_gaussianIncrementCharacteristic
end ExactSolIPS
