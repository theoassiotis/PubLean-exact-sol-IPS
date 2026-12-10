module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallCompactKernelAction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallKernelActionDerivative
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallScalarGraphEstimate

/-! Local speed-L² evaluation bounds on the actual scalar kernel,
including the reflecting boundary chart. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2200000
set_option Elab.async false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

private theorem extend_value_increment_from_dense_set {A J : Set ℝ} {u : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hJ : closure A = J) (hAJ : A ⊆ J) (hU : ContinuousOn u J)
    (hValue : ∀ x ∈ A, ‖u x‖ ≤ M)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, ‖u x-u y‖ ≤ M*‖x-y‖) :
    (∀ x ∈ J, ‖u x‖ ≤ M) ∧
      ∀ x ∈ J, ∀ y ∈ J, ‖u x-u y‖ ≤ M*‖x-y‖ := by
  have hUC : ContinuousOn u (closure A) := by rwa [hJ]
  have hLips : LipschitzOnWith M.toNNReal u A := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    simpa only [Real.coe_toNNReal M hM,dist_eq_norm] using hPair x hx y hy
  have hLC : LipschitzOnWith M.toNNReal u J := by
    have h := hLips.closure hUC
    rwa [hJ] at h
  refine ⟨fun x hx => ?_,fun x hx y hy => ?_⟩
  · have hxC : x ∈ closure A := by rwa [hJ]
    let _ : NeBot (𝓝[A] x) := mem_closure_iff_nhdsWithin_neBot.mp hxC
    have hNX := ((hU x hx).mono hAJ).tendsto.norm
    have hNear : ∀ᶠ y in 𝓝[A] x, y ∈ A := self_mem_nhdsWithin
    exact le_of_tendsto hNX (hNear.mono hValue)
  · simpa only [dist_eq_norm,Real.coe_toNNReal M hM] using
      lipschitzOnWith_iff_dist_le_mul.mp hLC x hx y hy

private theorem closure_interior_oneWallChart {I : Set ℝ} {isLower : Bool} {wall : ℝ}
    (W : ScalarOneWallExhaustion I isLower wall) (n : ℕ) :
    closure (I ∩ Icc (W.lower n) (W.upper n)) = Icc (W.lower n) (W.upper n) := by
  apply Subset.antisymm (closure_minimal inter_subset_right isClosed_Icc)
  have hIn : Ioo (W.lower n) (W.upper n) ⊆ I ∩ Icc (W.lower n) (W.upper n) := by
    intro x hx
    refine ⟨W.chart_subset n ⟨Ioo_subset_Icc_self hx,?_⟩,Ioo_subset_Icc_self hx⟩
    rw [mem_singleton_iff]
    cases isLower
    · exact ne_of_lt hx.2
    · exact ne_of_gt hx.1
  have h := closure_mono hIn
  rw [closure_Ioo (W.lower_lt_upper n).ne] at h
  exact h

private theorem continuousOn_oneWallChart_slice {I : Set ℝ} {isLower : Bool} {wall : ℝ}
    (W : ScalarOneWallExhaustion I isLower wall) (n : ℕ)
    {u : ℝ → ℝ → ℝ} (hu : ContinuousOn (uncurry u) (Ioi 0 ×ˢ insert wall I))
    {t : ℝ} (ht : 0 < t) : ContinuousOn (u t) (Icc (W.lower n) (W.upper n)) := by
  let e (x : ℝ) : ℝ × ℝ := (t,x)
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hMap : MapsTo e (Icc (W.lower n) (W.upper n)) (Ioi 0 ×ˢ insert wall I) :=
    fun x hx => ⟨ht,W.chart_subset_state n hx⟩
  exact hu.comp he.continuousOn hMap

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤))

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise
local notation "ν" => scalarSpeedMeasure a b I c k
local notation "H" => Lp ℂ 2 ν
local notation "S" => F.l2Operator hNull R D L hb hρ hNoise hc hk
set_option quotPrecheck false
local notation "T" => (fun t : ℝ => S t.toNNReal)

include G hc hk q₀ huv hEnd in
/-- Every compact nonnegative Borel test has actual value and spatial
increment bounds on the closed reflecting chart. The bounds depend on its
speed-L² norm, including at the physical wall. -/
theorem exists_realTimeKernel_compactTest_L2_bounds (n : ℕ) :
    ∃ C D₀ : ℝ, 0 ≤ C ∧ 0 ≤ D₀ ∧ ∀ (t : ℝ≥0), 0 < t →
      ∀ (f : H) (K : Set ℝ), IsCompact K → K ⊆ I →
      ∀ (g : ℝ → ℝ), Measurable g → (∀ y, 0 ≤ g y) →
      ∀ M : ℝ, (∀ y, g y ≤ M) → (∀ y ∉ K, g y = 0) →
      ((fun y => f y) =ᵐ[ν] fun y => (g y : ℂ)) →
      let U (x : ℝ) := ∫ y, g y ∂κ t x
      let bound := (C+D₀/(t : ℝ))*‖f‖
      let J := Icc (W.lower n) (W.upper n)
      (∀ x ∈ J, ‖U x‖ ≤ bound) ∧
      ∀ x ∈ J, ∀ y ∈ J, ‖U x-U y‖ ≤ bound*‖x-y‖ := by
  obtain ⟨C,D₀,hC,hD,hGraph⟩ := oneWall_exhaustion_speed_L2_graph_value_increment W R D hc hk n
  refine ⟨C,D₀,hC,hD,fun t ht f K hK hKI g hg hG₀ M hG hSupp hfg => ?_⟩
  let U (r x : ℝ) := ∫ y, g y ∂κ r.toNNReal x
  let J := Icc (W.lower n) (W.upper n)
  let m := (C+D₀/(t : ℝ))*‖f‖
  have hm : 0 ≤ m := mul_nonneg (add_nonneg hC (div_nonneg hD t.coe_nonneg)) (norm_nonneg _)
  obtain ⟨Jets,hCont,hDt⟩ := F.exists_realTimeKernel_compactTest_backward G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd K hK hKI g hg hG₀ M hG hSupp
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hOpen : IsOpen (Ioi (0 : ℝ) ×ˢ I) := isOpen_Ioi.prod R.isOpen
  have hSmooth : ContDiffOn ℝ 2 (U t) I :=
    (Jets.contDiffOn_space hOpen t).mono (fun x hx => ⟨htR,hx⟩)
  have hU : MemLp (U t) 2 ν ∧ (eLpNorm (U t) 2 ν).toReal = ‖S t f‖ := by
    apply real_memLp_and_norm_of_complex_rep (S t f) (U t)
    simpa only [U,Real.toNNReal_coe] using
      F.l2Operator_real_test_ae R D hNull hc hk L hb hρ hNoise f g hg hfg t
  let Lu := scalarDiffusionGenerator a b (U t)
  have hLu : MemLp Lu 2 ν ∧ (eLpNorm Lu 2 ν).toReal = ‖(deriv T t) f‖ :=
    real_memLp_and_norm_of_complex_rep _ Lu
      (F.l2Operator_deriv_real_test_ae R D hNull hc hk L hb hρ hNoise f g hg hfg
        htR Lu (hDt t htR))
  have hNorm : C * (eLpNorm (U t) 2 ν).toReal + D₀ * (eLpNorm Lu 2 ν).toReal ≤ m := by
    have hS : ‖S t f‖ ≤ ‖f‖ := by
      have hs := F.l2Operator_opNorm_le hNull R D L hb hρ hNoise hc hk t
      have hf := mul_le_mul_of_nonneg_right hs (norm_nonneg f)
      rw [one_mul] at hf
      exact ((S t).le_opNorm f).trans hf
    have hDOp : ‖(deriv T t) f‖ ≤ (1/(t : ℝ))*‖f‖ :=
      ((deriv T t).le_opNorm f).trans (mul_le_mul_of_nonneg_right
        (F.l2Operator_deriv_norm_le_one_div hNull R D L hb hρ hNoise hc hk htR) (norm_nonneg f))
    calc
      _ = C*‖S t f‖+D₀*‖(deriv T t) f‖ := by rw [hU.2,hLu.2]
      _ ≤ C*‖f‖+D₀*((1/(t : ℝ))*‖f‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hS hC) (mul_le_mul_of_nonneg_left hDOp hD)
      _ = m := by dsimp [m]; ring
  obtain ⟨hValue,hPair⟩ := hGraph (U t) hSmooth hU.1 hLu.1
  change ContinuousOn (uncurry U) (Ioi 0 ×ˢ insert wall I) at hCont
  have hJoin : ContinuousOn (U t) J := continuousOn_oneWallChart_slice W n hCont htR
  have hJ : closure (I ∩ J) = J := closure_interior_oneWallChart W n
  have hB : (∀ x ∈ J, ‖U t x‖ ≤ m) ∧
      ∀ x ∈ J, ∀ y ∈ J, ‖U t x-U t y‖ ≤ m*‖x-y‖ := by
    apply extend_value_increment_from_dense_set hm hJ inter_subset_right hJoin
    · intro x hx
      exact ((le_add_of_nonneg_right (norm_nonneg (deriv (U t) x))).trans
        (hValue x hx)).trans hNorm
    · intro x hx y hy
      exact (hPair x hx y hy).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
  have hUEq : U t = fun x => ∫ y, g y ∂κ t x := by
    funext x
    simp only [U,Real.toNNReal_coe]
  change (∀ x ∈ J, ‖(∫ y, g y ∂κ t x)‖ ≤ m) ∧
    ∀ x ∈ J, ∀ y ∈ J, ‖(∫ z, g z ∂κ t x)-(∫ z, g z ∂κ t y)‖ ≤ m*‖x-y‖
  rw [hUEq] at hB
  exact hB

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
