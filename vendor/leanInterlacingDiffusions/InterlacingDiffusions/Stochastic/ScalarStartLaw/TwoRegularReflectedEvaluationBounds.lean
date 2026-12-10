module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedGraph
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RealKernelGraphBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelDerivativeBounds

@[expose] public section
noncomputable section
set_option maxHeartbeats 450000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))

local notation "I" => Ioo l u
local notation "speed" => scalarSpeedMeasure a b I ((l+u)/2) 1
local notation "H" => Lp ℂ 2 speed
local notation "S" => F.reflectedL2Operator hlu hNull Lb hb
local notation "K" => F.ambientReflectedTimeKernel hlu hNull Lb hb

/-- The positive-time speed operator derivative is bounded by the
reciprocal elapsed time. -/
theorem reflectedL2Operator_deriv_norm_le_one_div
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) {t : ℝ} (ht : 0 < t) :
    ‖deriv (fun s : ℝ => S s.toNNReal) t‖ ≤ 1/t :=
  positiveSemigroup_deriv_norm_le_one_div S
    (F.reflectedL2Operator_zero hlu hNull Lb hb R)
    (F.reflectedL2Operator_add hlu hNull Lb hb)
    (Analysis.positiveSemigroup_of_selfAdjoint S (F.reflectedL2Operator_add hlu hNull Lb hb)
      (F.reflectedL2Operator_selfAdjoint hlu hNull Lb hb))
    (F.reflectedL2Operator_stronglyContinuous hlu hNull Lb hb R)
    (kernelL2Operator_opNorm_le speed (K 1)
      (F.ambientReflectedTimeKernel_mass_le_one hlu hNull Lb hb 1)
      (F.ambientReflectedTimeKernel_speed_swap hlu hNull Lb hb 1)) ht

/-- The actual positive-time scalar action satisfies a point-evaluation
bound and a Lipschitz increment bound in the original speed-L² norm
through both regular physical endpoints. -/
theorem reflectedAction_speed_L2_value_increment
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) :
    let S₀ := fun q : ℝ => S q.toNNReal
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ (t : ℝ≥0), 0 < t → ∀ (g : ℝ →ᵇ ℝ) (f : H),
      ((fun x => f x) =ᵐ[speed] fun x => (g x : ℂ)) →
      let M := C + D * ‖deriv S₀ t‖
      let p (x : ℝ) := F.reflectedAction hlu g t x
      (∀ x ∈ Icc l u, ‖p x‖ ≤ M * ‖f‖) ∧
      ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, ‖p x - p y‖ ≤ M * ‖f‖ * ‖x - y‖ := by
  dsimp only
  obtain ⟨C, D, hC, hD, hGraph⟩ := twoRegular_speed_L2_graph_estimate hlu E R
  let S₀ := fun q : ℝ => S q.toNNReal
  refine ⟨C, D, hC, hD, ?_⟩
  intro t ht g f hf
  let L := deriv S₀ t
  let A (q x : ℝ) := F.reflectedAction hlu g q x
  let U (ε : ℝ) : H := ε⁻¹ • ∫ r in Ioi (0 : ℝ), Real.exp (-ε⁻¹*r) • (S (r.toNNReal+t) f)
  let V (ε x : ℝ) : ℝ := ε⁻¹ * ∫ r in Ioi (0 : ℝ), Real.exp (-(ε⁻¹*r)) * A (t+r) x
  have hV (x : ℝ) : Tendsto (fun ε => V ε x) (𝓝[>] 0) (𝓝 (A t x)) := by
    simpa only [V, smul_eq_mul] using Analysis.tendsto_normalizedDiscountedAverage
      (F.reflectedAction_continuous_time hlu g x) (t : ℝ)
      (fun q => F.reflectedAction_norm_le hlu g q x)
  have hT : Tendsto (fun ε : ℝ => (U ε, ε⁻¹ • (U ε - S t f))) (𝓝[>] 0) (𝓝 (S t f, L f)) := by
    simpa only [U, neg_mul] using F.reflectedL2Operator_tendsto_graph hlu hNull Lb hb R f t ht
  let Bnd (ε : ℝ) := C * ‖U ε‖ + D * ‖(ε⁻¹ • (U ε - S t f) : H)‖
  let bnd := C * ‖S t f‖ + D * ‖L f‖
  have hRight : Tendsto Bnd (𝓝[>] 0) (𝓝 bnd) :=
    (hT.fst_nhds.norm.const_mul C).add (hT.snd_nhds.norm.const_mul D)
  have hP : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∀ x ∈ Icc l u, ‖V ε x‖ ≤ Bnd ε) ∧
      (∀ x ∈ Icc l u, ∀ y ∈ Icc l u, ‖V ε x - V ε y‖ ≤ Bnd ε * ‖x - y‖) := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    have hε₀ : 0 < ε := hε
    have hRate : 0 < ε⁻¹ := inv_pos.mpr hε₀
    obtain ⟨v, hv, _, _, hp, hvu, hvL⟩ := F.reflectedL2Operator_graph_pair_ae hlu hNull Lb hb R
      g f hf t hRate
    obtain ⟨hvM, hvN⟩ := real_memLp_and_norm_of_complex_rep (U ε) v hvu
    obtain ⟨hLM, hLN⟩ :=
      real_memLp_and_norm_of_complex_rep (ε⁻¹ • (U ε - S t f)) (scalarDiffusionGenerator a b v) hvL
    have hBounds (x : ℝ) (hx : x ∈ Icc l u) : ‖v x‖ + ‖deriv v x‖ ≤ Bnd ε := by
      have h := hGraph v hv hvM hLM x hx
      rw [hvN, hLN] at h
      exact h
    have hVx (x : ℝ) (hx : x ∈ Icc l u) : V ε x = v x := by
      unfold V
      rw [(hp x hx).1, integral_scalarResolventTimeMeasure]
      apply congrArg (fun y : ℝ => ε⁻¹ * y)
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change Real.exp (-(ε⁻¹*r)) * F.reflectedAction hlu g (t+r) x =
        Real.exp (-ε⁻¹*r) * F.reflectedAction hlu g ((r.toNNReal+t : ℝ≥0) : ℝ) x
      rw [NNReal.coe_add, Real.coe_toNNReal _ (le_of_lt hr), add_comm r (t : ℝ), neg_mul]
    refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
    · rw [hVx x hx]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hBounds x hx)
    · rw [hVx x hx, hVx y hy]
      apply Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Icc l u) _ _ (convex_Icc l u) hy hx
      · intro z hz
        have hIn : z ∈ Ioo (l-1) (u+1) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
        exact (hv.contDiffAt (isOpen_Ioo.mem_nhds hIn)).differentiableAt (by norm_num)
      · exact fun z hz => (le_add_of_nonneg_left (norm_nonneg _)).trans (hBounds z hz)
  have hNorm : ‖S t‖ ≤ 1 := kernelL2Operator_opNorm_le speed (K t)
    (F.ambientReflectedTimeKernel_mass_le_one hlu hNull Lb hb t)
    (F.ambientReflectedTimeKernel_speed_swap hlu hNull Lb hb t)
  have hCon : ‖S t f‖ ≤ ‖f‖ := ((S t).le_opNorm f).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hNorm (norm_nonneg f)
  have hBnd : bnd ≤ (C + D*‖L‖) * ‖f‖ := by
    calc
      bnd ≤ C*‖f‖ + D*(‖L‖*‖f‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hCon hC) (mul_le_mul_of_nonneg_left (L.le_opNorm f) hD)
      _ = _ := by ring
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · exact (le_of_tendsto_of_tendsto (hV x).norm hRight (hP.mono fun ε h => h.1 x hx)).trans hBnd
  · have hLimit := le_of_tendsto_of_tendsto ((hV x).sub (hV y)).norm (hRight.mul_const ‖x-y‖)
      (hP.mono fun ε h => h.2 x hx y hy)
    exact hLimit.trans (mul_le_mul_of_nonneg_right hBnd (norm_nonneg _))

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
