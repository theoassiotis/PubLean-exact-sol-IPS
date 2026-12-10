module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSpeedPairMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelL2

/-! The actual continued one-wall semigroup on complex L² of its original
speed measure. Reversibility and Chapman–Kolmogorov come from the same
actual stopped source laws used to construct the transition kernels. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hnoise
local notation "μ" => scalarSpeedMeasure a b I c k
local notation "H" => Lp ℂ 2 μ
local notation "mass" => fun t x => F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise (x,t)
local notation "rev" => F.speedPairMeasure_swap hNull R D L hb hρ hnoise hc hk

def l2Operator (t : ℝ≥0) : H →L[ℂ] H :=
  kernelL2Operator μ (κ t) (mass t) (rev t)

local notation "S" => F.l2Operator hNull R D L hb hρ hnoise hc hk

theorem l2Operator_apply_ae (t : ℝ≥0) (f : H) :
    S t f =ᵐ[μ] fun x => ∫ y, f y ∂κ t x :=
  kernelL2Operator_apply_ae μ (κ t) (mass t) (rev t) f

theorem l2Operator_opNorm_le (t : ℝ≥0) : ‖S t‖ ≤ 1 :=
  kernelL2Operator_opNorm_le μ (κ t) (mass t) (rev t)

theorem l2Operator_zero : S 0 = 1 := by
  apply kernelL2Operator_eq_id_of_ae_dirac
  filter_upwards [ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := c) (k := k) R)] with x hx
  exact F.realTimeKernel_zero_of_mem hNull R D L hb hρ hnoise (Or.inr hx)

theorem l2Operator_add (s t : ℝ≥0) : S (s+t) = S s * S t :=
  kernelL2Operator_comp _ _ _ _ _ _ _ _ _ _
    (F.realTimeKernel_add hNull R D L hb hρ hnoise s t)

theorem l2Operator_selfAdjoint (t : ℝ≥0) : IsSelfAdjoint (S t) :=
  kernelL2Operator_isSelfAdjoint μ (κ t) (mass t) (rev t)

theorem l2Operator_nonneg (t : ℝ≥0) : 0 ≤ S t :=
  Analysis.positiveSemigroup_of_selfAdjoint S (F.l2Operator_add hNull R D L hb hρ hnoise hc hk)
    (F.l2Operator_selfAdjoint hNull R D L hb hρ hnoise hc hk) t

theorem continuousAt_realTimeKernel_integral_zero (x : ℝ) (g : ℝ →ᵇ ℝ) :
    ContinuousAt (fun t : ℝ≥0 => ∫ y, g y ∂κ t x) 0 := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro u hu
  exact F.tendsto_integral_realStartKernel_of_upper R D L hb hρ hnoise hNull x g hu
    (fun _ => bot_le)

theorem l2Operator_tendsto_zero (f : H) :
    Tendsto (fun t : ℝ≥0 => S t f) (𝓝 0) (𝓝 f) :=
  speedKernelL2Operator_tendsto_zero R hc hk κ mass rev
    (fun _ hx => F.realTimeKernel_zero_of_mem hNull R D L hb hρ hnoise (Or.inr hx))
    (fun x _ g => F.continuousAt_realTimeKernel_integral_zero hNull R D L hb hρ hnoise x g) f

theorem l2Operator_stronglyContinuous (f : H) : Continuous (fun t : ℝ≥0 => S t f) :=
  contractiveOperatorFamily_stronglyContinuous S
    (F.l2Operator_add hNull R D L hb hρ hnoise hc hk)
    (F.l2Operator_opNorm_le hNull R D L hb hρ hnoise hc hk)
    f (F.l2Operator_tendsto_zero hNull R D L hb hρ hnoise hc hk f)

theorem l2Operator_hasDerivAt {t : ℝ} (ht : 0 < t) :
    let S₀ := fun s : ℝ => S s.toNNReal
    HasDerivAt S₀ (deriv S₀ t) t :=
  (Analysis.positiveSemigroup_hasDerivAt S
    (F.l2Operator_zero hNull R D L hb hρ hnoise hc hk)
    (F.l2Operator_add hNull R D L hb hρ hnoise hc hk)
    (F.l2Operator_nonneg hNull R D L hb hρ hnoise hc hk)
    (F.l2Operator_stronglyContinuous hNull R D L hb hρ hnoise hc hk) ht).differentiableAt.hasDerivAt

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
