module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularSourceAdjacent
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCompatibleBarrierEndpoints

/-! Literal scalar-family, eigenfunction and compatibility premises for
one two-regular source edge. Both probabilistic conclusions are derived. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon TwoRegularJointStage ScalarTwoRegularSiegmundFamily InterlacingDiffusions.Multilevel

universe u₀

/-- Actual source data for the edge n→n+1 with two regular endpoints.
The drift is literally the supplied original row drift. No joint pair law,
canonical SDER, identification, or lower survival is an input. -/
structure GTTwoRegularSourceData (l u : ℝ)
    (K : ∀ j, MarkovTransitionFamily (GTInteriorRow (Ioo l u) j))
    (link : ∀ j, Kernel (GTInteriorRow (Ioo l u) (j+1)) (GTInteriorRow (Ioo l u) j))
    (C : ℕ → MultilevelUpperCoefficients) (n : ℕ) where
  Ω₀ : Type u₀
  [m₀ : MeasurableSpace Ω₀]
  P₀ : Measure Ω₀
  [probability : IsProbabilityMeasure P₀]
  B₀ : ℝ≥0 → Ω₀ → ℝ
  brownian : IsBrownianReal B₀ P₀
  ℱ₀ : Filtration ℝ≥0 m₀
  adapted : StronglyAdapted ℱ₀ B₀
  independent : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀
  nulls : ∀ A : Set Ω₀, P₀ A=0 → MeasurableSet[ℱ₀ 0] A
  a : ℝ → ℝ
  extension : ScalarTwoRegularExtension a (C n).b l u
  scalarFamily : ScalarTwoRegularSiegmundFamily P₀ B₀ brownian ℱ₀ adapted independent extension
  lower_lt_upper : l<u
  regular : ScalarDiffusionRegularOn a (C n).b (Ioo l u)
  lower_regular : ScalarRegularEndpointLimits a (C n).b (Ioo l u) l
  upper_regular : ScalarRegularEndpointLimits a (C n).b (Ioo l u) u
  diffusion_eq : (C n).σ=fun r => Real.sqrt (2*a r)
  lower_endpoint : (C n).eL=some l
  upper_endpoint : (C n).eU=some u
  domain_eq : (C n).domain=Icc l u
  dual_lipschitz_constant : ℝ≥0
  dual_lipschitz : LipschitzOnWith dual_lipschitz_constant (fun r => deriv a r-(C n).b r) (Ioo l u)
  c : ℝ
  exhaustion : ScalarInteriorExhaustion (Ioo l u) c
  dualFamily : LifetimeScalarKernelFamily extension.diffusion extension.dualDrift exhaustion
    brownian ℱ₀ adapted independent
  anchor_mem : c ∈ Ioo l u
  rate : ℝ
  h : GTInteriorRow (Ioo l u) n → ℝ≥0∞
  measurable_h : Measurable h
  positive_finite_h : ∀ y, 0<h y ∧ h y<∞
  eigenrelation : ∀ t y, ∫⁻ y', h y' ∂actualFellerKMKernel (n := n+1) dualFamily
    (dualInteriorRegular (E := extension)) nulls anchor_mem
    (one_div_pos.mpr (mul_pos (extension.regular.positive c (mem_univ c)) one_pos)) t y =
      fellerDoobEigenvalue rate t*h y
  positive_finite_normalization : ∀ x : GTInteriorRow (Ioo l u) (n+1),
    0<actualTwoRegularUnequalNormalizer a (C n).b l u c n h x ∧
      actualTwoRegularUnequalNormalizer a (C n).b l u c n h x<∞
  lower_kernel : ∀ s t, s≤t → (K n).kernel s t=
    actualFellerKMDoobKernel (n := n+1) dualFamily (dualInteriorRegular (E := extension))
      nulls anchor_mem
      (one_div_pos.mpr (mul_pos (extension.regular.positive c (mem_univ c)) one_pos))
      (t-s) (fellerDoobEigenvalue rate (t-s)) h
  upper_kernel : ∀ s t, s≤t → (K (n+1)).kernel s t=
    letI := scalarFamily.actualTwoRegularInteriorUpperKernel_isFinite (n := n)
      lower_lt_upper nulls (C n).L (by
        exact (C n).drift_lipschitz.mono (by rw [domain_eq]; exact Ioo_subset_Icc_self)) regular (t-s)
    hTransform (scalarFamily.actualTwoRegularInteriorUpperKernel (n := n) lower_lt_upper nulls
      (C n).L (by exact (C n).drift_lipschitz.mono (by rw [domain_eq]; exact Ioo_subset_Icc_self)) regular (t-s))
      (fellerDoobEigenvalue rate (t-s)) (actualTwoRegularUnequalNormalizer a (C n).b l u c n h)
  normalized_link : link n=(actualTwoRegularUnequalNormalizedLink a (C n).b l u c n h).map liveYProjection

namespace GTTwoRegularSourceData
variable {l u : ℝ}
  {K : ∀ j, MarkovTransitionFamily (GTInteriorRow (Ioo l u) j)}
  {link : ∀ j, Kernel (GTInteriorRow (Ioo l u) (j+1)) (GTInteriorRow (Ioo l u) j)}
  {C : ℕ → MultilevelUpperCoefficients} {n : ℕ}
  (S : GTTwoRegularSourceData l u K link C n)

/-- The original source modulus supplies the paper's normalized YW bound. -/
theorem exists_normalized_YW_modulus :
    ∃ ρ : ℝ → ℝ, YWModulusData ρ ∧
      ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x≠y →
        (Real.sqrt (S.a x)-Real.sqrt (S.a y))^2≤ρ |x-y| := by
  let A : ℝ := (C n).K+1
  have hA : 0<A := add_pos_of_nonneg_of_pos (C n).K.coe_nonneg zero_lt_one
  refine ⟨fun r => A*(C n).ρ r,(C n).modulus.mul_pos A hA,?_⟩
  intro x hx y hy hxy
  have hxD : x∈(C n).domain := by rw [S.domain_eq]; exact Ioo_subset_Icc_self hx
  have hyD : y∈(C n).domain := by rw [S.domain_eq]; exact Ioo_subset_Icc_self hy
  have hN := (C n).noise_le x hxD y hyD hxy
  rw [S.diffusion_eq] at hN
  dsimp only at hN
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ)≤2),Real.sqrt_mul (by norm_num : (0 : ℝ)≤2),
    ← mul_sub,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)] at hN
  have hρ : 0≤(C n).ρ |x-y| := ((C n).modulus.positive _ (abs_pos.mpr (sub_ne_zero.mpr hxy))).le
  have hh : 0≤((C n).K : ℝ)*(C n).ρ |x-y| := mul_nonneg (C n).K.coe_nonneg hρ
  dsimp only [A]
  rw [add_mul,one_mul]
  linarith only [hN,hρ,hh]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}
  {B : ∀ j, Fin (j+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ j i, IsBrownianReal (B j i) μ}
  {hBa : ∀ j i, StronglyAdapted ℱ (B j i)}
  {hind : ∀ j i s t, s≤t → Indep
    (MeasurableSpace.comap (fun ω => B j i t ω-B j i s ω) inferInstance) (ℱ s) μ}

include S in
/-- Literal source data derive the full adjacent identification on any
supplied original Brownian basis. -/
theorem adjacentIdentification [∀ j, IsMarkovKernel (link j)]
    (z : ∀ j, GTInteriorRow (Ioo l u) j) (ξ : ∀ j, Ω → GTInteriorRow (Ioo l u) j) :
    GTSourceAdjacentIdentification (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z isOpen_Ioo K link ξ C n := by
  letI : IsProbabilityMeasure S.P₀ := S.probability
  obtain ⟨ρ,hρ,hNoise⟩ := S.exists_normalized_YW_modulus
  have hb := (C n).drift_lipschitz.mono (show Ioo l u⊆(C n).domain by
    rw [S.domain_eq]; exact Ioo_subset_Icc_self)
  exact gtSourceAdjacentIdentification_twoRegular S.scalarFamily S.lower_lt_upper S.nulls
    (C n).L hb S.regular S.lower_regular S.upper_regular S.dualFamily S.anchor_mem
    S.rate S.h hρ hNoise S.dual_lipschitz_constant S.dual_lipschitz S.measurable_h
    S.positive_finite_h S.eigenrelation S.positive_finite_normalization z ξ K link C
    S.diffusion_eq rfl S.lower_endpoint S.upper_endpoint
    (by rw [S.domain_eq]) S.lower_kernel S.upper_kernel S.normalized_link

include S in
/-- Literal source data construct an actual surviving continuous lower
reference for every upper initial probability. -/
theorem compatibleBarrier (z : ∀ j, GTInteriorRow (Ioo l u) j)
    (ν : Measure (GTInteriorRow (Ioo l u) (n+1))) [IsProbabilityMeasure ν] :
    Nonempty (GTCompatibleBarrierLaw (z n) (K n) (link n ∘ₘν)) := by
  letI : IsProbabilityMeasure S.P₀ := S.probability
  let z₀ := TwoRegularJointRandomStage.twoRegularStrictFibrePair (z (n+1))
    (StrictUnequalInitialFibre.midpoint (z (n+1)))
  have hb := (C n).drift_lipschitz.mono (show Ioo l u⊆(C n).domain by
    rw [S.domain_eq]; exact Ioo_subset_Icc_self)
  exact nonempty_gtCompatibleBarrierLaw_twoRegular S.scalarFamily S.lower_lt_upper S.nulls
    (C n).L hb S.regular S.lower_regular S.upper_regular S.dualFamily S.anchor_mem
    z₀ (z n) S.rate S.h S.measurable_h S.positive_finite_h S.eigenrelation
    S.positive_finite_normalization ν (K n) S.lower_kernel (link n) S.normalized_link

include S in
/-- The two source outputs required by the top-level dispatcher. -/
theorem dispatch [∀ j, IsMarkovKernel (link j)]
    (z : ∀ j, GTInteriorRow (Ioo l u) j) (ξ : ∀ j, Ω → GTInteriorRow (Ioo l u) j) :
    GTSourceAdjacentIdentification (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z isOpen_Ioo K link ξ C n ∧
      ∀ (ν : Measure (GTInteriorRow (Ioo l u) (n+1))), IsProbabilityMeasure ν →
        Nonempty (GTCompatibleBarrierLaw (z n) (K n) (link n ∘ₘν)) := by
  letI : IsProbabilityMeasure S.P₀ := S.probability
  refine ⟨S.adjacentIdentification z ξ,?_⟩
  intro ν hν
  letI := hν
  exact S.compatibleBarrier z ν

end GTTwoRegularSourceData
end InterlacingDiffusions.Stochastic.ScalarStartLaw
