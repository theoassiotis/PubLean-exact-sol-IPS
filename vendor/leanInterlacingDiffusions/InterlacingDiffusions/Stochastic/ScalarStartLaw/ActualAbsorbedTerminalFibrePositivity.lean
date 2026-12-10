module

public import InterlacingDiffusions.Kernel.TerminalInverseFibreRanks
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedBlockPositivity

/-! Exact source rank and fibre adapters for the sign of the literal
nonregular absorbed diffusion blocks. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (hv : v ∈ I)
  (hL : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
  (hU : scalarFellerUpperSigma a b I c k v = ⊤ ∨ scalarFellerUpperN a b I c k v = ⊤)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "mhat" => scalarScaleDensity a b c k

include hv hL hU in
/-- The literal unequal block is nonnegative almost everywhere on each
terminal inverse fibre, for any weakly interlacing interior start. -/
theorem actual_absorbedUnequalDensity_ae_nonneg_on_inverseFibre {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n + 1) → ℝ) (y z : Fin n → ℝ)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hz : ∀ i, z i ∈ I)
    (hStart : unequalInterlaces x y) :
    ∀ᵐ xp ∂((Measure.pi (fun _ : Fin (n + 1) => volume.restrict I)).restrict (inverseFibre z)),
      0 ≤ BlockFormula.unequalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x xp y z := by
  filter_upwards [ae_coordinates_mem_terminal_interior R.isOpen.measurableSet (inverseFibre z),
    ae_strictMono_unequalFlowRankEquiv_on_inverseFibre I z] with xp hxp hTerminal
  have hQ := actual_absorbedBlockDensity_nonneg_weak_start F G R hNull hc hk hv hL hU
    (unequalFlowRankEquiv n) ht x xp y z hx hxp hy hz (monotone_unequalFlowRankEquiv hStart) hTerminal
  simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity, unequalFlowRankEquiv_symm_val,
    unequalFlowRankShift_upperRight] using hQ

include hv hL hU in
/-- The literal equal block is nonnegative almost everywhere on each
terminal inverse fibre, for any weakly interlacing interior start. -/
theorem actual_absorbedEqualDensity_ae_nonneg_on_inverseFibre {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (x y z : Fin n → ℝ)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hz : ∀ i, z i ∈ I)
    (hStart : equalInterlaces x y) :
    ∀ᵐ xp ∂((Measure.pi (fun _ : Fin n => volume.restrict I)).restrict (equalInverseFibre z)),
      0 ≤ BlockFormula.equalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x xp y z := by
  filter_upwards [ae_coordinates_mem_terminal_interior R.isOpen.measurableSet (equalInverseFibre z),
    ae_strictMono_equalFlowRankEquiv_on_inverseFibre I z] with xp hxp hTerminal
  have hQ := actual_absorbedBlockDensity_nonneg_weak_start F G R hNull hc hk hv hL hU
    (equalFlowRankEquiv n) ht x xp y z hx hxp hy hz (monotone_equalFlowRankEquiv hStart) hTerminal
  simpa only [BlockFormula.equalDensity_eq_diffusionBlockDensity, equalFlowRankEquiv_symm_val,
    equalFlowRankShift_upperRight] using hQ

end InterlacingDiffusions.Stochastic.ScalarStartLaw
