module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualAbsorbedTerminalMarginal
public import InterlacingDiffusions.Kernel.TerminalDensityTestBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerDensityExhaustionTrace

/-! The literal fixed-time block projections and submass in the nonregular
parts of the paper's boundary convention. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology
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

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k

include hv in
/-- The literal unequal block projects to the actual dual collision-killed
law in the nonregular cases of (6) and (7). The block density is integrable,
nonnegative almost everywhere, and has at most unit mass. -/
theorem actual_absorbedUnequalDensity_terminal_marginal_of_nonregularBC {n : ℕ}
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hStart : unequalInterlaces x y) :
    let μ := terminalInterlacingVolume {z | unequalInterlaces z.1 z.2} I
    let q := fun z => BlockFormula.unequalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x z.1 y z.2
    let law := actualLifetimeRegularKMMeasure G R.dual hNull hc kd_pos t y
    Measure.map Prod.snd (μ.withDensity (fun z => ENNReal.ofReal (q z))) = law ∧
      Integrable q μ ∧ (∀ᵐ z ∂μ, 0 ≤ q z) ∧ (∫ z, q z ∂μ) = law.real univ ∧ (∫ z, q z ∂μ) ≤ 1 := by
  obtain ⟨hMap, hInt, hEq, hMass⟩ :=
    actual_absorbedUnequalDensity_terminal_marginal_of_nonregular F G R hNull hc hk hv hLower hUpper
      ht x y hx hy hStart
      (fun i => G.actualDualDensity_lowerExhaustion_tendsto_zero_of_primalSigma R hNull hc hk
        ⟨v,hv⟩ ⟨y i,hy i⟩ hLower ht E)
      (fun i => G.actualDualDensity_upperExhaustion_tendsto_zero_of_primalSigma R hNull hc hk
        ⟨v,hv⟩ ⟨y i,hy i⟩ hUpper ht E)
  exact ⟨hMap, hInt, ae_nonneg_of_integral_eq_projected_density_mass _ _ _ _
    measurable_snd hInt hMap hEq, hEq, hMass⟩

include hv in
/-- The literal equal block projects to the actual dual collision-killed
law in the nonregular cases of (8) and (9), with the left atom retained
in its primal cumulative. -/
theorem actual_absorbedEqualDensity_terminal_marginal_of_nonregularBC {n : ℕ}
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x y : Fin n → ℝ)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hStart : equalInterlaces x y) :
    let μ := terminalInterlacingVolume {z | equalInterlaces z.1 z.2} I
    let q := fun z => BlockFormula.equalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x z.1 y z.2
    let law := actualLifetimeRegularKMMeasure G R.dual hNull hc kd_pos t y
    Measure.map Prod.snd (μ.withDensity (fun z => ENNReal.ofReal (q z))) = law ∧
      Integrable q μ ∧ (∀ᵐ z ∂μ, 0 ≤ q z) ∧ (∫ z, q z ∂μ) = law.real univ ∧ (∫ z, q z ∂μ) ≤ 1 := by
  obtain ⟨hMap, hInt, hEq, hMass⟩ :=
    actual_absorbedEqualDensity_terminal_marginal_of_nonregular F G R hNull hc hk hv hLower hUpper
      ht x y hx hy hStart
      (fun i => G.actualDualDensity_upperExhaustion_tendsto_zero_of_primalSigma R hNull hc hk
        ⟨v,hv⟩ ⟨y i,hy i⟩ hUpper ht E)
  exact ⟨hMap, hInt, ae_nonneg_of_integral_eq_projected_density_mass _ _ _ _
    measurable_snd hInt hMap hEq, hEq, hMass⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
