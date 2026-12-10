module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEqualWeightedIntertwining
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEqualInitialBoundaryTraces
public import InterlacingDiffusions.Analysis.OrderedChamberIntegral

/-! Exact source equal-size initial-Y projection, including its
positive-finite normalization. -/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions

/-- Actual speed-weighted equal initial fibre normalization. -/
def equalDiffusionProjectionNormalizer {n : ℕ} (I : Set ℝ) (mhat : ℝ → ℝ)
    (hhat : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ y in equalInitialFibre I x, (∏ i, mhat (y i)) * hhat y

/-- The equal initial-Y coordinates belong to their strict chamber
Lebesgue-a.e., even when the upper row is only weakly ordered. -/
theorem ae_mem_equalInitialFibre_interiorStrictChamber {n : ℕ}
    {I : Set ℝ} (hI : MeasurableSet I) (x : Fin n → ℝ) :
    ∀ᵐ y ∂((volume : Measure (Fin n → ℝ)).restrict (equalInitialFibre I x)),
      y ∈ interiorStrictChamber I n := by
  have hInj : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), Function.Injective y := by
    rw [volume_pi]
    exact ae_injective_tuple volume n
  filter_upwards [ae_restrict_mem (measurableSet_equalInitialFibre hI x), ae_restrict_of_ae hInj] with y hy hInj
  exact ⟨(monotone_equalInterlaces_Y hy.1).strictMono_of_injective hInj,hy.2⟩

namespace Stochastic.ScalarStartLaw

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
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k

/-- Actual initial weighted equal-size determinant identity under the
nonregular cases of (8)–(9) in Proposition 2.16. -/
theorem integral_actual_weighted_equalDensity_of_nonregularBC {n : ℕ}
    (hv : v ∈ I) (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x xp yp : Fin (n+1) → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hOrder : Monotone x)
    (hTerminal : StrictMono (Sum.elim xp yp ∘ equalFlowRankEquiv (n+1))) :
    let d := fun y : Fin (n+1) → ℝ => (∏ i, mhat (y i)) *
      BlockFormula.equalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x xp y yp
    IntegrableOn d (equalInitialFibre I x) volume ∧
      (∫ y in equalInitialFibre I x, d y) =
        (∏ j, mhat (yp j)) * determinantKernel (p t) x xp := by
  apply integral_actual_weighted_equalDensity_of_compact_cutoffs F G R hNull hc hk
    hv hLower hUpper ht x xp yp hx hxp hyp hOrder hTerminal
  · intro j
    exact F.actualDensity_lowerExhaustion_tendsto_zero_of_primalN R hNull hc hk
      ⟨v,hv⟩ ⟨xp j,hxp j⟩ hLower ht E
  · intro j
    exact F.absorbedRealCDF_startLowerExhaustion_tendsto_one_of_nonregularBC
      G R hNull hc hk ⟨v,hv⟩ ⟨yp j,hyp j⟩ hLower hUpper t E

/-- The normalized density identity in the equal convention. Both
physical fibre integrals are assumed integrable and strictly positive. -/
theorem integral_actual_normalized_weighted_equalDensity_of_nonregularBC {n : ℕ}
    (hv : v ∈ I) (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (lambda : ℝ) (hhat : (Fin (n+1) → ℝ) → ℝ)
    (x xp yp : Fin (n+1) → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hOrder : Monotone x)
    (hTerminal : StrictMono (Sum.elim xp yp ∘ equalFlowRankEquiv (n+1)))
    (hPos : ∀ y ∈ interiorStrictChamber I (n+1), 0 < hhat y)
    (hHx : IntegrableOn (fun y : Fin (n+1) → ℝ => (∏ i, mhat (y i)) * hhat y) (equalInitialFibre I x) volume ∧
      0 < equalDiffusionProjectionNormalizer I mhat hhat x)
    (hHxp : IntegrableOn (fun y : Fin (n+1) → ℝ => (∏ i, mhat (y i)) * hhat y) (equalInitialFibre I xp) volume ∧
      0 < equalDiffusionProjectionNormalizer I mhat hhat xp) :
    let r := Real.exp (-lambda * (t : ℝ))
    let H := equalDiffusionProjectionNormalizer I mhat hhat
    let q := fun y => BlockFormula.equalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x xp y yp
    let d := fun y : Fin (n+1) → ℝ => (((∏ i, mhat (y i)) * hhat y) / H x) *
      ((r * hhat yp / hhat y) * q y)
    IntegrableOn d (equalInitialFibre I x) volume ∧ (∫ y in equalInitialFibre I x, d y) =
      ((r * H xp / H x) * determinantKernel (p t) x xp) *
        (((∏ j, mhat (yp j)) * hhat yp) / H xp) := by
  intro r H q d
  obtain ⟨hBase,hIntegral⟩ :=
    integral_actual_weighted_equalDensity_of_nonregularBC F G R hNull hc hk hv hLower hUpper
      ht x xp yp hx hxp hyp hOrder hTerminal
  have hEq : d =ᵐ[volume.restrict (equalInitialFibre I x)]
      (fun y => (r * hhat yp / H x) * ((∏ i, mhat (y i)) * q y)) := by
    filter_upwards [ae_mem_equalInitialFibre_interiorStrictChamber R.isOpen.measurableSet x] with y hy
    dsimp only [d]
    field_simp [(hPos y hy).ne',show H x ≠ 0 from hHx.2.ne']
  refine ⟨(hBase.const_mul (r * hhat yp / H x)).congr hEq.symm,?_⟩
  rw [integral_congr_ae hEq, integral_const_mul]
  change (r * hhat yp / H x) * (∫ y in equalInitialFibre I x, (∏ i, mhat (y i)) *
      BlockFormula.equalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x xp y yp) =
    ((r * H xp / H x) * determinantKernel (p t) x xp) * (((∏ j, mhat (yp j)) * hhat yp) / H xp)
  rw [hIntegral]
  field_simp [show H x ≠ 0 from hHx.2.ne',show H xp ≠ 0 from hHxp.2.ne']

end Stochastic.ScalarStartLaw
end InterlacingDiffusions
