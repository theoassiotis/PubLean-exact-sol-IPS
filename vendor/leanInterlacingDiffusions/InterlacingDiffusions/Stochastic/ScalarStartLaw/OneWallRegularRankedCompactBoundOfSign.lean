module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRankedCompactBound
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBlockPositivity

/-! Actual source-ranked compact bounds after the killed-dual determinant sign proof. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option quotPrecheck false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory CompactlySupported
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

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
  (u v : I)

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "mhat" => scalarScaleDensity a b c k

/-- Actual half-closed fixed-time second projection to the collision-killed dual,
with determinant sign supplied by the killed-dual rectangle proof. -/
theorem actualOneWallUnequalDensity_terminal_marginal {n : ℕ}
    (q₀ : I) (huv : u.val < v.val)
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ j, y j ∈ I) (hStart : unequalInterlaces x y) :
    let μ := terminalInterlacingVolume {z | unequalInterlaces z.1 z.2} I
    let q := fun z => BlockFormula.unequalDensity (p t u v) (F.absorbedRealCDF t)
      (phat t) mhat x z.1 y z.2
    let law := actualLifetimeRegularKMMeasure G R.dual hNull hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t y
    Measure.map Prod.snd (μ.withDensity (fun z => ENNReal.ofReal (q z))) = law ∧
      Integrable q μ ∧ (∀ᵐ z ∂μ, 0 ≤ q z) ∧ (∫ z, q z ∂μ) = law.real univ ∧ (∫ z, q z ∂μ) ≤ 1 := by
  exact F.actualOneWallUnequalDensity_terminal_marginal_of_nonneg G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hSigma ht x y hx hy hStart
    (fun z hz => F.actualOneWallUnequalDensity_ae_nonneg_on_inverseFibre G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv (Or.inl hSigma) ht x y z hx hy hz.2 hStart)

/-- The literal unequal terminal density defines an actual subprobability
measure; this is its ENNReal mass bound, with no determinant-sign premise. -/
theorem actualOneWallUnequalDensity_terminal_mass_le_one {n : ℕ}
    (q₀ : I) (huv : u.val < v.val)
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ j, y j ∈ I)
    (hStart : unequalInterlaces x y) :
    ((terminalInterlacingVolume {z | unequalInterlaces z.1 z.2} I).withDensity
      (fun z => ENNReal.ofReal (BlockFormula.unequalDensity (p t u v)
        (F.absorbedRealCDF t) (phat t) mhat x z.1 y z.2))) univ ≤ 1 := by
  obtain ⟨hMap,_,_,_,_⟩ :=
    F.actualOneWallUnequalDensity_terminal_marginal G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv hSigma ht x y hx hy hStart
  have hm := (actualLifetimeRegularKMMeasure_properties G R.dual hNull hc
    (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) y hy
    (monotone_unequalInterlaces_Y hStart) t ht).1
  rw [← hMap,Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ] at hm
  exact hm

/-- The source unequal-rank compact bound, with the actual determinant
sign discharged by the killed-dual rectangle theorem. -/
theorem norm_actualRankedRegularUnequalBlockTest_le {n : ℕ}
    (q₀ : I) (huv : u.val < v.val)
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤)
    {K : Set (Fin (2*n+1) → ℝ)} (hK : IsCompact K)
    (hKI : K ⊆ scalarInteriorProduct I (2*n+1))
    (f : C_c((Fin (2*n+1) → ℝ), ℝ)) (hfK : tsupport f ⊆ K)
    {t : ℝ} (ht : 0 < t) (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ j, y j ∈ I)
    (hStart : unequalInterlaces x y) :
    ‖F.actualRankedRegularBlockTest G R D hNull hc hk L hb hρ hNoise u v
      (unequalFlowRankEquiv n) (K := K) f t (Sum.elim x y)‖ ≤
      ‖f.toBoundedContinuousFunction‖ := by
  apply F.norm_actualRankedRegularUnequalBlockTest_le_of_fibre_nonneg G R D hNull hc hk
    L hb hρ hNoise u v q₀ huv hSigma hK hKI f hfK ht x y hx hy hStart
  intro z hz
  exact F.actualOneWallUnequalDensity_ae_nonneg_on_inverseFibre G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv (Or.inl hSigma) (Real.toNNReal_pos.mpr ht) x y z hx hy hz.2 hStart

section UpperWall
variable {Wu : ScalarOneWallExhaustion I false wall}
  (Fu : OneWallLifetimeKernelFamily a b Wu hB ℱ hBa hind)

/-- Actual half-closed fixed-time second projection to the collision-killed dual,
with determinant sign supplied by the killed-dual rectangle proof. -/
theorem actualUpperWallEqualDensity_terminal_marginal {n : ℕ}
    (q₀ : I) (huv : u.val < v.val)
    (hE : scalarFellerLowerSigma a b I c k q₀ = ⊤ ∨ scalarFellerLowerN a b I c k q₀ = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x y : Fin n → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ j, y j ∈ I) (hStart : equalInterlaces x y) :
    let μ := terminalInterlacingVolume {z | equalInterlaces z.1 z.2} I
    let q := fun z => BlockFormula.equalDensity (Fu.averagedDensity G hNull R D L hb hρ hNoise hc hk t u v) (Fu.absorbedRealCDF t)
      (phat t) mhat x z.1 y z.2
    let law := actualLifetimeRegularKMMeasure G R.dual hNull hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t y
    Measure.map Prod.snd (μ.withDensity (fun z => ENNReal.ofReal (q z))) = law ∧
      Integrable q μ ∧ (∀ᵐ z ∂μ, 0 ≤ q z) ∧ (∫ z, q z ∂μ) = law.real univ ∧ (∫ z, q z ∂μ) ≤ 1 := by
  exact Fu.actualUpperWallEqualDensity_terminal_marginal_of_nonneg G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hE ht x y hx hy hStart
    (fun z hz => Fu.actualOneWallEqualDensity_ae_nonneg_on_inverseFibre G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hE ht x y z hx hy hz.2 hStart)

/-- The actual upper-wall equal-rank terminal density is a subprobability
measure, including weakly interlacing half-closed starts. -/
theorem actualUpperWallEqualDensity_terminal_mass_le_one {n : ℕ}
    (q₀ : I) (huv : u.val < v.val)
    (hEnd : scalarFellerLowerSigma a b I c k q₀ = ⊤ ∨ scalarFellerLowerN a b I c k q₀ = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x y : Fin n → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ j, y j ∈ I)
    (hStart : equalInterlaces x y) :
    ((terminalInterlacingVolume {z | equalInterlaces z.1 z.2} I).withDensity
      (fun z => ENNReal.ofReal (BlockFormula.equalDensity
        (Fu.averagedDensity G hNull R D L hb hρ hNoise hc hk t u v)
        (Fu.absorbedRealCDF t) (phat t) mhat x z.1 y z.2))) univ ≤ 1 := by
  obtain ⟨hMap,_,_,_,_⟩ :=
    Fu.actualUpperWallEqualDensity_terminal_marginal G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv hEnd ht x y hx hy hStart
  have hm := (actualLifetimeRegularKMMeasure_properties G R.dual hNull hc
    (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) y hy
    (monotone_equalInterlaces_Y hStart) t ht).1
  rw [← hMap,Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ] at hm
  exact hm

/-- The upper reflecting wall equal-rank compact bound with the actual
source determinant sign discharged. -/
theorem norm_actualRankedRegularUpperEqualBlockTest_le {n : ℕ}
    (q₀ : I) (huv : u.val < v.val)
    (hEnd : scalarFellerLowerSigma a b I c k q₀ = ⊤ ∨ scalarFellerLowerN a b I c k q₀ = ⊤)
    {K : Set (Fin (2*n) → ℝ)} (hK : IsCompact K)
    (hKI : K ⊆ scalarInteriorProduct I (2*n))
    (f : C_c((Fin (2*n) → ℝ), ℝ)) (hfK : tsupport f ⊆ K)
    {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ j, y j ∈ I)
    (hStart : equalInterlaces x y) :
    ‖Fu.actualRankedRegularBlockTest G R D hNull hc hk L hb hρ hNoise u v
      (equalFlowRankEquiv n) (K := K) f t (Sum.elim x y)‖ ≤
      ‖f.toBoundedContinuousFunction‖ := by
  apply Fu.norm_actualRankedRegularUpperEqualBlockTest_le_of_fibre_nonneg G R D hNull hc hk
    L hb hρ hNoise u v q₀ huv hEnd hK hKI f hfK ht x y hx hy hStart
  intro z hz
  exact Fu.actualOneWallEqualDensity_ae_nonneg_on_inverseFibre G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd (Real.toNNReal_pos.mpr ht) x y z hx hy hz.2 hStart

end UpperWall
end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
