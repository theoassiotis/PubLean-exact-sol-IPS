module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularTerminalProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularKMMeasure
public import InterlacingDiffusions.Kernel.DiffusionBlockTerminalMass
public import InterlacingDiffusions.Kernel.TerminalDensityTestBounds
public import InterlacingDiffusions.Kernel.TerminalInverseFibreRanks

/-! The one-wall terminal marginal and unit-mass bound, conditional on the
sign of the literal determinant. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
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
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤))

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k
local notation "KM" => actualLifetimeRegularKMMeasure G R.dual hNull hc hkhat

include q₀ huv hEnd in
/-- Measurability of the actual determinant on the interior terminal
chamber, including for primal starts at the regular reflecting wall. -/
theorem measurable_actualOneWallBlockDensity_terminal_indicator {nx ny : ℕ}
    (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))) (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) {t : ℝ≥0} (ht : 0 < t)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ i, y i ∈ I) :
    Measurable ((interlacingLiveSet weak I I).indicator (fun z =>
      diffusionBlockDensity rank (p t u v) (F.absorbedRealCDF t) (phat t) mhat x z.1 y z.2)) := by
  apply measurable_diffusionBlockDensity_terminal_indicator weak
    (interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed)
    rank (p t u v) (F.absorbedRealCDF t) (phat t) mhat x y
  · exact fun i => F.averagedDensity_continuousOn_terminal_insertWall G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht (hx i)
  · exact fun i z hz => (F.absorbedRealCDF_terminal_deriv_insertWall G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht (hx i) ⟨z,hz⟩).continuousAt.continuousWithinAt
  · intro i
    have h := (F.averagedDensity_start_deriv_continuousOn_pair G hNull R D L hb hρ hNoise
      hc hk q₀.property hEnd ht u v huv).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨hy i,hz⟩)
    exact continuousOn_const.mul h
  · exact fun i => actualLifetimeRegularDensity_continuousOn_terminal G R.dual hNull hc hkhat ht ⟨y i,hy i⟩
  · exact R.scaleDensity_continuousOn hc k

include q₀ huv in
/-- Projection of the literal single-regular-wall unequal determinant to
the actual dual collision-killed law, once the determinant sign is known. -/
theorem actualOneWallUnequalDensity_terminal_marginal_of_nonneg {n : ℕ}
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ j, y j ∈ I) (hStart : unequalInterlaces x y)
    (hNonneg : ∀ z ∈ interiorStrictChamber I n,
      ∀ᵐ xp ∂((Measure.pi (fun _ : Fin (n+1) => volume.restrict I)).restrict (inverseFibre z)),
        0 ≤ BlockFormula.unequalDensity (p t u v) (F.absorbedRealCDF t) (phat t) mhat x xp y z) :
    let μ := terminalInterlacingVolume {z | unequalInterlaces z.1 z.2} I
    let q := fun z => BlockFormula.unequalDensity (p t u v) (F.absorbedRealCDF t)
      (phat t) mhat x z.1 y z.2
    let law := KM t y
    Measure.map Prod.snd (μ.withDensity (fun z => ENNReal.ofReal (q z))) = law ∧
      Integrable q μ ∧ (∀ᵐ z ∂μ, 0 ≤ q z) ∧ (∫ z, q z ∂μ) = law.real univ ∧ (∫ z, q z ∂μ) ≤ 1 := by
  intro μ q law
  obtain ⟨hMass,hSupport⟩ := actualLifetimeRegularKMMeasure_properties G R.dual hNull hc hkhat
    y hy (monotone_unequalInterlaces_Y hStart) t ht
  have hMeas := F.measurable_actualOneWallBlockDensity_terminal_indicator G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv (Or.inl hSigma) _ (isClosed_unequalInterlacing n)
    (fun i j => if i.val ≤ j.val then 1 else 0) ht x y hx hy
  obtain ⟨hMap,hInt,hEq,hBnd⟩ := diffusionUnequalDensity_terminal_marginal_of_collisionKilled I R.isOpen
    (p t u v) (F.absorbedRealCDF t) (phat t) mhat x y law rfl hSupport hMass
    (by simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity] using hMeas) hNonneg
    (fun z hz => F.integral_actualOneWallUnequalDensity_terminal_of_nonneg G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hSigma ht x y z hx hy hz.1.monotone hz.2 (hNonneg z hz))
  exact ⟨hMap,hInt,ae_nonneg_of_integral_eq_projected_density_mass _ _ _ _
    measurable_snd hInt hMap hEq,hEq,hBnd⟩

section UpperWall

variable {Wu : ScalarOneWallExhaustion I false wall}
  (Fu : OneWallLifetimeKernelFamily a b Wu hB ℱ hBa hind)

local notation "pu" => Fu.averagedDensity G hNull R D L hb hρ hNoise hc hk

include q₀ huv in
/-- With a regular reflecting upper wall, the equal determinant has the
actual collision-killed marginal whenever its terminal fibre sign holds. -/
theorem actualUpperWallEqualDensity_terminal_marginal_of_nonneg {n : ℕ}
    (hE : scalarFellerLowerSigma a b I c k q₀ = ⊤ ∨ scalarFellerLowerN a b I c k q₀ = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x y : Fin n → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ j, y j ∈ I) (hStart : equalInterlaces x y)
    (hNonneg : ∀ z ∈ interiorStrictChamber I n,
      ∀ᵐ xp ∂((Measure.pi (fun _ : Fin n => volume.restrict I)).restrict (equalInverseFibre z)),
        0 ≤ BlockFormula.equalDensity (pu t u v) (Fu.absorbedRealCDF t) (phat t) mhat x xp y z) :
    let μ := terminalInterlacingVolume {z | equalInterlaces z.1 z.2} I
    let q := fun z => BlockFormula.equalDensity (pu t u v) (Fu.absorbedRealCDF t)
      (phat t) mhat x z.1 y z.2
    let law := KM t y
    Measure.map Prod.snd (μ.withDensity (fun z => ENNReal.ofReal (q z))) = law ∧
      Integrable q μ ∧ (∀ᵐ z ∂μ, 0 ≤ q z) ∧ (∫ z, q z ∂μ) = law.real univ ∧ (∫ z, q z ∂μ) ≤ 1 := by
  intro μ q law
  obtain ⟨hMass,hSupport⟩ := actualLifetimeRegularKMMeasure_properties G R.dual hNull hc hkhat
    y hy (monotone_equalInterlaces_Y hStart) t ht
  have hMeas := Fu.measurable_actualOneWallBlockDensity_terminal_indicator G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hE _ (isClosed_equalInterlacing n)
    (fun i j => if i.val < j.val then 1 else 0) ht x y hx hy
  obtain ⟨hMap,hInt,hEq,hBnd⟩ := diffusionEqualDensity_terminal_marginal_of_collisionKilled I R.isOpen
    (pu t u v) (Fu.absorbedRealCDF t) (phat t) mhat x y law rfl hSupport hMass
    (by simpa only [BlockFormula.equalDensity_eq_diffusionBlockDensity] using hMeas) hNonneg
    (fun z hz => Fu.integral_actualUpperWallEqualDensity_terminal_of_nonneg G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hE ht x y z hx hy hz.1.monotone hz.2 (hNonneg z hz))
  exact ⟨hMap,hInt,ae_nonneg_of_integral_eq_projected_density_mass _ _ _ _
    measurable_snd hInt hMap hEq,hEq,hBnd⟩

end UpperWall
end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
