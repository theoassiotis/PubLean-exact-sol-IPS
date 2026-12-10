module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularTerminalProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularKMMeasure
public import InterlacingDiffusions.Kernel.DiffusionBlockTerminalMass
public import InterlacingDiffusions.Kernel.TerminalBlockMeasurability
public import InterlacingDiffusions.Kernel.TerminalDensityTestBounds

/-! The genuine two-wall terminal marginal and unit mass bound. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u)

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "K" => F.ambientReflectedTimeKernel hlu hNull Lb hb
local notation "p" => F.reflectedLebesgueDensity hlu hNull Lb hb R
local notation "Q" => F.reflectedClosedRealCDF hlu
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)
local notation "phat" => actualLifetimeRegularDensity G Rd hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c 1

/-- Measurability of the actual determinant on the interior terminal
chamber, including for primal starts at either physical reflecting endpoint. -/
theorem measurable_actualTwoRegularBlockDensity_terminal_indicator {nx ny : ℕ}
    (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))) (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) {t : ℝ≥0} (ht : 0 < t)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (hy : ∀ i, y i ∈ I) :
    Measurable ((interlacingLiveSet weak I I).indicator (fun z =>
      diffusionBlockDensity rank (p t) (Q t) (phat t) mhat x z.1 y z.2)) := by
  apply measurable_diffusionBlockDensity_terminal_indicator weak
    (interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed)
    rank (p t) (Q t) (phat t) mhat x y
  · exact fun i => F.reflectedLebesgueDensity_continuousOn_terminal hlu hNull Lb hb R ht (x i)
  · exact fun i z hz => (F.reflectedClosedRealCDF_terminal_hasDerivAt hlu hNull Lb hb R ht
      (x i) ⟨z,hz⟩).continuousAt.continuousWithinAt
  · intro i
    have h := (F.reflectedLebesgueDensity_start_deriv_continuousOn_pair hlu hNull Lb hb R G hc hkhat ht).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨hy i,hz⟩)
    exact continuousOn_const.mul h
  · exact fun i => actualLifetimeRegularDensity_continuousOn_terminal G Rd hNull hc hkhat ht ⟨y i,hy i⟩
  · exact R.scaleDensity_continuousOn hc 1

/-- Projection of the literal two-regular-wall unequal determinant to
the actual dual collision-killed law. -/
theorem actualTwoRegularUnequalDensity_terminal_marginal {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
     (hx : ∀ i, x i ∈ J) (hy : ∀ j, y j ∈ I) (hStart : unequalInterlaces x y) :
    let μ := terminalInterlacingVolume {z | unequalInterlaces z.1 z.2} I
    let q := fun z => BlockFormula.unequalDensity (p t) (Q t)
      (phat t) mhat x z.1 y z.2
    let law := actualLifetimeRegularKMMeasure G Rd hNull hc hkhat t y
    Measure.map Prod.snd (μ.withDensity (fun z => ENNReal.ofReal (q z))) = law ∧
      Integrable q μ ∧ (∀ᵐ z ∂μ, 0 ≤ q z) ∧ (∫ z, q z ∂μ) = law.real univ ∧ (∫ z, q z ∂μ) ≤ 1 := by
  intro μ q law
  obtain ⟨hMass,hSupport⟩ := actualLifetimeRegularKMMeasure_properties G Rd hNull hc hkhat
    y hy (monotone_unequalInterlaces_Y hStart) t ht
  have hMeas := F.measurable_actualTwoRegularBlockDensity_terminal_indicator hlu hNull Lb hb R G hc
    _ (isClosed_unequalInterlacing n) (fun i j => if i.val ≤ j.val then 1 else 0) ht x y hy
  have hNonneg (z : Fin n → ℝ) (hz : z ∈ interiorStrictChamber I n) :=
    F.actualTwoRegularUnequalDensity_ae_nonneg_on_inverseFibre hlu hNull Lb hb R G hc ht x y z hx hy hz.2 hStart
  obtain ⟨hMap,hInt,hEq,hBnd⟩ := diffusionUnequalDensity_terminal_marginal_of_collisionKilled I R.isOpen
    (p t) (Q t) (phat t) mhat x y law rfl hSupport hMass
    (by simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity] using hMeas) hNonneg
    (fun z hz => F.integral_actualTwoRegularUnequalDensity_terminal hlu hNull Lb hb R G hc ht x y z hx hy hStart hz.1.monotone hz.2)
  exact ⟨hMap,hInt,ae_nonneg_of_integral_eq_projected_density_mass _ _ _ _
    measurable_snd hInt hMap hEq,hEq,hBnd⟩

/-- Every positive-time determinant row from the two-wall physical
carrier is a subprobability. -/
theorem actualTwoRegularUnequalDensity_terminal_mass_le_one {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (hx : ∀ i, x i ∈ J) (hy : ∀ j, y j ∈ I) (hStart : unequalInterlaces x y) :
    ((terminalInterlacingVolume {z | unequalInterlaces z.1 z.2} I).withDensity
      (fun z => ENNReal.ofReal (BlockFormula.unequalDensity (p t) (Q t)
        (phat t) mhat x z.1 y z.2))) univ ≤ 1 := by
  obtain ⟨hMap,_,_,_,_⟩ := F.actualTwoRegularUnequalDensity_terminal_marginal
    hlu hNull Lb hb R G hc ht x y hx hy hStart
  have hm := (actualLifetimeRegularKMMeasure_properties G Rd hNull hc hkhat y hy
    (monotone_unequalInterlaces_Y hStart) t ht).1
  rw [← hMap,Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ] at hm
  exact hm

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
