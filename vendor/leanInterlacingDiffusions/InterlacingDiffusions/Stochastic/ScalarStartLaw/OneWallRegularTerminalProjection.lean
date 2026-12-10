module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularTerminalPrimitive
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularProjectionTraces
public import InterlacingDiffusions.Analysis.DiffusionBlockTerminalCutoffProjection

/-! Terminal fibre integration for the literal one-wall block formulas,
given the sign of the determinant on the fibre. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory ProbabilityTheory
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

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k

include q₀ huv in
/-- For the one-regular-wall unequal block of (12), the two endpoint
limits and all column primitives are deduced from the actual scalar laws.
Nonnegativity on the fibre is the remaining joint input. -/
theorem integral_actualOneWallUnequalDensity_terminal_of_nonneg
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤)
    {t : ℝ≥0} (ht : 0 < t) {n : ℕ}
    (x : Fin (n+1) → ℝ) (y z : Fin n → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ j, y j ∈ I)
    (hz : Monotone z) (hzI : ∀ j, z j ∈ I)
    (hnonneg : ∀ᵐ xp ∂((Measure.pi (fun _ : Fin (n+1) => volume.restrict I)).restrict
      (inverseFibre z)), 0 ≤ BlockFormula.unequalDensity (p t u v) (F.absorbedRealCDF t)
        (phat t) mhat x xp y z) :
    IntegrableOn (fun xp => BlockFormula.unequalDensity (p t u v) (F.absorbedRealCDF t)
        (phat t) mhat x xp y z)
      (inverseFibre z) (Measure.pi (fun _ : Fin (n+1) => volume.restrict I)) ∧
    (∫ xp in inverseFibre z, BlockFormula.unequalDensity (p t u v) (F.absorbedRealCDF t)
      (phat t) mhat x xp y z ∂Measure.pi (fun _ : Fin (n+1) => volume.restrict I)) =
      determinantKernel (phat t) y z := by
  let J := E.terminalCompactExhaustion
  have hLo (m : ℕ) : E.lower m ∈ I := J.interval_subset m ⟨le_rfl,J.nonempty m⟩
  have hHi (m : ℕ) : E.upper m ∈ I := J.interval_subset m ⟨J.nonempty m,le_rfl⟩
  have hPrimal (i : Fin (n+1)) :=
    F.absorbedRealCDF_both_cutoffs_tendsto_of_oppositeSigma R D hc hk q₀ hSigma ⟨x i,hx i⟩ ht E
  have hDual (i : Fin n) :=
    actualDualDensity_both_cutoffs_tendsto_of_oppositeSigma (W := W) G R D hNull hc hk
      q₀ hSigma ⟨y i,hy i⟩ ht E
  exact integral_diffusionUnequalDensity_terminal_of_compact_cutoffs J
    (p t u v) (F.absorbedRealCDF t) (phat t) mhat x y z hz hzI
    (fun i => F.actualOneWallTerminal_A_primitiveData G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv (Or.inl hSigma) J ht (hx i))
    (fun i => F.actualOneWallTerminal_C_primitiveData G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv (Or.inl hSigma) J ht ⟨y i,hy i⟩)
    (fun i => (hPrimal i).1) (fun i => (hPrimal i).2)
    (fun i => F.tendsto_actualOneWallTerminal_C_primitive_of_dual_density
      G R D hNull hc hk L hb hρ hNoise q₀ (Or.inl hSigma) ht ⟨y i,hy i⟩ E.lower hLo (hDual i).1)
    (fun i => F.tendsto_actualOneWallTerminal_C_primitive_of_dual_density
      G R D hNull hc hk L hb hρ hNoise q₀ (Or.inl hSigma) ht ⟨y i,hy i⟩ E.upper hHi (hDual i).2)
    (fun i => (scalarScaleDensity_pos a b c hk (y i)).ne')
    (fun i j => (F.absorbedRealCDF_start_deriv G hNull R D L hb hρ hNoise hc hk q₀.property
      (Or.inl hSigma) ht ⟨y i,hy i⟩ ⟨z j,hzI j⟩).deriv)
    (fun i j => actual_dual_density_source_speed_symmetry G R hNull hc hk ht ⟨z j,hzI j⟩ ⟨y i,hy i⟩)
    hnonneg

section UpperWall

variable {Wu : ScalarOneWallExhaustion I false wall}
  (Fu : OneWallLifetimeKernelFamily a b Wu hB ℱ hBa hind)

local notation "pu" => Fu.averagedDensity G hNull R D L hb hρ hNoise hc hk

include q₀ huv in
/-- The equal-size projection with a regular reflecting right wall needs
only the upper cutoff. The full primal CDF retains possible absorption
at the opposite endpoint. Nonnegativity on the fibre is a joint input. -/
theorem integral_actualUpperWallEqualDensity_terminal_of_nonneg
    (hEnd : scalarFellerLowerSigma a b I c k q₀ = ⊤ ∨ scalarFellerLowerN a b I c k q₀ = ⊤)
    {t : ℝ≥0} (ht : 0 < t) {n : ℕ} (x y z : Fin n → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ j, y j ∈ I)
    (hz : Monotone z) (hzI : ∀ j, z j ∈ I)
    (hnonneg : ∀ᵐ xp ∂((Measure.pi (fun _ : Fin n => volume.restrict I)).restrict
      (equalInverseFibre z)), 0 ≤ BlockFormula.equalDensity (pu t u v) (Fu.absorbedRealCDF t)
        (phat t) mhat x xp y z) :
    IntegrableOn (fun xp => BlockFormula.equalDensity (pu t u v) (Fu.absorbedRealCDF t)
        (phat t) mhat x xp y z)
      (equalInverseFibre z) (Measure.pi (fun _ : Fin n => volume.restrict I)) ∧
    (∫ xp in equalInverseFibre z, BlockFormula.equalDensity (pu t u v) (Fu.absorbedRealCDF t)
      (phat t) mhat x xp y z ∂Measure.pi (fun _ : Fin n => volume.restrict I)) =
      determinantKernel (phat t) y z := by
  have hE : (if false then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if false then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤) := hEnd
  let J := E.terminalCompactExhaustion
  have hHi (m : ℕ) : E.upper m ∈ I := J.interval_subset m ⟨J.nonempty m,le_rfl⟩
  have hPrimal (i : Fin n) : Tendsto (fun m => Fu.absorbedRealCDF t (x i) (E.upper m)) atTop (𝓝 1) :=
    Fu.absorbedRealCDF_wall_cutoff_tendsto R D ⟨x i,hx i⟩ ht E
  have hDual (i : Fin n) : Tendsto (fun m => phat t (E.upper m) (y i)) atTop (𝓝 0) :=
    actualDualDensity_wall_cutoff_tendsto_zero (W := Wu) G R D hNull hc hk q₀ ⟨y i,hy i⟩ ht E
  exact integral_diffusionEqualDensity_terminal_of_compact_cutoffs J
    (pu t u v) (Fu.absorbedRealCDF t) (phat t) mhat x y z hz hzI
    (fun i => Fu.actualOneWallTerminal_A_primitiveData G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hE J ht (hx i))
    (fun i => Fu.actualOneWallTerminal_C_primitiveData G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hE J ht ⟨y i,hy i⟩)
    hPrimal
    (fun i => Fu.tendsto_actualOneWallTerminal_C_primitive_of_dual_density
      G R D hNull hc hk L hb hρ hNoise q₀ hE ht ⟨y i,hy i⟩ E.upper hHi (hDual i))
    (fun i => (scalarScaleDensity_pos a b c hk (y i)).ne')
    (fun i j => (Fu.absorbedRealCDF_start_deriv G hNull R D L hb hρ hNoise hc hk q₀.property
      hE ht ⟨y i,hy i⟩ ⟨z j,hzI j⟩).deriv)
    (fun i j => actual_dual_density_source_speed_symmetry G R hNull hc hk ht ⟨z j,hzI j⟩ ⟨y i,hy i⟩)
    hnonneg

end UpperWall
end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
