module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallReverseAbsorbedCDF
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBoundaryJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularTerminalPrimitive
public import InterlacingDiffusions.Analysis.ScalarCDFMixedFlux
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The actual D row for either regular absorbing primal endpoint in
the opposite unequal convention (10)–(11), arXiv:1607.07182v3. The D row
is the genuine one-wall reflected dual density at all half-closed starts. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory InnerProductSpace
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

/-- One density for the actual reflecting dual at all half-closed starts,
with genuine spatial and time jets on its reflected local charts. -/
structure OneWallReflectedDEntry
    (a d : ℝ → ℝ) {I : Set ℝ} {wall : ℝ} {isLower : Bool}
    (W : ScalarOneWallExhaustion I isLower wall) (K : ℝ≥0 → Kernel ℝ ℝ) where
  density : ℝ≥0 → ℝ → ℝ → ℝ
  law_eq : ∀ t : ℝ≥0, 0 < t → ∀ x ∈ insert wall I,
    K t x = (volume.restrict I).withDensity (fun y => ENNReal.ofReal (density t x y))
  nonneg : ∀ t : ℝ≥0, 0 < t → ∀ x ∈ insert wall I, ∀ y ∈ I, 0 ≤ density t x y
  continuous : ContinuousOn (fun w : ℝ × ℝ × ℝ => density w.1.toNNReal w.2.1 w.2.2)
    (Ioi (0 : ℝ) ×ˢ (insert wall I ×ˢ I))
  wall_derivative : ∀ t : ℝ≥0, 0 < t → ∀ y : I,
    HasDerivAt (fun x => density t x y.val) 0 wall
  regular_jets : ∀ n : ℕ,
    ∃ J : C12JointFamilyOn
      (Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval isLower wall (W.cutoff n))
      (fun y : I => fun t x => density t.toNNReal (oneWallRegularArgument isLower wall x) y.val),
      (∀ y t, 0 < t → ∀ x ∈ Icc (W.lower n) (W.upper n),
        (J.jets y).time t x = a x * (J.jets y).hessian t x 1 1 + d x * (J.jets y).space t x 1) ∧
      (∀ y t, 0 < t → (J.jets y).space t wall 1 = 0)

section FromDual
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I isLower wall}
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a d I) (D : ScalarRegularEndpointLimits a d I wall)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a d I c k q₀.val = ⊤
      else scalarFellerLowerSigma a d I c k q₀.val = ⊤) ∨
    (if isLower then scalarFellerUpperN a d I c k q₀.val = ⊤
      else scalarFellerLowerN a d I c k q₀.val = ⊤))

local notation "K" => Y.realTimeKernel hNull R D L hb hρ hNoise
local notation "p" => Y.averagedDensity G hNull R D L hb hρ hNoise hc hk

include G hc hk q₀ u v huv hEnd in
/-- The literal D entry is the actual one-wall density of the dual,
including its positive-time wall-start row. -/
def oneWallReflectedDEntry : OneWallReflectedDEntry a d W K where
  density := fun t => p t u v
  law_eq := fun _ ht _ hx => Y.realTimeKernel_eq_withDensity_averagedDensity_insertWall
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd ht hx
  nonneg := fun _ ht _ hx _ hy => Y.averagedDensity_nonneg_insertWall
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd ht hx hy
  continuous := Y.averagedDensity_joint_continuousOn_insertWall
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd
  wall_derivative := fun _ ht y => Y.averagedDensity_start_hasDerivAt_zero_regularWall
    G R D hNull hc hk L hb hρ hNoise q₀ u v y huv ht
  regular_jets := Y.exists_averagedDensity_joint_regular_backward_jets
    G R D hNull hc hk L hb hρ hNoise q₀ hEnd u v huv

include G hc hk q₀ u v huv hEnd in
/-- Speed symmetry of the D entry on the interior is the symmetry of the
true half-time Riesz form. -/
theorem averagedDensity_speed_symmetry {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    p t u v x.val y.val * scalarSpeedDensity a d c k x.val =
      p t u v y.val x.val * scalarSpeedDensity a d c k y.val := by
  obtain ⟨q,hq,hCont⟩ := Y.exists_realTimeKernel_rieszRows G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd
  rw [Y.averagedDensity_eq_halfTimeRiesz G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd q hq hCont ht (mem_insert_of_mem wall x.property) y.property,
    Y.averagedDensity_eq_halfTimeRiesz G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd q hq hCont ht (mem_insert_of_mem wall y.property) x.property]
  have hSym : (inner ℂ (q (t/2) x.val) (q (t/2) y.val)).re =
      (inner ℂ (q (t/2) y.val) (q (t/2) x.val)).re := by
    simpa only [Complex.star_def,Complex.conj_re] using
      congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) (q (t/2) y.val) (q (t/2) x.val))
  rw [hSym]
  ring
end FromDual


end InterlacingDiffusions.Stochastic.ScalarStartLaw
