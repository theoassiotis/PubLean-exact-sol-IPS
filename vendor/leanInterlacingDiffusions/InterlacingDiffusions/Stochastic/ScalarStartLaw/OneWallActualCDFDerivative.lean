module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallFellerSiegmund
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedDensityRows

/-! The full CDF of the actual one-regular-wall reflecting primal law
differentiates in its interior starting position. The derivative is the
canonical density of the actual absorbed dual row. -/

@[expose] public section
noncomputable section
open Classical Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall} {E' : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)

/-- The genuine continued/absorbed physical CDF, retaining the possible
opposite-end atom and extending by zero outside the half-closed state space. -/
def absorbedRealCDF (t : ℝ≥0) (x y : ℝ) : ℝ :=
  if hx : x ∈ insert wall I then ((F.actual ⟨x,hx⟩).absorbedLaw t).real (Iic (y : EReal)) else 0

theorem absorbedRealCDF_apply {x : ℝ} (hx : x ∈ insert wall I) (t : ℝ≥0) (y : ℝ) :
    F.absorbedRealCDF t x y = ((F.actual ⟨x,hx⟩).absorbedLaw t).real (Iic (y : EReal)) := by
  rw [absorbedRealCDF,dite_eq_left hx]

variable (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E' hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
      else scalarFellerLowerSigma a b I c k q = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))

local notation "kDual" => (1/(a c*k))
local notation "hkDual" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkDual

include hNull R D L hb hρ hnoise hc hk hq hEnd in
theorem dual_absorbedTail_eq_CDF (t : ℝ≥0) (x y : I) :
    F.absorbedRealCDF t x.val y.val = ((G.interior y).absorbedLaw t).real (Ici (x.val : EReal)) := by
  rw [F.absorbedRealCDF_apply (Or.inr x.property)]
  exact regularReflecting_absorbed_siegmund_of_opposite_nonregular (F.actual _) (G.interior y)
    R D L hb hρ hnoise (fun N _ hN => hNull N hN) hc hk hq hEnd x.property y.property t

include D L hb hρ hnoise hq hEnd in
theorem absorbedRealCDF_start_deriv {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    HasDerivAt (fun r => F.absorbedRealCDF t r y.val) (-phat t y.val x.val) x.val := by
  have hPhat := actualLifetimeRegularDensity_properties G R.dual hNull hc hkDual ht
  apply G.hasDerivAt_of_eqOn_absorbedLaw_Ici R.dual (fun N _ hN => hNull N hN) y ht _
    (hPhat.1 y).2 (actualLifetimeRegularDensity_continuousOn_terminal G R.dual hNull hc hkDual ht y)
    (fun z _ => hPhat.2.1 y z) _ x.property
  intro z hz
  exact F.dual_absorbedTail_eq_CDF G hNull R D L hb hρ hnoise hc hk hq hEnd t ⟨z,hz⟩ y

include D L hb hρ hnoise hq hEnd in
theorem diffusionTerminalPrimitive_eq {t : ℝ≥0} (ht : 0 < t) (y z : I) :
    diffusionTerminalPrimitive (F.absorbedRealCDF t) (scalarScaleDensity a b c k) y.val z.val =
      phat t z.val y.val / scalarScaleDensity a b c k y.val := by
  rw [diffusionTerminalPrimitive,
    (F.absorbedRealCDF_start_deriv G hNull R D L hb hρ hnoise hc hk hq hEnd ht y z).deriv]
  ring

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
