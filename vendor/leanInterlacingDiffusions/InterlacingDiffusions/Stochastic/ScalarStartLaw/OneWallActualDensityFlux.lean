module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityCDF

/-! Starting derivatives of the original one-wall density and the exact
C entry of its block determinant follow from integrated mixed FTC. -/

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
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E' hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
      else scalarFellerLowerSigma a b I c k q = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))

local notation "m" => scalarSpeedDensity a b c k
local notation "ν" => scalarSpeedMeasure a b I c k
local notation "κ" => F.realTimeKernel hNull R D L hb hρ hnoise
local notation "H" => relativeDensity G hNull R hc hk
local notation "p" => F.averagedDensity G hNull R D L hb hρ hnoise hc hk

local notation "hkDual" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkDual
local notation "mhat" => scalarScaleDensity a b c k

include hq hEnd in
theorem averagedDensity_start_deriv {t : ℝ≥0} (ht : 0 < t) (u v x y : I)
    (huv : u.val < v.val) :
    HasDerivAt (fun z => p t u v z y.val)
      (-deriv (fun z => phat t z x.val) y.val) x.val := by
  have hStart (r : ℝ) (hr : r ∈ I) (s : ℝ) (hs : s ∈ I) :
      HasDerivAt (fun z => F.absorbedRealCDF t z s) (-phat t s r) r :=
    F.absorbedRealCDF_start_deriv G hNull R D L hb hρ hnoise hc hk hq hEnd ht ⟨r,hr⟩ ⟨s,hs⟩
  have hTerminal (r : ℝ) (hr : r ∈ I) (s : ℝ) (hs : s ∈ I) :
      HasDerivAt (F.absorbedRealCDF t r) (p t u v r s) s :=
    F.absorbedRealCDF_terminal_deriv G hNull R D L hb hρ hnoise hc hk hq hEnd ht u v ⟨r,hr⟩ ⟨s,hs⟩ huv
  have hDer (r : ℝ) (hr : r ∈ I) (s : ℝ) (hs : s ∈ I) :
      HasDerivAt (fun z => -phat t z r) (-deriv (fun z => phat t z r) s) s :=
    (actualLifetimeRegularDensity_differentiableAt_start G R.dual hNull hc hkDual ht hs ⟨r,hr⟩).hasDerivAt.neg
  have hCont : ContinuousOn (fun w : ℝ × ℝ => -phat t w.2 w.1) (I ×ˢ I) :=
    ((actualLifetimeRegularDensity_continuousOn_pair G R.dual hNull hc hkDual ht).neg).comp
      continuous_swap.continuousOn (fun _ hw => ⟨hw.2,hw.1⟩)
  have hDerC : ContinuousOn (fun w : ℝ × ℝ => -deriv (fun z => phat t z w.1) w.2) (I ×ˢ I) :=
    ((actualLifetimeRegularDensity_start_deriv_continuousOn_pair G R.dual hNull hc hkDual ht).neg).comp
      continuous_swap.continuousOn (fun _ hw => ⟨hw.2,hw.1⟩)
  exact Analysis.hasDerivAt_time_of_space_derivative R.isOpen R.ordConnected R.isOpen
    hStart hTerminal hDer hCont hDerC x.property y.property

include hq hEnd in
theorem averagedDensity_start_deriv_continuousOn_pair {t : ℝ≥0} (ht : 0 < t)
    (u v : I) (huv : u.val < v.val) :
    ContinuousOn (fun w : ℝ × ℝ => deriv (fun z => p t u v z w.2) w.1) (I ×ˢ I) := by
  refine (((actualLifetimeRegularDensity_start_deriv_continuousOn_pair G R.dual hNull hc hkDual ht).neg).comp
    continuous_swap.continuousOn (fun _ hw => ⟨hw.2,hw.1⟩)).congr ?_
  intro w hw
  exact (F.averagedDensity_start_deriv G hNull R D L hb hρ hnoise hc hk hq hEnd ht u v
    ⟨w.1,hw.1⟩ ⟨w.2,hw.2⟩ huv).deriv

include hq hEnd in
theorem diffusionTerminalPrimitive_hasDerivAt {t : ℝ≥0} (ht : 0 < t)
    (u v x y : I) (huv : u.val < v.val) :
    HasDerivAt (diffusionTerminalPrimitive (F.absorbedRealCDF t) mhat x.val)
      (diffusionTerminalC (p t u v) mhat x.val y.val) y.val := by
  have hd := ((actualLifetimeRegularDensity_differentiableAt_start G R.dual hNull hc hkDual
    ht y.property x).hasDerivAt.div_const (mhat x.val)).congr_of_eventuallyEq
    (f₁ := diffusionTerminalPrimitive (F.absorbedRealCDF t) mhat x.val)
    (by filter_upwards [R.isOpen.mem_nhds y.property] with z hz using
      F.diffusionTerminalPrimitive_eq G hNull R D L hb hρ hnoise hc hk hq hEnd ht x ⟨z,hz⟩)
  apply hd.congr_deriv
  rw [diffusionTerminalC,(F.averagedDensity_start_deriv G hNull R D L hb hρ hnoise hc hk hq hEnd
    ht u v x y huv).deriv]
  ring

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
