module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityJointContinuity

/-! The starting derivative of the actual one-wall density and the C
entry are jointly continuous on positive time and interior starts and targets. -/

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

local notation "Pos" => Ioi (0 : ℝ)
local notation "phatR" => actualLifetimeRegularDensityReal G R.dual hNull hc hkDual

include hq hEnd in
theorem averagedDensity_start_deriv_joint_continuousOn (u v : I) (huv : u.val < v.val) :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => deriv (fun z => p w.1.toNNReal u v z w.2.2) w.2.1)
      (Pos ×ˢ (I ×ˢ I)) := by
  let e (w : ℝ × ℝ × ℝ) := ((w.1,w.2.1),w.2.2)
  have he : Continuous e := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  let g (w : (ℝ × ℝ) × ℝ) := -deriv (fun z => phatR w.1.1 z w.1.2) w.2
  have hg : ContinuousOn g ((Pos ×ˢ I) ×ˢ I) :=
    (actualLifetimeRegularDensityReal_joint_start_derivs G R.dual hNull hc hkDual).1.neg
  have hMap : MapsTo e (Pos ×ˢ (I ×ˢ I)) ((Pos ×ˢ I) ×ˢ I) :=
    fun w hw => ⟨⟨hw.1,hw.2.1⟩,hw.2.2⟩
  refine (hg.comp he.continuousOn hMap).congr (fun w hw => ?_)
  exact (F.averagedDensity_start_deriv G hNull R D L hb hρ hnoise hc hk hq hEnd
    (Real.toNNReal_pos.mpr hw.1) u v ⟨w.2.1,hw.2.1⟩ ⟨w.2.2,hw.2.2⟩ huv).deriv

include hq hEnd in
theorem diffusionTerminalC_joint_continuousOn (u v : I) (huv : u.val < v.val) :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => diffusionTerminalC (p w.1.toNNReal u v) mhat w.2.1 w.2.2)
      (Pos ×ˢ (I ×ˢ I)) := by
  have hm : ContinuousOn (fun w : ℝ × ℝ × ℝ => mhat w.2.1) (Pos ×ˢ (I ×ˢ I)) :=
    (R.scaleDensity_continuousOn hc k).comp continuous_snd.fst.continuousOn (fun _ hw => hw.2.1)
  have hD := F.averagedDensity_start_deriv_joint_continuousOn G hNull R D L hb hρ hnoise hc hk hq hEnd u v huv
  have hInv := hm.inv₀ (fun w _ => (scalarScaleDensity_pos a b c hk w.2.1).ne')
  exact hInv.neg.mul hD

include hq hEnd in
/-- Two positive-speed interior averaging intervals produce the same density. -/
theorem averagedDensity_eq_of_anchor {t : ℝ≥0} (ht : 0 < t)
    (u v u' v' x y : I) (huv : u.val < v.val) (huv' : u'.val < v'.val) :
    p t u v x.val y.val = p t u' v' x.val y.val := by
  have h := F.absorbedRealCDF_terminal_deriv G hNull R D L hb hρ hnoise hc hk hq hEnd ht u v x y huv
  have h' := F.absorbedRealCDF_terminal_deriv G hNull R D L hb hρ hnoise hc hk hq hEnd ht u' v' x y huv'
  exact h.unique h'

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
