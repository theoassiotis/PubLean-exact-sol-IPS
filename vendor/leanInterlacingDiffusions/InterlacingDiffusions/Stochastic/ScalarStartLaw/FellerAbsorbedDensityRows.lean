module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerNonregularSiegmund
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.AbsorbedTailDerivative
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityJets
public import InterlacingDiffusions.Analysis.ScalarCDFMixedFlux
import Mathlib.Tactic

/-! Interior scalar inputs for the literal source block when the
primal and dual are realized by their actual full absorbed laws. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "kd" => (1/(a c*k))
local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "mhat" => scalarScaleDensity a b c k

theorem actualLifetimeRegularDensity_continuousOn_pair {t : ℝ≥0} (ht : 0 < t) :
    ContinuousOn (uncurry (p t)) (I ×ˢ I) := by
  let e (z : ℝ × ℝ) : ℝ × ℝ × ℝ := (t,z.1,z.2)
  have he : Continuous e := continuous_const.prodMk continuous_id
  intro z hz
  have h : ContinuousAt (fun w : ℝ × ℝ => p t w.1 w.2) z := by
    have h' := (actualLifetimeRegularDensityReal_continuousAt F R hNull hc hk
      (z := e z) (NNReal.coe_pos.mpr ht) hz.1 hz.2).tendsto.comp
      (he.continuousAt (x := z)).tendsto
    simpa only [ContinuousAt,Function.comp_def,e,actualLifetimeRegularDensityReal,Real.toNNReal_coe]
      using h'
  exact h.continuousWithinAt

theorem actualLifetimeRegularDensity_continuousOn_terminal {t : ℝ≥0} (ht : 0 < t) (x : I) :
    ContinuousOn (p t x.val) I :=
  (actualLifetimeRegularDensity_continuousOn_pair F R hNull hc hk ht).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨x.property,hy⟩)

theorem actualLifetimeRegularDensity_differentiableAt_start {t : ℝ≥0} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ I) (y : I) :
    DifferentiableAt ℝ (fun r => p t r y.val) x := by
  have h := (actualLifetimeRegularDensityReal_backward F R hNull hc hk y (NNReal.coe_pos.mpr ht)).1
  simpa only [actualLifetimeRegularDensityReal,Real.toNNReal_coe] using
    ((h.contDiffAt (R.isOpen.mem_nhds hx)).differentiableAt (by norm_num))

theorem actualLifetimeRegularDensity_start_deriv_continuousOn_pair {t : ℝ≥0} (ht : 0 < t) :
    ContinuousOn (fun z : ℝ × ℝ => deriv (fun r => p t r z.2) z.1) (I ×ˢ I) := by
  let e (z : ℝ × ℝ) : (ℝ × ℝ) × ℝ := ((t,z.2),z.1)
  have he : Continuous e := (continuous_const.prodMk continuous_snd).prodMk continuous_fst
  have h := (actualLifetimeRegularDensityReal_joint_start_derivs F R hNull hc hk).1.comp
    he.continuousOn (fun z (hz : z ∈ I ×ˢ I) => show e z ∈ (Ioi (0 : ℝ) ×ˢ I) ×ˢ I from
      ⟨⟨NNReal.coe_pos.mpr ht,hz.2⟩,hz.1⟩)
  simpa only [e,Function.comp_def,actualLifetimeRegularDensityReal,Real.toNNReal_coe] using h

theorem actual_dual_density_source_speed_symmetry {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    phat t x.val y.val*mhat x.val = phat t y.val x.val*mhat y.val := by
  have h := (actualLifetimeRegularDensity_properties G R.dual hNull hc
    (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) ht).2.2.2 x y
  rw [R.dual_speedDensity hc x.property hk,R.dual_speedDensity hc y.property hk] at h
  simpa only [mul_comm] using h

theorem actual_absorbedCDF_terminal_deriv {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    HasDerivAt (F.absorbedRealCDF t x.val) (p t x.val y.val) y.val := by
  have hP := actualLifetimeRegularDensity_properties F R hNull hc hk ht
  exact F.hasDerivAt_absorbedRealCDF_terminal R (fun N _ hN => hNull N hN) x t _ (hP.1 x).2
    (actualLifetimeRegularDensity_continuousOn_terminal F R hNull hc hk ht x)
    (fun z _ => hP.2.1 x z) y.property

variable {v : ℝ} (hv : v ∈ I)
  (hL : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
  (hU : scalarFellerUpperSigma a b I c k v = ⊤ ∨ scalarFellerUpperN a b I c k v = ⊤)

include hv hL hU in
/-- The source derivative of the full CDF retains both actual endpoint
atoms through the EReal dual tail identity. -/
theorem actual_absorbedCDF_start_deriv_of_nonregular {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    HasDerivAt (fun r => F.absorbedRealCDF t r y.val) (-phat t y.val x.val) x.val := by
  have hk' : 0 < kd := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hPhat := actualLifetimeRegularDensity_properties G R.dual hNull hc hk' ht
  apply G.hasDerivAt_of_eqOn_absorbedLaw_Ici R.dual (fun N _ hN => hNull N hN) y ht _
    (hPhat.1 y).2 (actualLifetimeRegularDensity_continuousOn_terminal G R.dual hNull hc hk' ht y)
    (fun z _ => hPhat.2.1 y z) _ x.property
  intro z hz
  change F.absorbedRealCDF t z y.val = ((G.interior y).absorbedLaw t).real (Ici (z : EReal))
  rw [F.absorbedRealCDF_apply hz]
  exact lifetime_absorbed_siegmund_of_nonregular_feller_ends F G R hc (fun N _ hN => hNull N hN)
    hk hv hL hU ⟨z,hz⟩ y t

include hv hL hU in
theorem actual_diffusionTerminalPrimitive_eq_of_nonregular {t : ℝ≥0} (ht : 0 < t)
    (y z : I) :
    diffusionTerminalPrimitive (F.absorbedRealCDF t) mhat y.val z.val =
      phat t z.val y.val / mhat y.val := by
  rw [diffusionTerminalPrimitive,
    (actual_absorbedCDF_start_deriv_of_nonregular F G R hNull hc hk hv hL hU ht y z).deriv]
  ring

include G hv hL hU in
theorem actual_diffusionTerminalPrimitive_hasDerivAt_of_nonregular {t : ℝ≥0} (ht : 0 < t)
    (y z : I) :
    HasDerivAt (diffusionTerminalPrimitive (F.absorbedRealCDF t) mhat y.val)
      (diffusionTerminalC (p t) mhat y.val z.val) z.val := by
  have hdp (u : ℝ) (hu : u ∈ I) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (fun r => p t r u) (deriv (fun r => p t r u) x) x :=
    (actualLifetimeRegularDensity_differentiableAt_start F R hNull hc hk ht hx ⟨u,hu⟩).hasDerivAt
  have hD := hasDerivAt_reversed_dual_of_cumulative R.isOpen R.ordConnected R.isOpen
    (F.absorbedRealCDF t) (p t) (phat t) (fun x u => deriv (fun r => p t r u) x)
    (fun u hu x hx => actual_absorbedCDF_terminal_deriv F R hNull hc hk ht ⟨x,hx⟩ ⟨u,hu⟩)
    (fun u hu x hx => actual_absorbedCDF_start_deriv_of_nonregular F G R hNull hc hk hv hL hU ht ⟨x,hx⟩ ⟨u,hu⟩)
    hdp (actualLifetimeRegularDensity_continuousOn_pair F R hNull hc hk ht)
    (actualLifetimeRegularDensity_start_deriv_continuousOn_pair F R hNull hc hk ht)
    z.property y.property
  have h := hD.div_const (mhat y.val)
  have he : -deriv (fun r => p t r z.val) y.val / mhat y.val =
      diffusionTerminalC (p t) mhat y.val z.val := by unfold diffusionTerminalC; ring
  rw [he] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [R.isOpen.mem_nhds z.property] with u hu
  exact actual_diffusionTerminalPrimitive_eq_of_nonregular F G R hNull hc hk hv hL hU ht y ⟨u,hu⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
