module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityBackward
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelJointElliptic
public import InterlacingDiffusions.Analysis.ScalarScaleDerivativePDE
import Mathlib.Tactic

/-! The ordinary and differentiated backward rows of the actual killed
scalar transition density, including the scale-flux C entry. -/

@[expose] public section
noncomputable section
open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem continuousOn_reorder_density_parameters
    {I : Set ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    (hu : ∀ {z : ℝ × ℝ × ℝ}, 0 < z.1 → z.2.1 ∈ I → z.2.2 ∈ I →
      ContinuousAt (fun v : ℝ × ℝ × ℝ => u v.1 v.2.1 v.2.2) z) :
    ContinuousOn (fun v : (ℝ × ℝ) × ℝ => u v.1.1 v.2 v.1.2)
      ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) := by
  let e (v : (ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ := (v.1.1,v.2,v.1.2)
  have he : Continuous e :=
    (continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  intro v hv
  have h : ContinuousAt (fun w : (ℝ × ℝ) × ℝ => u w.1.1 w.2 w.1.2) v :=
    (hu (z := e v) hv.1.1 hv.2 hv.1.2).tendsto.comp (he.continuousAt (x := v)).tendsto
  exact h.continuousWithinAt

private theorem continuousOn_density_fixed_terminal
    {I : Set ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    (hu : ∀ {z : ℝ × ℝ × ℝ}, 0 < z.1 → z.2.1 ∈ I → z.2.2 ∈ I →
      ContinuousAt (fun v : ℝ × ℝ × ℝ => u v.1 v.2.1 v.2.2) z) (y : I) :
    ContinuousOn (fun v : ℝ × ℝ => u v.1 v.2 y.val) (Ioi (0 : ℝ) ×ˢ I) := by
  let e (v : ℝ × ℝ) : ℝ × ℝ × ℝ := (v.1,v.2,y.val)
  have he : Continuous e := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  intro v hv
  have h : ContinuousAt (fun w : ℝ × ℝ => u w.1 w.2 y.val) v :=
    (hu (z := e v) hv.1 hv.2 y.property).tendsto.comp (he.continuousAt (x := v)).tendsto
  exact h.continuousWithinAt

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk
local notation "pt" => (fun t x y : ℝ => deriv (fun r => p r x y) t)
local notation "ptt" => (fun t x y : ℝ => deriv (fun v => deriv (fun r => p r x y) v) t)

theorem actualLifetimeRegularDensityReal_joint_start_derivs :
    let U (v : ℝ × ℝ) (x : ℝ) := p v.1 x v.2
    let D := (Ioi (0 : ℝ) ×ˢ I) ×ˢ I
    ContinuousOn (fun v : (ℝ × ℝ) × ℝ => deriv (U v.1) v.2) D ∧
      ContinuousOn (fun v : (ℝ × ℝ) × ℝ => deriv (deriv (U v.1)) v.2) D := by
  let U (v : ℝ × ℝ) (x : ℝ) := p v.1 x v.2
  let W (v : ℝ × ℝ) (x : ℝ) := pt v.1 x v.2
  have hU : ContinuousOn (uncurry U) ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) :=
    continuousOn_reorder_density_parameters (u := p)
      (fun ht hx hy => actualLifetimeRegularDensityReal_continuousAt F R hNull hc hk ht hx hy)
  have hW : ContinuousOn (uncurry W) ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) :=
    continuousOn_reorder_density_parameters (u := pt)
      (fun ht hx hy => actualLifetimeRegularDensityReal_time_deriv_continuousAt F R hNull hc hk ht hx hy)
  exact continuousOn_spatial_derivatives_of_scalarGenerator_parameter R hc hk hU hW
    (fun v hv => (actualLifetimeRegularDensityReal_backward F R hNull hc hk ⟨v.2,hv.2⟩ hv.1).1)
    (fun v hv => (actualLifetimeRegularDensityReal_backward F R hNull hc hk ⟨v.2,hv.2⟩ hv.1).2)

theorem actualLifetimeRegularDensityReal_joint_time_deriv_start_derivs :
    let U (v : ℝ × ℝ) (x : ℝ) := pt v.1 x v.2
    let D := (Ioi (0 : ℝ) ×ˢ I) ×ˢ I
    ContinuousOn (fun v : (ℝ × ℝ) × ℝ => deriv (U v.1) v.2) D ∧
      ContinuousOn (fun v : (ℝ × ℝ) × ℝ => deriv (deriv (U v.1)) v.2) D := by
  let U (v : ℝ × ℝ) (x : ℝ) := pt v.1 x v.2
  let W (v : ℝ × ℝ) (x : ℝ) := ptt v.1 x v.2
  have hU : ContinuousOn (uncurry U) ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) :=
    continuousOn_reorder_density_parameters (u := pt)
      (fun ht hx hy => actualLifetimeRegularDensityReal_time_deriv_continuousAt F R hNull hc hk ht hx hy)
  have hW : ContinuousOn (uncurry W) ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) :=
    continuousOn_reorder_density_parameters (u := ptt)
      (fun ht hx hy => actualLifetimeRegularDensityReal_second_time_deriv_continuousAt F R hNull hc hk ht hx hy)
  exact continuousOn_spatial_derivatives_of_scalarGenerator_parameter R hc hk hU hW
    (fun v hv => (actualLifetimeRegularDensityReal_time_deriv_backward F R hNull hc hk ⟨v.2,hv.2⟩ hv.1).1)
    (fun v hv => (actualLifetimeRegularDensityReal_time_deriv_backward F R hNull hc hk ⟨v.2,hv.2⟩ hv.1).2)

theorem actualLifetimeRegularDensityReal_hasDerivAt_time {t : ℝ} (ht : 0 < t) (x y : I) :
    HasDerivAt (fun r => p r x.val y.val) (pt t x.val y.val) t := by
  let s := (t/4).toNNReal
  have hs : 0 < s := Real.toNNReal_pos.mpr (by positivity)
  have hsR : (s : ℝ) = t/4 := Real.coe_toNNReal _ (by positivity)
  have hst : 2*(s : ℝ) < t := by rw [hsR]; linarith
  exact (actualLifetimeRegularDensityReal_hasDerivAt_anchor F R hNull hc hk hs hst x y).differentiableAt.hasDerivAt

theorem exists_actualLifetimeRegularDensityReal_backward_jets (y : I) :
    ∃ J : Analysis.C12JetsOn (Ioi (0 : ℝ) ×ˢ I) (fun t x => p t x y.val),
      J.time = (fun t x => pt t x y.val) ∧ ∀ t > 0, ∀ x ∈ I,
        J.time t x = a x*J.hessian t x 1 1+b x*J.space t x 1 := by
  have hU := continuousOn_density_fixed_terminal (u := p)
    (fun ht hx hy => actualLifetimeRegularDensityReal_continuousAt F R hNull hc hk ht hx hy) y
  have hW := continuousOn_density_fixed_terminal (u := pt)
    (fun ht hx hy => actualLifetimeRegularDensityReal_time_deriv_continuousAt F R hNull hc hk ht hx hy) y
  exact exists_scalar_backward_jets_of_scalarGenerator R hc hk hU hW
    (fun t ht x hx => actualLifetimeRegularDensityReal_hasDerivAt_time F R hNull hc hk ht ⟨x,hx⟩ y)
    (fun _ ht => (actualLifetimeRegularDensityReal_backward F R hNull hc hk y ht).1)
    (fun _ ht => (actualLifetimeRegularDensityReal_backward F R hNull hc hk y ht).2)

theorem exists_actualLifetimeRegularDensityReal_CEntry_jets (y : I) :
    ∃ J : Analysis.C12JetsOn (Ioi (0 : ℝ) ×ˢ I)
        (scalarBlockCEntry a b c k (fun t x => p t x y.val)),
      ∀ t > 0, ∀ x ∈ I,
        J.time t x = a x*J.hessian t x 1 1+(deriv a x-b x)*J.space t x 1 := by
  obtain ⟨J,hTime,hPDE⟩ := exists_actualLifetimeRegularDensityReal_backward_jets F R hNull hc hk y
  let w (t x : ℝ) := deriv (fun r => pt t r y.val) x
  have hw : ContinuousOn (uncurry w) (Ioi (0 : ℝ) ×ˢ I) := by
    let e (v : ℝ × ℝ) : (ℝ × ℝ) × ℝ := ((v.1,y.val),v.2)
    have he : Continuous e := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
    exact (actualLifetimeRegularDensityReal_joint_time_deriv_start_derivs F R hNull hc hk).1.comp
      he.continuousOn (fun v hv => ⟨⟨hv.1,y.property⟩,hv.2⟩)
  have hDeriv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (J.time t) (w t x) x := by
    rw [hTime]
    exact (((actualLifetimeRegularDensityReal_time_deriv_backward F R hNull hc hk y ht).1.contDiffAt
      (R.isOpen.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  exact R.exists_scalarBlockCEntry_jets isOpen_Ioi ordConnected_Ioi hc hk J hPDE hDeriv hw

end InterlacingDiffusions.Stochastic.ScalarStartLaw
