module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityTime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelActionBackward
import Mathlib.Tactic

/-! The unaveraged positive-time scalar density and its time derivative
solve the classical interior backward equation. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem scalarGenerator_eqOn_const_mul
    {a b g u : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (M : ℝ)
    (he : EqOn u (fun x => M*g x) I) :
    EqOn (scalarDiffusionGenerator a b u) (fun x => M*scalarDiffusionGenerator a b g x) I := by
  have hDeriv (x : ℝ) (hx : x ∈ I) : deriv u x = M*deriv g x := by
    have hLoc : ∀ᶠ y in 𝓝 x, y ∈ I := hI.mem_nhds hx
    have hEq : u =ᶠ[𝓝 x] (fun y => M*g y) := hLoc.mono he
    exact hEq.deriv_eq.trans (deriv_const_mul_field M)
  intro x hx
  have hLoc : ∀ᶠ y in 𝓝 x, y ∈ I := hI.mem_nhds hx
  have hE : deriv u =ᶠ[𝓝 x] (fun y => M*deriv g y) := hLoc.mono hDeriv
  have h2 : deriv (deriv u) x = M*deriv (deriv g) x :=
    hE.deriv_eq.trans (deriv_const_mul_field M)
  change a x*deriv (deriv u) x+b x*deriv u x =
    M*(a x*deriv (deriv g) x+b x*deriv g x)
  rw [h2,hDeriv x hx]
  ring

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

local notation "ν" => scalarSpeedMeasure a b I c k
local notation "H" => Lp ℂ 2 ν
local notation "S" => actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk
local notation "T" => (fun r : ℝ => S (Real.toNNReal r))
local notation "m" => scalarSpeedDensity a b c k
local notation "A" => actualKernelL2Action F R hNull hc hk
local notation "q" => actualKernelL2Riesz F R hNull hc hk
local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk

theorem actualLifetimeRegularDensityReal_eq_action_anchor {s : ℝ≥0} (hs : 0 < s)
    {t : ℝ} (hst : 2*(s : ℝ) ≤ t) (x y : I) :
    p t x.val y.val = m y.val * (A (t-(s : ℝ)) x.val (q s y)).re := by
  have hss : (s : ℝ) ≤ t-(s : ℝ) := by linarith
  rw [actualLifetimeRegularDensityReal_eq_anchor F R hNull hc hk hs hst x y,
    actualKernelL2Action_eq_fixed_anchor F R hNull hc hk hs hss,
    actualKernelL2Action, dite_eq_left x.property, Real.toNNReal_coe,
    show t-(s : ℝ)-(s : ℝ) = t-2*(s : ℝ) by ring]

theorem actualLifetimeRegularDensityReal_time_deriv_eq_action_anchor {s : ℝ≥0} (hs : 0 < s)
    {t : ℝ} (hst : 2*(s : ℝ) < t) (x y : I) :
    deriv (fun r => p r x.val y.val) t =
      m y.val * (A s x.val ((deriv T (t-2*(s : ℝ))) (q s y))).re := by
  rw [actualLifetimeRegularDensityReal_time_deriv_eq_anchor F R hNull hc hk hs hst x y,
    actualKernelL2Action,dite_eq_left x.property,Real.toNNReal_coe]

theorem actualLifetimeRegularDensityReal_second_time_deriv_eq_action_anchor
    {s : ℝ≥0} (hs : 0 < s) {t : ℝ} (hst : 2*(s : ℝ) < t) (x y : I) :
    deriv (fun v => deriv (fun r => p r x.val y.val) v) t =
      m y.val * (A s x.val ((deriv (deriv T) (t-2*(s : ℝ))) (q s y))).re := by
  rw [actualLifetimeRegularDensityReal_second_time_deriv_eq_anchor F R hNull hc hk hs hst x y,
    actualKernelL2Action,dite_eq_left x.property,Real.toNNReal_coe]

theorem actualLifetimeRegularDensityReal_backward (y : I) {t : ℝ} (ht : 0 < t) :
    let u (x : ℝ) := p t x y.val
    let w (x : ℝ) := deriv (fun r => p r x y.val) t
    ContDiffOn ℝ 2 u I ∧ EqOn (scalarDiffusionGenerator a b u) w I := by
  let s := (t/4).toNNReal
  have hs : 0 < s := Real.toNNReal_pos.mpr (by positivity)
  have hsR : (s : ℝ) = t/4 := Real.coe_toNNReal _ (by positivity)
  have hst : 2*(s : ℝ) < t := by rw [hsR]; linarith
  have hs' : (s : ℝ) < t-(s : ℝ) := by linarith
  let u (x : ℝ) := p t x y.val
  let g (x : ℝ) := (A (t-(s : ℝ)) x (q s y)).re
  have he : EqOn u (fun x => m y.val*g x) I := fun x hx =>
    actualLifetimeRegularDensityReal_eq_action_anchor F R hNull hc hk hs hst.le ⟨x,hx⟩ y
  have hP := actualKernelL2Action_backward F R hNull hc hk (q s y) (by linarith : 0 < t-(s : ℝ))
  refine ⟨(contDiffOn_const.mul hP.1).congr he,?_⟩
  intro x hx
  change scalarDiffusionGenerator a b u x = deriv (fun r => p r x y.val) t
  rw [scalarGenerator_eqOn_const_mul R.isOpen (m y.val) he hx]
  change m y.val*scalarDiffusionGenerator a b g x = _
  have hPG : scalarDiffusionGenerator a b g x =
      (deriv (fun r => A r x (q s y)) (t-(s : ℝ))).re := hP.2 hx
  rw [hPG,actualKernelL2Action_time_deriv_eq_fixed_anchor F R hNull hc hk hs hs',
    actualLifetimeRegularDensityReal_time_deriv_eq_action_anchor F R hNull hc hk hs hst ⟨x,hx⟩ y]
  rw [show t-(s : ℝ)-(s : ℝ) = t-2*(s : ℝ) by ring]

theorem actualKernelL2Action_deriv_eq_second_operator
    {s : ℝ≥0} (hs : 0 < s) {v : ℝ} (hv : 0 < v) (x : ℝ) (f : H) :
    deriv (fun w => A w x ((deriv T v) f)) (s : ℝ) =
      A s x ((deriv (deriv T) v) f) := by
  let r := s/2
  have hr : 0 < r := div_pos hs (by norm_num)
  have hrs : (r : ℝ) < (s : ℝ) := by
    dsimp [r]
    linarith only [NNReal.coe_pos.mpr hs]
  have hJ : deriv T ((s : ℝ)-(r : ℝ)) * deriv T v =
      T ((s : ℝ)-(r : ℝ))*deriv (deriv T) v := by
    rw [← actualLifetimeL2Operator_second_deriv_eq_prod F R (fun N _ hN => hNull N hN) hc hk
      (sub_pos.mpr hrs) hv,
      actualLifetimeL2Operator_second_deriv_add_left F R (fun N _ hN => hNull N hN) hc hk
      (sub_nonneg.mpr hrs.le) hv]
  rw [actualKernelL2Action_time_deriv_eq_fixed_anchor F R hNull hc hk hr hrs,
    actualKernelL2Action_eq_fixed_anchor F R hNull hc hk hr hrs.le]
  change A r x ((deriv T ((s : ℝ)-(r : ℝ)) * deriv T v) f) =
    A r x ((T ((s : ℝ)-(r : ℝ))*deriv (deriv T) v) f)
  rw [hJ]

theorem actualLifetimeRegularDensityReal_time_deriv_backward (y : I) {t : ℝ} (ht : 0 < t) :
    let u (x : ℝ) := deriv (fun r => p r x y.val) t
    let w (x : ℝ) := deriv (fun v => deriv (fun r => p r x y.val) v) t
    ContDiffOn ℝ 2 u I ∧ EqOn (scalarDiffusionGenerator a b u) w I := by
  let s := (t/4).toNNReal
  have hs : 0 < s := Real.toNNReal_pos.mpr (by positivity)
  have hsR : (s : ℝ) = t/4 := Real.coe_toNNReal _ (by positivity)
  have hst : 2*(s : ℝ) < t := by rw [hsR]; linarith
  let v := t-2*(s : ℝ)
  let f := q s y
  let u (x : ℝ) := deriv (fun r => p r x y.val) t
  let g (x : ℝ) := (A s x ((deriv T v) f)).re
  have he : EqOn u (fun x => m y.val*g x) I := fun x hx =>
    actualLifetimeRegularDensityReal_time_deriv_eq_action_anchor F R hNull hc hk hs hst ⟨x,hx⟩ y
  have hP := actualKernelL2Action_backward F R hNull hc hk ((deriv T v) f) (NNReal.coe_pos.mpr hs)
  refine ⟨(contDiffOn_const.mul hP.1).congr he,?_⟩
  intro x hx
  change scalarDiffusionGenerator a b u x = deriv (fun v => deriv (fun r => p r x y.val) v) t
  rw [scalarGenerator_eqOn_const_mul R.isOpen (m y.val) he hx]
  change m y.val*scalarDiffusionGenerator a b g x = _
  have hPG : scalarDiffusionGenerator a b g x =
      (deriv (fun r => A r x ((deriv T v) f)) (s : ℝ)).re := hP.2 hx
  rw [hPG,actualKernelL2Action_deriv_eq_second_operator F R hNull hc hk hs (sub_pos.mpr hst),
    actualLifetimeRegularDensityReal_second_time_deriv_eq_action_anchor F R hNull hc hk hs hst ⟨x,hx⟩ y]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
