module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarHigherTimeBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarJointSmooth
public import InterlacingDiffusions.Analysis.EdgeHigherGeneratorBounds
import Mathlib.Tactic

/-! Classical backward generator chains for the actual time derivatives.
These identities retain the original actual speed-L² semigroup. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace ContDiff
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open Analysis

private theorem edgeHigher_generator_eqOn_const_mul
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
    (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "H" => Lp ℂ 2 (scalarSpeedMeasure a b I c k)
local notation "T" => (fun r : ℝ => actualLifetimeL2Operator F R
  (fun N _ hN => hNull N hN) hc hk (Real.toNNReal r))
local notation "q" => actualKernelL2Riesz F R hNull hc hk
local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk
local notation "m" => scalarSpeedDensity a b c k

local notation "A" => actualKernelL2Action F R hNull hc hk

/-- Every actual finite time jet is classical in the source coordinate and
its original scalar generator is the next actual time jet. -/
theorem actualLifetimeRegularDensityReal_timeJet_backward
    (n : ℕ) (y : I) {t : ℝ} (ht : 0<t) :
    let U (j : ℕ) (x : ℝ) := iteratedDeriv j (fun r => p r x y.val) t
    ContDiffOn ℝ 2 (U n) I ∧ EqOn (scalarDiffusionGenerator a b (U n)) (U (n+1)) I := by
  let s := (t/4).toNNReal
  have hs : 0<s := Real.toNNReal_pos.mpr (by positivity)
  have hsR : (s:ℝ)=t/4 := Real.coe_toNNReal _ (by positivity)
  have hst : 2*(s:ℝ)<t := by rw [hsR]; linarith
  let v := t-2*(s:ℝ)
  have hv : 0<v := sub_pos.mpr hst
  let U (j : ℕ) (x : ℝ) := iteratedDeriv j (fun r => p r x y.val) t
  let V (j : ℕ) (x : ℝ) := (A s x (iteratedDeriv j T v (q s y))).re
  have he (j : ℕ) : EqOn (U j) (fun x => m y.val*V j x) I := by
    intro x hx
    have hh := actualLifetimeRegularDensityReal_iteratedDeriv_eq_anchor F R hNull hc hk j hs hst ⟨x,hx⟩ y
    simpa only [U,V,actualKernelL2Action,dite_eq_left hx,Real.toNNReal_coe,v] using hh
  have hP (j : ℕ) := actualKernelL2Action_backward F R hNull hc hk
    (iteratedDeriv j T v (q s y)) (NNReal.coe_pos.mpr hs)
  refine ⟨(contDiffOn_const.mul (hP n).1).congr (he n),?_⟩
  intro x hx
  rw [edgeHigher_generator_eqOn_const_mul R.isOpen (m y.val) (he n) hx]
  have hj := (hP n).2 hx
  dsimp only at hj
  rw [actualKernelL2Action_deriv_iterated_operator F R hNull hc hk hs hv n x (q s y)] at hj
  exact (congrArg (fun z => m y.val*z) hj).trans (he (n+1) hx).symm

/-- Smooth scalar coefficients give spatial smoothness of all actual time
jets; it is derived from the actual classical generator chain. -/
theorem actualLifetimeRegularDensityReal_timeJet_contDiffOn_start
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I)
    (n : ℕ) (y : I) {t : ℝ} (ht : 0<t) :
    ContDiffOn ℝ ∞ (fun x => iteratedDeriv n (fun r => p r x y.val) t) I := by
  apply contDiffOn_of_vectorGenerator_chain R.isOpen ha hb
    (fun z hz => (R.positive z hz).ne')
    (fun j x => iteratedDeriv j (fun r => p r x y.val) t)
    (fun j => (actualLifetimeRegularDensityReal_timeJet_backward F R hNull hc hk j y ht).1)
    _ n
  intro j z hz
  simpa only [smul_eq_mul,scalarDiffusionGenerator] using
    (actualLifetimeRegularDensityReal_timeJet_backward F R hNull hc hk j y ht).2 hz

end InterlacingDiffusions.Stochastic.ScalarStartLaw
