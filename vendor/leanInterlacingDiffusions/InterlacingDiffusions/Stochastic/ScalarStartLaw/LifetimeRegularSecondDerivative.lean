module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityBackward
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelDerivativeBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelRieszBounds
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Local polynomial bounds for the second derivative of the actual
backward action via the generator identity, local Riesz bounds, and the
positive-time operator derivative. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory InnerProductSpace
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem abs_deriv_deriv_le_of_generator
    {a b u : ℝ → ℝ} {x α B V W w : ℝ}
    (hα : 0 < α) (ha : α ≤ a x) (hB : 0 ≤ B) (hb : |b x| ≤ B)
    (hV : |deriv u x| ≤ V) (hW : |w| ≤ W)
    (hEq : scalarDiffusionGenerator a b u x = w) :
    |deriv (deriv u) x| ≤ (W+B*V)/α := by
  have ha' : 0 ≤ a x := hα.le.trans ha
  have hL : a x * deriv (deriv u) x = w-b x * deriv u x := by
    unfold scalarDiffusionGenerator at hEq
    linarith only [hEq]
  apply (le_div_iff₀ hα).mpr
  calc
    |deriv (deriv u) x| *α ≤ |deriv (deriv u) x| *a x :=
      mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    _ = |w-b x*deriv u x| := by rw [← hL,abs_mul,abs_of_nonneg ha',mul_comm]
    _ ≤ |w|+|b x| *|deriv u x| := by rw [← abs_mul]; exact abs_sub _ _
    _ ≤ W+B*V := add_le_add hW (mul_le_mul hb hV (abs_nonneg _) hB)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "ν" => scalarSpeedMeasure a b I c k
local notation "H" => Lp ℂ 2 ν
local notation "A" => actualKernelL2Action F R hNull hc hk
local notation "Q" => actualKernelL2Riesz F R hNull hc hk
local notation "S" => actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk
local notation "T" => (fun r : ℝ => S (Real.toNNReal r))
local notation "p" => actualLifetimeRegularDensity F R hNull hc hk

/-- Graph-norm evaluation gives order `t⁻¹` for the first spatial derivative.
The backward generator and a fixed half-time split then give order `t⁻²`
for its second spatial derivative, for the real part of every actual
speed-L² evolution. -/
theorem actualKernelL2Action_startDerivs_le_of_riesz
    {l v w r C : ℝ} (hlv : l < v) (hvw : v ≤ w) (hwr : w < r)
    (hJ : Icc l r ⊆ I) (hC : 0 ≤ C)
    (hNorm : ∀ t : ℝ≥0, 0 < t → t ≤ 1 → ∀ x : I, x.val ∈ Icc l r →
      ‖Q t x‖ ≤ C/(t:ℝ))
    (hLip : ∀ t : ℝ≥0, 0 < t → t ≤ 1 → ∀ (x y : I), x.val ∈ Icc l r → y.val ∈ Icc l r →
      ‖Q t y-Q t x‖ ≤ (C/(t:ℝ))*|y.val-x.val|)
    : ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ f : H, ∀ x ∈ Icc v w,
      |deriv (fun z => (A t z f).re) x| ≤ (C/t)*‖f‖ ∧
      |deriv (deriv (fun z => (A t z f).re)) x| ≤ (M/t^2)*‖f‖ := by
  have hIn : Icc v w ⊆ Icc l r := Icc_subset_Icc hlv.le hwr.le
  obtain ⟨z,hz,hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hvw)
    (R.diffusion.continuousOn.mono (hIn.trans hJ))
  obtain ⟨B₀,hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (R.drift.mono (hIn.trans hJ))
  let B₁ := max 0 B₀
  have hB₁ : 0 ≤ B₁ := le_max_left _ _
  let α := a z
  have hα : 0 < α := R.positive z (hJ (hIn hz))
  refine ⟨(4*C+B₁*C)/α,div_nonneg (add_nonneg (by positivity) (mul_nonneg hB₁ hC)) hα.le,?_⟩
  intro t ht ht₁ f x hx
  let u (y : ℝ) := (A t y f).re
  let w (y : ℝ) := (deriv (fun s => A s y f) t).re
  have hn {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₁' : t₀ ≤ 1) (g : H) (y : ℝ) (hy : y ∈ Icc l r) :
      |(A t₀ y g).re| ≤ (C/t₀)*‖g‖ := by
    have hyI := hJ hy
    let Y : I := ⟨y,hyI⟩
    have hT₀ := Real.toNNReal_pos.mpr ht₀
    have hT₁ : t₀.toNNReal ≤ 1 := (Real.toNNReal_le_iff_le_coe).mpr (by simpa using ht₁')
    have hQ := hNorm t₀.toNNReal hT₀ hT₁ Y hy
    have hRep : A t₀ y g = inner ℂ (Q t₀.toNNReal Y) g := by
      rw [actualKernelL2Action,dite_eq_left hyI]
    rw [hRep]
    have hQ' : ‖Q t₀.toNNReal Y‖ ≤ C/t₀ := by
      simpa only [Real.coe_toNNReal _ ht₀.le] using hQ
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hQ' (norm_nonneg _)))
  let L : ℝ≥0 := ⟨(C/t)*‖f‖,by positivity⟩
  have hLipU : LipschitzOnWith L u (Icc l r) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro y hy y' hy'
    have hY := hJ hy
    have hY' := hJ hy'
    have hT := Real.toNNReal_pos.mpr ht
    have hT₁ : t.toNNReal ≤ 1 := (Real.toNNReal_le_iff_le_coe).mpr (by simpa using ht₁)
    have hP := hLip t.toNNReal hT hT₁ ⟨y',hY'⟩ ⟨y,hY⟩ hy' hy
    change ‖Q t.toNNReal ⟨y,hY⟩-Q t.toNNReal ⟨y',hY'⟩‖ ≤
      (C/(t.toNNReal:ℝ))*|y-y'| at hP
    rw [Real.coe_toNNReal _ ht.le] at hP
    rw [Real.dist_eq,Real.dist_eq]
    change |(A t y f).re-(A t y' f).re| ≤ (C/t)*‖f‖*|y-y'|
    rw [← Complex.sub_re,actualKernelL2Action,dite_eq_left hY,
      actualKernelL2Action,dite_eq_left hY', ← inner_sub_left]
    calc
      _ ≤ ‖Q t.toNNReal ⟨y,hY⟩-Q t.toNNReal ⟨y',hY'⟩‖*‖f‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ((C/t)*|y-y'|)*‖f‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
      _ = (C/t)*‖f‖*|y-y'| := by ring
  have hD₁ : |deriv u x| ≤ (C/t)*‖f‖ := by
    have hxN : Icc l r ∈ 𝓝 x := Icc_mem_nhds (hlv.trans_le hx.1) (hx.2.trans_lt hwr)
    have h := norm_deriv_le_of_lipschitzOn hxN hLipU
    change ‖deriv u x‖ ≤ (C/t)*‖f‖ at h
    simpa only [Real.norm_eq_abs] using h
  have hD₁' : |deriv u x| ≤ (C/t^2)*‖f‖ := by
    have ht_sq : t^2 ≤ t := by
      rw [pow_two]
      exact mul_le_of_le_one_right ht.le ht₁
    exact hD₁.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hC (pow_pos ht 2) ht_sq) (norm_nonneg _))
  let s : ℝ≥0 := (t/2).toNNReal
  have hts : 0 < t/2 := half_pos ht
  have hsc : (s:ℝ) = t/2 := Real.coe_toNNReal _ hts.le
  have hs : 0 < s := Real.toNNReal_pos.mpr hts
  have hst : (s:ℝ) < t := by rw [hsc]; exact half_lt_self ht
  have hs₁ : (s:ℝ) ≤ 1 := hst.le.trans ht₁
  have heqtime : t-(s:ℝ) = t/2 := by rw [hsc]; ring
  have hW : |w x| ≤ (4*C/t^2)*‖f‖ := by
    rw [show w x = (A s x ((deriv T (t-(s:ℝ))) f)).re from congrArg Complex.re
      (actualKernelL2Action_time_deriv_eq_fixed_anchor F R hNull hc hk hs hst x f),
      heqtime]
    calc
      _ ≤ (C/(s:ℝ))*‖(deriv T (t/2)) f‖ := hn (NNReal.coe_pos.mpr hs) hs₁ _ x (hIn hx)
      _ ≤ (C/(s:ℝ))*((1/(t/2))*‖f‖) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hC s.coe_nonneg)
        exact ((deriv T (t/2)).le_opNorm f).trans
          (mul_le_mul_of_nonneg_right (actualLifetimeL2Operator_deriv_norm_le_one_div F R
            (fun N _ hN => hNull N hN) hc hk hts) (norm_nonneg _))
      _ = (4*C/t^2)*‖f‖ := by rw [hsc]; field_simp [ht.ne']; ring
  have hb : |b x| ≤ B₁ := (hB₀ x hx).trans (le_max_right _ _)
  have ha : α ≤ a x := (isMinOn_iff.mp hMin) x hx
  have hEq := (actualKernelL2Action_backward F R hNull hc hk f ht).2 (hJ (hIn hx))
  refine ⟨hD₁,?_⟩
  calc
    _ ≤ ((4*C/t^2)*‖f‖+B₁*((C/t^2)*‖f‖))/α :=
      abs_deriv_deriv_le_of_generator hα ha hB₁ hb hD₁' hW hEq
    _ = (((4*C+B₁*C)/α)/t^2)*‖f‖ := by ring


/-- A half-time action with the terminal Riesz row is exactly the actual
Lebesgue density, including its terminal speed weight. -/
theorem actualLifetimeRegularDensity_eq_halfTimeAction
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    p t x.val y.val = scalarSpeedDensity a b c k y.val *
      (A (t/2 : ℝ≥0) x.val (Q (t/2) y)).re := by
  let s : ℝ≥0 := t/2
  have hs : 0 < s := div_pos ht (by norm_num)
  have hsc : (s : ℝ) = (t : ℝ)/2 := rfl
  have hst : 2*(s : ℝ) ≤ (t : ℝ) := by linarith
  have htime : (t : ℝ)-(s : ℝ) = (s : ℝ) := by linarith
  simpa only [actualLifetimeRegularDensityReal,Real.toNNReal_coe,htime] using
    actualLifetimeRegularDensityReal_eq_action_anchor F R hNull hc hk hs hst x y

/-- Positive-time starting-point regularity of the exact density follows
from local elliptic regularity of the half-time action. -/
theorem actualLifetimeRegularDensity_start_contDiffOn_two
    {t : ℝ≥0} (ht : 0 < t) (y : I) :
    ContDiffOn ℝ 2 (fun x => p t x y.val) I := by
  simpa only [actualLifetimeRegularDensityReal,Real.toNNReal_coe] using
    (actualLifetimeRegularDensityReal_backward F R hNull hc hk y (NNReal.coe_pos.mpr ht)).1

/-- A compact bound on the pointwise second derivative gives the literal
Lipschitz estimate for the first starting-point derivative. -/
theorem actualLifetimeRegularDensity_startDeriv_lipschitz_of_second_bound
    {l r M : ℝ} (hJ : Icc l r ⊆ I)
    {t : ℝ≥0} (ht : 0 < t) (y : I)
    (hBound : ∀ z ∈ Icc l r, |deriv (deriv (fun x => p t x y.val)) z| ≤ M) :
    ∀ x ∈ Icc l r, ∀ z ∈ Icc l r,
      |deriv (fun w => p t w y.val) z-deriv (fun w => p t w y.val) x| ≤ M*|z-x| := by
  let u := fun x => p t x y.val
  have hC := actualLifetimeRegularDensity_start_contDiffOn_two F R hNull hc hk ht y
  have hD : ContDiffOn ℝ 1 (deriv u) I := hC.deriv_of_isOpen R.isOpen (by norm_num)
  have hDiff (x : ℝ) (hx : x ∈ Icc l r) : DifferentiableAt ℝ (deriv u) x :=
    (hD.contDiffAt (R.isOpen.mem_nhds (hJ hx))).differentiableAt (by norm_num)
  intro x hx z hz
  simpa only [Real.norm_eq_abs] using
    (convex_Icc l r).norm_image_sub_le_of_norm_deriv_le hDiff
      (fun x hx => by simpa only [Real.norm_eq_abs] using hBound x hx) hx hz

/-- The density's starting-point second derivative has a polynomial
envelope on compact interior rectangles, with constants uniform over
both starts and terminals and over (0<t≤1). -/
private theorem actualLifetimeRegularDensity_startDerivs_le_of_riesz
    {l v w r C : ℝ} (hlv : l < v) (hvw : v ≤ w) (hwr : w < r)
    (hJ : Icc l r ⊆ I) (hC : 0 ≤ C)
    (hNorm : ∀ t : ℝ≥0, 0 < t → t ≤ 1 → ∀ x : I, x.val ∈ Icc l r →
      ‖Q t x‖ ≤ C/(t:ℝ))
    (hLip : ∀ t : ℝ≥0, 0 < t → t ≤ 1 → ∀ (x y : I), x.val ∈ Icc l r → y.val ∈ Icc l r →
      ‖Q t y-Q t x‖ ≤ (C/(t:ℝ))*|y.val-x.val|)
    : ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ≥0), 0 < t → t ≤ 1 →
      ∀ x ∈ Icc v w, ∀ y : I, y.val ∈ Icc l r →
      |deriv (fun z => p t z y.val) x| ≤ M/(t:ℝ)^2 ∧
        |deriv (deriv (fun z => p t z y.val)) x| ≤ M/(t:ℝ)^3 := by
  obtain ⟨M,hM,hBound⟩ := actualKernelL2Action_startDerivs_le_of_riesz
    F R hNull hc hk hlv hvw hwr hJ hC hNorm hLip
  let m := scalarSpeedDensity a b c k
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((R.speedDensity_continuousOn hc hk).mono hJ)
  let D₀ := max D 0
  have hD₀ : 0 ≤ D₀ := le_max_right _ _
  let M₁ := 4*D₀*C*C
  let M₂ := 8*D₀*M*C
  refine ⟨max M₁ M₂,le_max_of_le_left (by dsimp [M₁]; positivity),?_⟩
  intro t ht ht₁ x hx y hy
  let s : ℝ≥0 := t/2
  let u (z : ℝ) := (A s z (Q s y)).re
  have hs : 0 < s := div_pos ht (by norm_num)
  have hs₁ : s ≤ 1 := (div_le_self t.coe_nonneg (by norm_num : (1 : ℝ≥0) ≤ 2)).trans ht₁
  have hsc : (s : ℝ) = (t:ℝ)/2 := rfl
  have htr : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  have hs₁r : (s:ℝ) ≤ 1 := by exact_mod_cast hs₁
  have hxJ := Icc_subset_Icc hlv.le hwr.le hx
  have hxI := hJ hxJ
  have he : (fun z => p t z y.val) =ᶠ[𝓝 x] fun z => m y.val*u z := by
    filter_upwards [R.isOpen.mem_nhds hxI] with z hz
    exact actualLifetimeRegularDensity_eq_halfTimeAction F R hNull hc hk ht ⟨z,hz⟩ y
  have hEq : deriv (deriv (fun z => p t z y.val)) x =
      m y.val * deriv (deriv u) x := by
    rw [he.deriv.deriv_eq,deriv_const_mul_field',deriv_const_mul_field]
  have hLow : 0 ≤ m y.val := (R.speedDensity_pos hk y.property).le
  have hHigh : m y.val ≤ D₀ := by
    have h : ‖m y.val‖ ≤ D₀ := (hD _ hy).trans (le_max_left D 0)
    rwa [Real.norm_of_nonneg hLow] at h
  have hNorm' : ‖Q s y‖ ≤ C/(s:ℝ) := hNorm s hs hs₁ y hy
  have hDeriv : deriv (fun z => p t z y.val) x = m y.val * deriv u x := by
    rw [he.deriv_eq,deriv_const_mul_field]
  have hvec := hBound (s:ℝ) (NNReal.coe_pos.mpr hs) hs₁r (Q s y) x hx
  constructor
  · rw [hDeriv,abs_mul,abs_of_nonneg hLow]
    calc
      _ ≤ D₀*((C/(s:ℝ))*‖Q s y‖) :=
        mul_le_mul hHigh hvec.1 (abs_nonneg _) hD₀
      _ ≤ D₀*((C/(s:ℝ))*(C/(s:ℝ))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hNorm' (div_nonneg hC s.coe_nonneg)) hD₀
      _ = M₁/(t:ℝ)^2 := by rw [hsc]; dsimp [M₁]; field_simp [htr.ne']; ring
      _ ≤ max M₁ M₂/(t:ℝ)^2 :=
        div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · rw [hEq,abs_mul,abs_of_nonneg hLow]
    calc
      _ ≤ D₀*((M/(s:ℝ)^2)*‖Q s y‖) :=
        mul_le_mul hHigh hvec.2 (abs_nonneg _) hD₀
      _ ≤ D₀*((M/(s:ℝ)^2)*(C/(s:ℝ))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hNorm' (by positivity)) hD₀
      _ = M₂/(t:ℝ)^3 := by rw [hsc]; dsimp [M₂]; field_simp [htr.ne']; ring
      _ ≤ max M₁ M₂/(t:ℝ)^3 :=
        div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- All coefficients of the polynomial local first and second derivative
bounds are obtained from (R) for the actual scalar density. -/
theorem actualLifetimeRegularDensity_startDerivs_le_inv_pow
    {l v w r : ℝ} (hlv : l < v) (hvw : v ≤ w) (hwr : w < r)
    (hJ : Icc l r ⊆ I) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ≥0), 0 < t → t ≤ 1 →
      ∀ x ∈ Icc v w, ∀ y : I, y.val ∈ Icc l r →
        |deriv (fun z => p t z y.val) x| ≤ M/(t:ℝ)^2 ∧
        |deriv (deriv (fun z => p t z y.val)) x| ≤ M/(t:ℝ)^3 := by
  obtain ⟨P,hP₁,hPr⟩ := exists_between (hlv.trans (hvw.trans_lt hwr))
  obtain ⟨Q₀,hPQ,hQr⟩ := exists_between hPr
  obtain ⟨C,hC,hNorm,hLip⟩ := actualKernelL2Riesz_local_inv_time_bounds F R hNull hc hk hP₁ hPQ hQr hJ
  exact actualLifetimeRegularDensity_startDerivs_le_of_riesz F R hNull hc hk
    hlv hvw hwr hJ hC hNorm
    (fun t ht ht₁ x y hx hy => by simpa only [Real.norm_eq_abs] using hLip t ht ht₁ x y hx hy)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
