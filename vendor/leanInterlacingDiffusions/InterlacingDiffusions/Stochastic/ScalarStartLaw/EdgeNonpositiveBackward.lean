module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarJointSmooth
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityJets
public import InterlacingDiffusions.Analysis.EdgeDeterminantReflection
import Mathlib.Tactic

/-! The backward equation for the nonpositive entries of (53) and (57).
The terminal derivatives act on a fixed-time Hilbert-space row, so the
source differential equation is the genuine scalar backward equation. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology ContDiff InnerProductSpace

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)

local notation "H" => Lp ℂ 2 (scalarSpeedMeasure a b I anchor scale)
local notation "T" => (fun t : ℝ => actualLifetimeL2Operator F R
  (fun N _ hN => hNull N hN) hanchor hscale (Real.toNNReal t))
local notation "A" => actualKernelL2Action F R hNull hanchor hscale
local notation "q" => actualKernelL2Riesz F R hNull hanchor hscale
local notation "Q" => actualLifetimeRieszRow F R hNull hanchor hscale
local notation "p" => actualLifetimeRegularDensityReal F R hNull hanchor hscale
local notation "mSpeed" => scalarSpeedDensity a b anchor scale

/-- The terminal Hilbert-space row includes the speed density because the
printed entries differentiate the Lebesgue density. -/
def actualEdgeTerminalRieszDerivative (s : ℝ≥0) (d : ℕ) (y : ℝ) : H :=
  iteratedDeriv d (fun z => mSpeed z • Q s z) y

local notation "v" => actualEdgeTerminalRieszDerivative F R hNull hanchor hscale
local notation "entry" => (fun (d : ℕ) (t x y : ℝ) => iteratedDeriv d (p t x) y)

/-- An arbitrary terminal derivative of the actual kernel is the actual
scalar evolution of the differentiated terminal row, with remaining time
horizon `t-s`. This uses no mixed derivative assumption. -/
theorem actualLifetimeRegularDensityReal_iteratedTerminal_eq_action_anchor
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) (d : ℕ)
    {s : ℝ≥0} (hs : 0 < s) {t : ℝ} (hst : 2 * (s : ℝ) ≤ t) (x y : I) :
    entry d t x.val y.val = (A (t - (s : ℝ)) x.val (v s d y.val)).re := by
  have hQ := actualLifetimeRieszRow_contDiffOn_of_smooth F R hNull hanchor hscale ha hb hs
  have hm := contDiffOn_speedDensity_of_smooth R ha hb hanchor hscale
  have hV : ContDiffAt ℝ ∞ (fun z => mSpeed z • Q s z) y.val :=
    (hm.smul hQ).contDiffAt (R.isOpen.mem_nhds y.prop)
  let L : H →L[ℝ] ℝ := Complex.reCLM.comp
    ((innerSL ℂ (q (t-(s : ℝ)).toNNReal x)).restrictScalars ℝ)
  have hEval (w : H) : L w = (A (t-(s : ℝ)) x.val w).re := by
    rw [actualKernelL2Action, dite_eq_left x.prop]
    rfl
  have hEq : p t x.val =ᶠ[𝓝 y.val] (L ∘ fun z => mSpeed z • Q s z) := by
    filter_upwards [R.isOpen.mem_nhds y.prop] with z hz
    rw [actualLifetimeRegularDensityReal_eq_action_anchor F R hNull hanchor hscale hs hst x ⟨z,hz⟩]
    have hrow := actualLifetimeRieszRow_apply_inside F R hNull hanchor hscale s ⟨z,hz⟩
    change mSpeed z * (A (t-(s : ℝ)) x.val (q s ⟨z,hz⟩)).re = L (mSpeed z • Q s z)
    rw [map_smul, smul_eq_mul, hrow, hEval]
  change iteratedDeriv d (p t x.val) y.val = _
  rw [hEq.iteratedDeriv_eq d]
  calc
    iteratedDeriv d (L ∘ fun z => mSpeed z • Q s z) y.val = L (v s d y.val) := by
      rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left hV (by simp)]
      rfl
    _ = _ := hEval _

/-- The same terminal derivative in the fixed-anchor operator formula.
The operator and input act in the speed Hilbert space. -/
theorem actualLifetimeRegularDensityReal_iteratedTerminal_eq_anchor
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) (d : ℕ)
    {s : ℝ≥0} (hs : 0 < s) {t : ℝ} (hst : 2 * (s : ℝ) ≤ t) (x y : I) :
    entry d t x.val y.val = (inner ℂ (q s x) (T (t - 2 * (s : ℝ)) (v s d y.val))).re := by
  have hss : (s : ℝ) ≤ t - (s : ℝ) := by linarith
  rw [actualLifetimeRegularDensityReal_iteratedTerminal_eq_action_anchor F R hNull hanchor hscale
    ha hb d hs hst x y, actualKernelL2Action_eq_fixed_anchor F R hNull hanchor hscale hs hss,
    show t - (s : ℝ) - (s : ℝ) = t - 2 * (s : ℝ) by ring]
  simp only [actualKernelL2Action, dite_eq_left x.prop, Real.toNNReal_coe]

/-- The time derivative of each actual nonpositive entry is given by the
operator time derivative at a fixed positive anchor. -/
theorem actualLifetimeRegularDensityReal_iteratedTerminal_hasDerivAt_time_anchor
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) (d : ℕ)
    {s : ℝ≥0} (hs : 0 < s) {t : ℝ} (hst : 2 * (s : ℝ) < t) (x y : I) :
    HasDerivAt (fun r => entry d r x.val y.val)
      (inner ℂ (q s x) (deriv T (t - 2 * (s : ℝ)) (v s d y.val))).re t := by
  let L : (H →L[ℂ] H) →L[ℝ] ℝ := Complex.reCLM.comp
    (((innerSL ℂ (q s x)).comp (ContinuousLinearMap.apply ℂ H (v s d y.val))).restrictScalars ℝ)
  have hT := actualLifetimeL2Operator_hasDerivAt F R (fun N _ hN => hNull N hN)
    hanchor hscale (sub_pos.mpr hst)
  have hShift := hT.scomp_of_eq t ((hasDerivAt_id t).sub_const (2 * (s : ℝ))) rfl
  simp only [one_smul] at hShift
  have h := L.hasFDerivAt.comp_hasDerivAt t hShift
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hst] with r hr
  exact actualLifetimeRegularDensityReal_iteratedTerminal_eq_anchor F R hNull hanchor hscale
    ha hb d hs hr.le x y

/-- Differentiating the terminal coordinate any finite number of times
preserves the genuine scalar backward equation in the source coordinate. -/
theorem actualLifetimeRegularDensityReal_iteratedTerminal_backward
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) (d : ℕ)
    {t : ℝ} (ht : 0 < t) (y : I) :
    ContDiffOn ℝ 2 (fun x => entry d t x y.val) I ∧
      EqOn (scalarDiffusionGenerator a b (fun x => entry d t x y.val))
        (fun x => deriv (fun r => entry d r x y.val) t) I := by
  let s := (t / 4).toNNReal
  have hs : 0 < s := Real.toNNReal_pos.mpr (by positivity)
  have hsR : (s : ℝ) = t / 4 := Real.coe_toNNReal _ (by positivity)
  have hst : 2 * (s : ℝ) < t := by rw [hsR]; linarith
  have hStart : (s : ℝ) < t - (s : ℝ) := by linarith
  let g (x : ℝ) := (A (t - (s : ℝ)) x (v s d y.val)).re
  have hB := actualKernelL2Action_backward F R hNull hanchor hscale (v s d y.val)
    (show 0 < t - (s : ℝ) by linarith [NNReal.coe_pos.mpr hs])
  have he : EqOn (fun x => entry d t x y.val) g I := fun x hx =>
    actualLifetimeRegularDensityReal_iteratedTerminal_eq_action_anchor F R hNull hanchor hscale
      ha hb d hs hst.le ⟨x,hx⟩ y
  refine ⟨hB.1.congr he, ?_⟩
  intro x hx
  have hfirst (u : ℝ) (hu : u ∈ I) :
      deriv (fun z => entry d t z y.val) u = deriv g u := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [R.isOpen.mem_nhds hu] with z hz using he hz
  have hsecond : deriv (deriv (fun z => entry d t z y.val)) x = deriv (deriv g) x := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [R.isOpen.mem_nhds hx] with z hz using hfirst z hz
  change a x * deriv (deriv (fun z => entry d t z y.val)) x +
    b x * deriv (fun z => entry d t z y.val) x = deriv (fun r => entry d r x y.val) t
  rw [hsecond, hfirst x hx]
  refine (hB.2 hx).trans ?_
  change (deriv (fun r => A r x (v s d y.val)) (t - (s : ℝ))).re =
    deriv (fun r => entry d r x y.val) t
  rw [actualKernelL2Action_time_deriv_eq_fixed_anchor F R hNull hanchor hscale hs hStart,
    show t - (s : ℝ) - (s : ℝ) = t - 2 * (s : ℝ) by ring,
    (actualLifetimeRegularDensityReal_iteratedTerminal_hasDerivAt_time_anchor F R hNull
      hanchor hscale ha hb d hs hst ⟨x,hx⟩ y).deriv]
  simp only [actualKernelL2Action, dite_eq_left hx, Real.toNNReal_coe]

/-- At fixed positive time each differentiated terminal Riesz row is
continuous on the interior state interval. -/
theorem actualEdgeTerminalRieszDerivative_continuousOn
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) (d : ℕ)
    {s : ℝ≥0} (hs : 0 < s) : ContinuousOn (v s d) I := by
  have hQ := actualLifetimeRieszRow_contDiffOn_of_smooth F R hNull hanchor hscale ha hb hs
  have hm := contDiffOn_speedDensity_of_smooth R ha hb hanchor hscale
  have h := (hm.smul hQ).continuousOn_iteratedDerivWithin (m := d) (by simp)
    R.isOpen.uniqueDiffOn
  apply h.congr
  intro z hz
  exact (iteratedDerivWithin_of_isOpen R.isOpen hz).symm

private theorem exists_edgeTerminal_anchor {t : ℝ} (ht : 0 < t) :
    ∃ s : ℝ≥0, 0 < s ∧ 2 * (s : ℝ) < t := by
  let s := (t / 4).toNNReal
  refine ⟨s, Real.toNNReal_pos.mpr (by positivity), ?_⟩
  have hsR : (s : ℝ) = t / 4 := Real.coe_toNNReal _ (by positivity)
  rw [hsR]
  linarith

/-- The ordinary time derivative exists at every positive time for all
terminal differentiation orders. -/
theorem actualLifetimeRegularDensityReal_iteratedTerminal_hasDerivAt_time
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) (d : ℕ)
    {t : ℝ} (ht : 0 < t) (x y : I) :
    HasDerivAt (fun r => entry d r x.val y.val)
      (deriv (fun r => entry d r x.val y.val) t) t := by
  obtain ⟨s,hs,hst⟩ := exists_edgeTerminal_anchor ht
  exact (actualLifetimeRegularDensityReal_iteratedTerminal_hasDerivAt_time_anchor F R hNull
    hanchor hscale ha hb d hs hst x y).differentiableAt.hasDerivAt

include R in
private theorem eventually_edgeTerminal_inside_anchor {z : ℝ × ℝ × ℝ}
    (hx : z.2.1 ∈ I) (hy : z.2.2 ∈ I) {s : ℝ≥0} (hst : 2 * (s : ℝ) < z.1) :
    ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 z, 2 * (s : ℝ) < w.1 ∧ w.2.1 ∈ I ∧ w.2.2 ∈ I := by
  have hT : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 z, 2 * (s : ℝ) < w.1 :=
    continuous_fst.continuousAt.tendsto (Ioi_mem_nhds hst)
  have hX : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 z, w.2.1 ∈ I :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto (R.isOpen.mem_nhds hx)
  have hY : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 z, w.2.2 ∈ I :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto (R.isOpen.mem_nhds hy)
  exact hT.and (hX.and hY)

private theorem continuousAt_edgeTerminal_anchor
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) (d : ℕ)
    {z : ℝ × ℝ × ℝ} (hx : z.2.1 ∈ I) (hy : z.2.2 ∈ I) {s : ℝ≥0} (hs : 0 < s)
    {W : ℝ → H →L[ℂ] H} (hW : ContinuousAt W (z.1 - 2 * (s : ℝ))) :
    ContinuousAt (fun w : ℝ × ℝ × ℝ => (inner ℂ (Q s w.2.1)
      (W (w.1 - 2 * (s : ℝ)) (v s d w.2.2))).re) z := by
  have hTime : ContinuousAt (fun w : ℝ × ℝ × ℝ => w.1 - 2 * (s : ℝ)) z :=
    (continuous_fst.sub continuous_const).continuousAt
  have hX : ContinuousAt (fun w : ℝ × ℝ × ℝ => Q s w.2.1) z :=
    (actualLifetimeRieszRow_continuousAt_const_time F R hNull hanchor hscale hs hx).tendsto.comp
      (continuous_fst.comp continuous_snd).continuousAt.tendsto
  have hRow := actualEdgeTerminalRieszDerivative_continuousOn F R hNull hanchor hscale ha hb d hs
  have hY : ContinuousAt (fun w : ℝ × ℝ × ℝ => v s d w.2.2) z :=
    (hRow.continuousAt (R.isOpen.mem_nhds hy)).tendsto.comp
      (continuous_snd.comp continuous_snd).continuousAt.tendsto
  have hOp : ContinuousAt (fun w : ℝ × ℝ × ℝ => W (w.1 - 2 * (s : ℝ))) z :=
    hW.tendsto.comp hTime.tendsto
  have hIP := hX.inner (𝕜 := ℂ) (hOp.clm_apply hY)
  have hRe : ContinuousAt Complex.re
      (inner ℂ (Q s z.2.1) (W (z.1 - 2 * (s : ℝ)) (v s d z.2.2))) :=
    Complex.continuous_re.continuousAt
  exact hRe.tendsto.comp hIP.tendsto

/-- Joint continuity of each actual nonpositive entry, including its
time and both spatial coordinates. -/
theorem actualLifetimeRegularDensityReal_iteratedTerminal_continuousAt
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) (d : ℕ)
    {z : ℝ × ℝ × ℝ} (ht : 0 < z.1) (hx : z.2.1 ∈ I) (hy : z.2.2 ∈ I) :
    ContinuousAt (fun w : ℝ × ℝ × ℝ => entry d w.1 w.2.1 w.2.2) z := by
  obtain ⟨s,hs,hst⟩ := exists_edgeTerminal_anchor ht
  have hOp : ContinuousAt T (z.1 - 2 * (s : ℝ)) :=
    (actualLifetimeL2Operator_hasDerivAt F R (fun N _ hN => hNull N hN) hanchor hscale
      (sub_pos.mpr hst)).continuousAt
  apply (continuousAt_edgeTerminal_anchor F R hNull hanchor hscale ha hb d hx hy hs hOp).congr
  filter_upwards [eventually_edgeTerminal_inside_anchor R hx hy hst] with w hw
  symm
  have h := actualLifetimeRegularDensityReal_iteratedTerminal_eq_anchor F R hNull hanchor hscale
    ha hb d hs hw.1.le ⟨w.2.1,hw.2.1⟩ ⟨w.2.2,hw.2.2⟩
  simpa only [← actualLifetimeRieszRow_apply_inside F R hNull hanchor hscale s ⟨w.2.1,hw.2.1⟩]
    using h

/-- The time derivative of each actual nonpositive entry is also jointly
continuous in all three variables in the interior. -/
theorem actualLifetimeRegularDensityReal_iteratedTerminal_time_deriv_continuousAt
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) (d : ℕ)
    {z : ℝ × ℝ × ℝ} (ht : 0 < z.1) (hx : z.2.1 ∈ I) (hy : z.2.2 ∈ I) :
    ContinuousAt (fun w : ℝ × ℝ × ℝ => deriv (fun r => entry d r w.2.1 w.2.2) w.1) z := by
  obtain ⟨s,hs,hst⟩ := exists_edgeTerminal_anchor ht
  have hOp : ContinuousAt (deriv T) (z.1 - 2 * (s : ℝ)) :=
    actualLifetimeL2Operator_deriv_continuousAt F R (fun N _ hN => hNull N hN) hanchor hscale
      (sub_pos.mpr hst)
  apply (continuousAt_edgeTerminal_anchor F R hNull hanchor hscale ha hb d hx hy hs hOp).congr
  filter_upwards [eventually_edgeTerminal_inside_anchor R hx hy hst] with w hw
  symm
  change deriv (fun r => entry d r w.2.1 w.2.2) w.1 = _
  rw [(actualLifetimeRegularDensityReal_iteratedTerminal_hasDerivAt_time_anchor F R hNull
    hanchor hscale ha hb d hs hw.1 ⟨w.2.1,hw.2.1⟩ ⟨w.2.2,hw.2.2⟩).deriv,
    actualLifetimeRieszRow_apply_inside F R hNull hanchor hscale s ⟨w.2.1,hw.2.1⟩]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
