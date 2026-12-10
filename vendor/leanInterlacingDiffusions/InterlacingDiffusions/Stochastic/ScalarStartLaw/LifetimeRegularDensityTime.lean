module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelAction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularDensity
import Mathlib.Tactic

/-! Positive-time backward time derivatives of the pointwise Lebesgue
density. A smaller fixed anchor keeps both Riesz rows fixed in time. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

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
local notation "Q" => actualLifetimeRieszRow F R hNull hc hk

/-- The same canonical density, with real-valued time for ordinary
derivatives at strictly positive times. -/
def actualLifetimeRegularDensityReal (t x y : ℝ) : ℝ :=
  actualLifetimeRegularDensity F R hNull hc hk t.toNNReal x y

local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk

theorem actualLifetimeRegularDensityReal_eq_anchor {s : ℝ≥0} (hs : 0 < s)
    {t : ℝ} (hst : 2*(s : ℝ) ≤ t) (x y : I) :
    p t x.val y.val = m y.val * (inner ℂ (q s x) (T (t-2*(s : ℝ)) (q s y))).re := by
  have ht : 0 ≤ t := (by positivity : 0 ≤ 2*(s : ℝ)).trans hst
  have hst' : s ≤ t.toNNReal/2 := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_div, Real.coe_toNNReal _ ht, NNReal.coe_ofNat]
    linarith
  have he : t.toNNReal - 2*s = (t-2*(s : ℝ)).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (show 2*s ≤ t.toNNReal by
      apply NNReal.coe_le_coe.mp
      simpa only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ ht] using hst),
      NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ ht,
      Real.coe_toNNReal _ (sub_nonneg.mpr hst)]
  rw [actualLifetimeRegularDensityReal, actualLifetimeRegularDensity_eq_anchor F R hNull hc hk hs hst',
    he]

private theorem real_scaled_inner_operator_hasDerivAt
    (x y : H) (C : ℝ) {W : ℝ → H →L[ℂ] H} {D : H →L[ℂ] H} {t : ℝ}
    (hW : HasDerivAt W D t) :
    HasDerivAt (fun r => C*(inner ℂ x (W r y)).re) (C*(inner ℂ x (D y)).re) t := by
  let L : (H →L[ℂ] H) →L[ℝ] ℝ :=
    Complex.reCLM.comp (((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)).restrictScalars ℝ)
  exact ((L.hasFDerivAt (x := W t)).comp_hasDerivAt t hW).const_mul C

theorem actualLifetimeRegularDensityReal_hasDerivAt_anchor {s : ℝ≥0} (hs : 0 < s)
    {t : ℝ} (hst : 2*(s : ℝ) < t) (x y : I) :
    HasDerivAt (fun r => p r x.val y.val)
      (m y.val * (inner ℂ (q s x) ((deriv T (t-2*(s : ℝ))) (q s y))).re) t := by
  have hSub : HasDerivAt (fun r : ℝ => r-2*(s : ℝ)) 1 t :=
    (hasDerivAt_id t).sub_const _
  have hT : HasDerivAt T (deriv T (t-2*(s : ℝ))) (t-2*(s : ℝ)) :=
    actualLifetimeL2Operator_hasDerivAt F R (fun N _ hN => hNull N hN) hc hk (sub_pos.mpr hst)
  have hShift := hT.scomp_of_eq t hSub rfl
  simp only [one_smul] at hShift
  have h := real_scaled_inner_operator_hasDerivAt (c := c) (k := k)
    (q s x) (q s y) (m y.val) hShift
  apply h.congr_of_eventuallyEq
  have hNear : ∀ᶠ r : ℝ in 𝓝 t, 2*(s : ℝ) < r := Ioi_mem_nhds hst
  exact hNear.mono fun r hr => actualLifetimeRegularDensityReal_eq_anchor F R hNull hc hk hs hr.le x y

theorem actualLifetimeRegularDensityReal_time_deriv_eq_anchor {s : ℝ≥0} (hs : 0 < s)
    {t : ℝ} (hst : 2*(s : ℝ) < t) (x y : I) :
    deriv (fun r => p r x.val y.val) t =
      m y.val * (inner ℂ (q s x) ((deriv T (t-2*(s : ℝ))) (q s y))).re :=
  (actualLifetimeRegularDensityReal_hasDerivAt_anchor F R hNull hc hk hs hst x y).deriv

theorem actualLifetimeRegularDensityReal_time_deriv_hasDerivAt_anchor {s : ℝ≥0} (hs : 0 < s)
    {t : ℝ} (hst : 2*(s : ℝ) < t) (x y : I) :
    HasDerivAt (fun v => deriv (fun r => p r x.val y.val) v)
      (m y.val * (inner ℂ (q s x) ((deriv (deriv T) (t-2*(s : ℝ))) (q s y))).re) t := by
  have hSub : HasDerivAt (fun r : ℝ => r-2*(s : ℝ)) 1 t :=
    (hasDerivAt_id t).sub_const _
  have hT : HasDerivAt (deriv T) (deriv (deriv T) (t-2*(s : ℝ))) (t-2*(s : ℝ)) :=
    (actualLifetimeL2Operator_deriv_differentiableAt F R (fun N _ hN => hNull N hN) hc hk
      (sub_pos.mpr hst)).hasDerivAt
  have hShift := hT.scomp_of_eq t hSub rfl
  simp only [one_smul] at hShift
  have h := real_scaled_inner_operator_hasDerivAt (c := c) (k := k)
    (q s x) (q s y) (m y.val) hShift
  apply h.congr_of_eventuallyEq
  have hNear : ∀ᶠ r : ℝ in 𝓝 t, 2*(s : ℝ) < r := Ioi_mem_nhds hst
  exact hNear.mono fun r hr =>
    actualLifetimeRegularDensityReal_time_deriv_eq_anchor F R hNull hc hk hs hr x y

theorem actualLifetimeRegularDensityReal_second_time_deriv_eq_anchor {s : ℝ≥0} (hs : 0 < s)
    {t : ℝ} (hst : 2*(s : ℝ) < t) (x y : I) :
    deriv (fun v => deriv (fun r => p r x.val y.val) v) t =
      m y.val * (inner ℂ (q s x) ((deriv (deriv T) (t-2*(s : ℝ))) (q s y))).re :=
  (actualLifetimeRegularDensityReal_time_deriv_hasDerivAt_anchor F R hNull hc hk hs hst x y).deriv

theorem actualLifetimeRieszRow_continuousAt_const_time {s : ℝ≥0} (hs : 0 < s)
    {x : ℝ} (hx : x ∈ I) : ContinuousAt (Q s) x := by
  refine (show ContinuousOn (Q s) I from ?_).continuousAt (R.isOpen.mem_nhds hx)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (actualKernelL2Riesz_const_time_continuous F R hNull hc hk s hs).congr
    (fun z => (actualLifetimeRieszRow_apply_inside F R hNull hc hk s z).symm)

private theorem continuousAt_lifetime_density_anchor
    {z : ℝ × ℝ × ℝ} (hx : z.2.1 ∈ I) (hy : z.2.2 ∈ I) {s : ℝ≥0} (hs : 0 < s)
    {W : ℝ → H →L[ℂ] H} (hW : ContinuousAt W (z.1-2*(s : ℝ))) :
    ContinuousAt (fun v : ℝ × ℝ × ℝ => m v.2.2 * (inner ℂ (Q s v.2.1)
      (W (v.1-2*(s : ℝ)) (Q s v.2.2))).re) z := by
  have hTime : ContinuousAt (fun v : ℝ × ℝ × ℝ => v.1-2*(s : ℝ)) z :=
    (continuous_fst.sub continuous_const).continuousAt
  have hX : ContinuousAt (fun v : ℝ × ℝ × ℝ => Q s v.2.1) z :=
    (actualLifetimeRieszRow_continuousAt_const_time F R hNull hc hk hs hx).tendsto.comp
      (continuous_fst.comp continuous_snd).continuousAt.tendsto
  have hY : ContinuousAt (fun v : ℝ × ℝ × ℝ => Q s v.2.2) z :=
    (actualLifetimeRieszRow_continuousAt_const_time F R hNull hc hk hs hy).tendsto.comp
      (continuous_snd.comp continuous_snd).continuousAt.tendsto
  have hM : ContinuousAt (fun v : ℝ × ℝ × ℝ => m v.2.2) z :=
    ((R.speedDensity_continuousOn hc hk).continuousAt (R.isOpen.mem_nhds hy)).tendsto.comp
      (continuous_snd.comp continuous_snd).continuousAt.tendsto
  have hS : ContinuousAt (fun v : ℝ × ℝ × ℝ => W (v.1-2*(s : ℝ))) z :=
    hW.tendsto.comp hTime.tendsto
  have hInner := hX.inner (𝕜 := ℂ) (hS.clm_apply hY)
  exact hM.mul (Complex.continuous_re.continuousAt.tendsto.comp hInner.tendsto)

include R in
private theorem eventually_interior_triple {z : ℝ × ℝ × ℝ}
    (hx : z.2.1 ∈ I) (hy : z.2.2 ∈ I) {s : ℝ≥0} (hst : 2*(s : ℝ) < z.1) :
    ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝 z, 2*(s : ℝ) < v.1 ∧ v.2.1 ∈ I ∧ v.2.2 ∈ I := by
  have hT : ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝 z, 2*(s : ℝ) < v.1 :=
    continuous_fst.continuousAt.tendsto (Ioi_mem_nhds hst)
  have hX : ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝 z, v.2.1 ∈ I :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto (R.isOpen.mem_nhds hx)
  have hY : ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝 z, v.2.2 ∈ I :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto (R.isOpen.mem_nhds hy)
  exact hT.and (hX.and hY)

theorem actualLifetimeRegularDensityReal_continuousAt {z : ℝ × ℝ × ℝ}
    (ht : 0 < z.1) (hx : z.2.1 ∈ I) (hy : z.2.2 ∈ I) :
    ContinuousAt (fun v : ℝ × ℝ × ℝ => p v.1 v.2.1 v.2.2) z := by
  let s := (z.1/4).toNNReal
  have hs : 0 < s := Real.toNNReal_pos.mpr (by positivity)
  have hsR : (s : ℝ) = z.1/4 := Real.coe_toNNReal _ (by positivity)
  have hst : 2*(s : ℝ) < z.1 := by rw [hsR]; linarith
  have hOp : ContinuousAt T (z.1-2*(s : ℝ)) :=
    (actualLifetimeL2Operator_hasDerivAt F R (fun N _ hN => hNull N hN) hc hk (sub_pos.mpr hst)).continuousAt
  apply (continuousAt_lifetime_density_anchor F R hNull hc hk hx hy hs hOp).congr
  filter_upwards [eventually_interior_triple R hx hy hst] with v hv
  rw [actualLifetimeRegularDensityReal_eq_anchor F R hNull hc hk hs hv.1.le ⟨v.2.1,hv.2.1⟩ ⟨v.2.2,hv.2.2⟩,
    actualLifetimeRieszRow_apply_inside F R hNull hc hk s (⟨v.2.1,hv.2.1⟩ : I),
    actualLifetimeRieszRow_apply_inside F R hNull hc hk s (⟨v.2.2,hv.2.2⟩ : I)]

theorem actualLifetimeRegularDensityReal_time_deriv_continuousAt {z : ℝ × ℝ × ℝ}
    (ht : 0 < z.1) (hx : z.2.1 ∈ I) (hy : z.2.2 ∈ I) :
    ContinuousAt (fun v : ℝ × ℝ × ℝ => deriv (fun r => p r v.2.1 v.2.2) v.1) z := by
  let s := (z.1/4).toNNReal
  have hs : 0 < s := Real.toNNReal_pos.mpr (by positivity)
  have hsR : (s : ℝ) = z.1/4 := Real.coe_toNNReal _ (by positivity)
  have hst : 2*(s : ℝ) < z.1 := by rw [hsR]; linarith
  have hOp : ContinuousAt (deriv T) (z.1-2*(s : ℝ)) :=
    actualLifetimeL2Operator_deriv_continuousAt F R (fun N _ hN => hNull N hN) hc hk (sub_pos.mpr hst)
  apply (continuousAt_lifetime_density_anchor F R hNull hc hk hx hy hs hOp).congr
  filter_upwards [eventually_interior_triple R hx hy hst] with v hv
  rw [actualLifetimeRegularDensityReal_time_deriv_eq_anchor F R hNull hc hk hs hv.1 ⟨v.2.1,hv.2.1⟩ ⟨v.2.2,hv.2.2⟩,
    actualLifetimeRieszRow_apply_inside F R hNull hc hk s (⟨v.2.1,hv.2.1⟩ : I),
    actualLifetimeRieszRow_apply_inside F R hNull hc hk s (⟨v.2.2,hv.2.2⟩ : I)]

theorem actualLifetimeRegularDensityReal_second_time_deriv_continuousAt {z : ℝ × ℝ × ℝ}
    (ht : 0 < z.1) (hx : z.2.1 ∈ I) (hy : z.2.2 ∈ I) :
    ContinuousAt (fun v : ℝ × ℝ × ℝ => deriv (fun u => deriv (fun r => p r v.2.1 v.2.2) u) v.1) z := by
  let s := (z.1/4).toNNReal
  have hs : 0 < s := Real.toNNReal_pos.mpr (by positivity)
  have hsR : (s : ℝ) = z.1/4 := Real.coe_toNNReal _ (by positivity)
  have hst : 2*(s : ℝ) < z.1 := by rw [hsR]; linarith
  have hOp : ContinuousAt (deriv (deriv T)) (z.1-2*(s : ℝ)) :=
    actualLifetimeL2Operator_second_deriv_continuousAt F R (fun N _ hN => hNull N hN) hc hk (sub_pos.mpr hst)
  apply (continuousAt_lifetime_density_anchor F R hNull hc hk hx hy hs hOp).congr
  filter_upwards [eventually_interior_triple R hx hy hst] with v hv
  rw [actualLifetimeRegularDensityReal_second_time_deriv_eq_anchor F R hNull hc hk hs hv.1 ⟨v.2.1,hv.2.1⟩ ⟨v.2.2,hv.2.2⟩,
    actualLifetimeRieszRow_apply_inside F R hNull hc hk s (⟨v.2.1,hv.2.1⟩ : I),
    actualLifetimeRieszRow_apply_inside F R hNull hc hk s (⟨v.2.2,hv.2.2⟩ : I)]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
