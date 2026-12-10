module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSiegmundCDFJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedL2
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelDerivativeBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDensityBoundaryTime
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The finite speed measure gives a continuous family of lower-tail tests.
A fixed positive-time Riesz row then differentiates the actual closed reflected
CDF in time at either physical wall and throughout the interior. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 330000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory InnerProductSpace symmDiff
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "ν" => scalarSpeedMeasure a b (Ioo l u) ((l+u)/2) 1
local notation "H" => Lp ℂ 2 ν
local notation "S" => F.reflectedL2Operator hlu hNull Lb hb
local notation "K" => F.ambientReflectedTimeKernel hlu hNull Lb hb
local notation "T" => (fun t : ℝ => S (Real.toNNReal t))
local notation "U" => (fun (t : ℝ) x y => F.reflectedClosedRealCDF hlu (Real.toNNReal t) x y)

/-- The physical CDF is the lower tail of the ambient reflected time kernel. -/
theorem reflectedClosedRealCDF_eq_ambientReflectedTimeKernel (t : ℝ≥0) (x y : ℝ) :
    F.reflectedClosedRealCDF hlu t x y = (K t x).real (Iic y) :=
  F.reflectedRealCDF_eq_timeLaw hlu t (projIcc l u hlu.le x) y

include R in
/-- The norm derivative of the actual reflected speed semigroup is continuous
on the strictly positive time axis. -/
theorem reflectedL2Operator_deriv_continuousOn : ContinuousOn (deriv T) (Ioi 0) := by
  intro t ht
  have h := hasDerivAt_deriv_nnrealSemigroup S (F.reflectedL2Operator_add hlu hNull Lb hb)
    (fun h => F.reflectedL2Operator_hasDerivAt hlu hNull Lb hb R h)
    (half_pos (show 0 < t from ht)) (half_lt_self (show 0 < t from ht))
  exact h.continuousAt.continuousWithinAt

include R in
/-- A fixed pair of speed-L² vectors differentiates through the positive-time
reflected semigroup after a fixed elapsed shift. -/
theorem hasDerivAt_realInner_reflectedL2Operator_shift (v w : H) {d t : ℝ} (ht : d < t) :
    HasDerivAt (fun s => (inner ℂ v (T (s-d) w)).re)
      (inner ℂ v ((deriv T (t-d)) w)).re t := by
  let ev : (H →L[ℂ] H) →L[ℝ] H := (ContinuousLinearMap.apply ℂ H w).restrictScalars ℝ
  let pair : H →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
  have hd := F.reflectedL2Operator_hasDerivAt hlu hNull Lb hb R (sub_pos.mpr ht)
  have hs : HasDerivAt (fun s : ℝ => s-d) 1 t := (hasDerivAt_id t).sub_const d
  have hTrans : HasDerivAt (fun s : ℝ => T (s-d)) (deriv T (t-d)) t := by
    simpa only [Function.comp_def,one_smul] using hd.scomp t hs
  exact (pair.comp ev).hasFDerivAt.comp_hasDerivAt t hTrans

include hNull hb in
/-- Joint continuity of the ambient cumulative with real time on the
strictly positive time half-line. -/
theorem reflectedClosedRealCDF_joint_continuousOn :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => U w.1 w.2.1 w.2.2)
      (Ioi 0 ×ˢ (univ ×ˢ univ)) := by
  let X := Ioi (0 : ℝ) ×ˢ ((univ : Set ℝ) ×ˢ (univ : Set ℝ))
  let e (w : X) : Ioi (0 : ℝ≥0) × Icc l u × ℝ :=
    (⟨w.val.1.toNNReal,Real.toNNReal_pos.mpr w.property.1⟩,
      projIcc l u hlu.le w.val.2.1,w.val.2.2)
  have he : Continuous e :=
    ((continuous_real_toNNReal.comp continuous_subtype_val.fst).subtype_mk _).prodMk
      ((continuous_projIcc.comp continuous_subtype_val.snd.fst).prodMk
        continuous_subtype_val.snd.snd)
  rw [continuousOn_iff_continuous_domRestrict]
  exact (F.continuous_reflectedRealCDF_joint hlu hNull Lb hb).comp he

section Test

variable [hFin : IsFiniteMeasure (scalarSpeedMeasure a b (Ioo l u) ((l+u)/2) 1)]

/-- The ordinary lower-tail indicator as a vector in the original speed space. -/
def reflectedCDFIndicator (y : ℝ) : H :=
  indicatorConstLp 2 (measurableSet_Iic (a := y)) (measure_ne_top ν (Iic y)) (1 : ℂ)

/-- Lower-tail speed indicators depend continuously on the threshold, even
when it crosses a physical endpoint. -/
theorem reflectedCDFIndicator_continuous :
    Continuous (reflectedCDFIndicator (a := a) (b := b) (l := l) (u := u)) := by
  unfold reflectedCDFIndicator
  apply continuous_indicatorConstLp_set (by norm_num)
  intro y
  have hAtom : ν {y} = 0 := by
    unfold scalarSpeedMeasure
    exact measure_singleton _
  have hAe : ∀ᵐ x ∂ν, x ≠ y := by
    rw [ae_iff]
    simpa only [ne_eq,not_not,ofPred_eq_eq_singleton] using hAtom
  have hT := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 y)
    (μ := ν) (A := ∅) MeasurableSet.empty
    (fun z : ℝ => (measurableSet_Iic (a := z)).symmDiff (measurableSet_Iic (a := y)))
    (by
      filter_upwards [hAe] with x hx
      rcases lt_or_gt_of_ne hx with hx | hx
      · filter_upwards [Ioi_mem_nhds hx] with z hz
        have hz' : x ≤ z := (show x < z from hz).le
        simp [mem_symmDiff,mem_Iic,hx.le,hz']
      · filter_upwards [Iio_mem_nhds hx] with z hz
        have hz' : ¬ x ≤ z := not_le.mpr hz
        simp [mem_symmDiff,mem_Iic,not_le.mpr hx,hz'])
  simpa only [measure_empty] using hT

local notation "test" => reflectedCDFIndicator (a := a) (b := b) (l := l) (u := u)

variable (q : ℝ≥0 → ℝ → Lp ℂ 2 (scalarSpeedMeasure a b (Ioo l u) ((l+u)/2) 1))
  (hq : ∀ {t : ℝ≥0}, 0 < t → ∀ x : ℝ, ∀ (A : Set ℝ)
    (hA : MeasurableSet A) (hνA : scalarSpeedMeasure a b (Ioo l u) ((l+u)/2) 1 A ≠ ∞),
    inner ℂ (q t x) (indicatorConstLp 2 hA hνA (1 : ℂ)) =
      ((F.ambientReflectedTimeKernel hlu hNull Lb hb t x).real A : ℂ))
  (hAdd : ∀ {r : ℝ≥0}, 0 < r → ∀ (s : ℝ≥0) (x : ℝ),
    q (r+s) x = F.reflectedL2Operator hlu hNull Lb hb s (q r x))
  (hCont : ∀ {t : ℝ≥0}, 0 < t → Continuous (q t))

include hq hAdd in
/-- After one positive-time anchor the actual closed cumulative is the Riesz
pairing with the elapsed operator applied to the lower-tail vector. -/
theorem reflectedClosedRealCDF_eq_fixedRiesz {r : ℝ≥0} (hr : 0 < r)
    {t : ℝ≥0} (hrt : r ≤ t) (x y : ℝ) :
    F.reflectedClosedRealCDF hlu t x y = (inner ℂ (q r x) (S (t-r) (test y))).re := by
  rw [F.reflectedClosedRealCDF_eq_ambientReflectedTimeKernel hlu hNull Lb hb]
  have hp : (inner ℂ (q t x) (test y)).re = (K t x).real (Iic y) := by
    unfold reflectedCDFIndicator
    rw [hq (hr.trans_le hrt) x]
    exact Complex.ofReal_re _
  have hqt := hAdd hr (t-r) x
  rw [add_tsub_cancel_of_le hrt] at hqt
  rw [← hp, hqt]
  exact congrArg Complex.re ((F.reflectedL2Operator_selfAdjoint hlu hNull Lb hb (t-r)).isSymmetric _ _)

include hq hAdd R in
/-- Time differentiability at every actual closed-interval start, written
in a fixed elapsed semigroup chart. -/
theorem reflectedClosedRealCDF_hasDerivAt_fixedRiesz {r : ℝ≥0} (hr : 0 < r)
    {t : ℝ} (ht : (r : ℝ) < t) (x y : ℝ) :
    HasDerivAt (fun s => U s x y)
      (inner ℂ (q r x) ((deriv T (t-(r : ℝ))) (test y))).re t := by
  apply (F.hasDerivAt_realInner_reflectedL2Operator_shift hlu hNull Lb hb R
    (q r x) (test y) ht).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have hCase : (r : ℝ) ≤ s := (show (r : ℝ) < s from hs).le
  have hrs : r ≤ s.toNNReal := (Real.le_toNNReal_iff_coe_le (r.coe_nonneg.trans hCase)).2 hCase
  have h := F.reflectedClosedRealCDF_eq_fixedRiesz hlu hNull Lb hb q hq hAdd hr hrs x y
  rw [OneWallLifetimeKernelFamily.real_toNNReal_sub_coe hCase] at h
  exact h

include hq hAdd hCont R in
/-- At positive times the true full cumulative has a jointly continuous time
jet, through both reflecting starts and for all real terminal thresholds. -/
theorem exists_reflectedClosedRealCDF_joint_timeDerivative_of_riesz :
    ∃ dt : ℝ → ℝ → ℝ → ℝ,
      ContinuousOn (fun w : ℝ × ℝ × ℝ => dt w.1 w.2.1 w.2.2)
        (Ioi 0 ×ˢ (univ ×ˢ univ)) ∧
      ∀ t > 0, ∀ x y : ℝ, HasDerivAt (fun s => U s x y) (dt t x y) t := by
  let dt (t x y : ℝ) := deriv (fun s : ℝ => U s x y) t
  refine ⟨dt,?_,?_⟩
  · let formula (r : ℝ≥0) (w : ℝ × ℝ × ℝ) :=
      (inner ℂ (q r w.2.1) ((deriv T (w.1-(r : ℝ))) (test w.2.2))).re
    apply OneWallLifetimeKernelFamily.continuousOn_of_positive_time_anchors (h := 1) (by norm_num) formula
    · intro r hr
      let D₀ := Ioi (1*(r : ℝ)) ×ˢ ((univ : Set ℝ) ×ˢ (univ : Set ℝ))
      have hQx : Continuous (fun w : ℝ × ℝ × ℝ => q r w.2.1) := (hCont hr).comp continuous_snd.fst
      have hTest : Continuous (fun w : ℝ × ℝ × ℝ => test w.2.2) :=
        reflectedCDFIndicator_continuous.comp continuous_snd.snd
      have hOp : ContinuousOn (fun w : ℝ × ℝ × ℝ => deriv T (w.1-(r : ℝ))) D₀ :=
        (F.reflectedL2Operator_deriv_continuousOn hlu hNull Lb hb R).comp
          (continuous_fst.sub continuous_const).continuousOn (fun _ h =>
            sub_pos.mpr (by simpa only [one_mul] using (show 1*(r : ℝ) < _ from h.1)))
      exact Complex.continuous_re.comp_continuousOn
        (hQx.continuousOn.inner (hOp.clm_apply hTest.continuousOn))
    · intro r hr w hw
      have ht : (r : ℝ) < w.1 := by
        simpa only [one_mul] using (show 1*(r : ℝ) < w.1 from hw.1)
      exact (F.reflectedClosedRealCDF_hasDerivAt_fixedRiesz hlu hNull Lb hb R q hq hAdd
        hr ht w.2.1 w.2.2).deriv
  · intro t ht x y
    let r := (t/2).toNNReal
    have hr : 0 < r := Real.toNNReal_pos.mpr (half_pos ht)
    have hrt : (r : ℝ) < t := by
      rw [show (r : ℝ) = t/2 from Real.coe_toNNReal _ (by positivity)]
      exact half_lt_self ht
    exact (F.reflectedClosedRealCDF_hasDerivAt_fixedRiesz hlu hNull Lb hb R q hq hAdd
      hr hrt x y).differentiableAt.hasDerivAt

end Test

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
