module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelEvaluation
import Mathlib.Tactic

/-! Riesz representatives of the every-start killed scalar evaluation.
Positive-time regularity in time follows by keeping a smaller time fixed
and differentiating the actual speed-L² operator on the remaining time. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

theorem nnreal_add_sub_toNNReal (s : ℝ≥0) {u : ℝ} (hu : (s : ℝ) ≤ u) :
    s+(u-(s : ℝ)).toNNReal = u.toNNReal := by
  apply NNReal.coe_injective
  rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr hu),
    Real.coe_toNNReal _ (s.coe_nonneg.trans hu)]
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

local notation "H" => Lp ℂ 2 (scalarSpeedMeasure a b I c k)
local notation "S" => actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk
local notation "T" => (fun r : ℝ => S (Real.toNNReal r))

/-- The Hilbert-space row at each positive time represents the actual
measure-valued operator at that starting point. -/
def actualKernelL2Riesz (t : ℝ≥0) (x : I) : H :=
  if ht : 0 < t then
    (InnerProductSpace.toDual ℂ H).symm (actualKernelL2Evaluation F R hNull hc hk x ht)
  else 0

theorem actualKernelL2Riesz_inner (x : I) {t : ℝ≥0} (ht : 0 < t) (f : H) :
    inner ℂ (actualKernelL2Riesz F R hNull hc hk t x) f =
      actualKernelL2Evaluation F R hNull hc hk x ht f := by
  rw [actualKernelL2Riesz, dite_eq_left ht, InnerProductSpace.toDual_symm_apply]

theorem actualKernelL2Riesz_const_time_continuous (t : ℝ≥0) (ht : 0 < t) :
    Continuous (actualKernelL2Riesz F R hNull hc hk t) := by
  have h := (InnerProductSpace.toDual ℂ H).symm.continuous.comp
    (actualKernelL2Evaluation_continuous F R hNull hc hk t ht)
  change Continuous (fun x : I => actualKernelL2Riesz F R hNull hc hk t x)
  simpa only [Function.comp_def, actualKernelL2Riesz, dite_eq_left ht] using h

theorem actualKernelL2Riesz_add (x : I) {s : ℝ≥0} (hs : 0 < s) (t : ℝ≥0) :
    actualKernelL2Riesz F R hNull hc hk (s+t) x =
      S t (actualKernelL2Riesz F R hNull hc hk s x) := by
  have hst : 0 < s+t := add_pos_of_pos_of_nonneg hs t.coe_nonneg
  apply ext_inner_right ℂ
  intro f
  rw [actualKernelL2Riesz_inner F R hNull hc hk x hst,
    actualKernelL2Evaluation_add F R hNull hc hk x hs t, ContinuousLinearMap.comp_apply,
    ← actualKernelL2Riesz_inner F R hNull hc hk x hs]
  have hSymm := (actualLifetimeL2Operator_selfAdjoint F R (fun N _ hN => hNull N hN) hc hk t).isSymmetric
  exact (hSymm _ _).symm

theorem actualKernelL2Riesz_eq_fixed_anchor (x : I) {s : ℝ≥0} (hs : 0 < s)
    {u : ℝ} (hu : (s : ℝ) ≤ u) :
    actualKernelL2Riesz F R hNull hc hk u.toNNReal x =
      T (u-(s : ℝ)) (actualKernelL2Riesz F R hNull hc hk s x) := by
  rw [← nnreal_add_sub_toNNReal s hu, actualKernelL2Riesz_add F R hNull hc hk x hs]

theorem actualKernelL2Riesz_continuousAt {z : ℝ × I} (hz : 0 < z.1) :
    ContinuousAt (fun w : ℝ × I => actualKernelL2Riesz F R hNull hc hk w.1.toNNReal w.2) z := by
  let s := (z.1/2).toNNReal
  have hsR : (s : ℝ) = z.1/2 := Real.coe_toNNReal _ (by positivity)
  have hs : 0 < s := Real.toNNReal_pos.mpr (by positivity)
  have hsz : (s : ℝ) < z.1 := by rw [hsR]; linarith
  have hsub : ContinuousAt (fun w : ℝ × I => w.1-(s : ℝ)) z :=
    (continuous_fst.sub continuous_const).continuousAt
  have hOp : ContinuousAt T (z.1-(s : ℝ)) :=
    (actualLifetimeL2Operator_hasDerivAt F R (fun N _ hN => hNull N hN) hc hk
      (sub_pos.mpr hsz)).continuousAt
  have hA : ContinuousAt (fun w : ℝ × I => T (w.1-(s : ℝ))) z := hOp.tendsto.comp hsub.tendsto
  have hB : ContinuousAt (fun w : ℝ × I => actualKernelL2Riesz F R hNull hc hk s w.2) z :=
    ((actualKernelL2Riesz_const_time_continuous F R hNull hc hk s hs).comp continuous_snd).continuousAt
  apply (hA.clm_apply hB).congr
  have hNear : ∀ᶠ w : ℝ × I in 𝓝 z, (s : ℝ) < w.1 :=
    continuous_fst.continuousAt.tendsto (Ioi_mem_nhds hsz)
  exact hNear.mono fun w hw => (actualKernelL2Riesz_eq_fixed_anchor F R hNull hc hk w.2 hs hw.le).symm

theorem actualKernelL2Riesz_time_derivative (x : I) {s : ℝ≥0} (hs : 0 < s)
    {u : ℝ} (hu : (s : ℝ) < u) :
    HasDerivAt (fun r : ℝ => actualKernelL2Riesz F R hNull hc hk r.toNNReal x)
      ((deriv T (u-(s : ℝ))) (actualKernelL2Riesz F R hNull hc hk s x)) u := by
  let ev : (H →L[ℂ] H) →L[ℝ] H :=
    (ContinuousLinearMap.apply ℂ H (actualKernelL2Riesz F R hNull hc hk s x)).restrictScalars ℝ
  have hT : HasDerivAt T (deriv T (u-(s : ℝ))) (u-(s : ℝ)) :=
    actualLifetimeL2Operator_hasDerivAt F R (fun N _ hN => hNull N hN) hc hk (sub_pos.mpr hu)
  have hSub : HasDerivAt (fun r : ℝ => r-(s : ℝ)) 1 u :=
    (hasDerivAt_id u).sub_const (s : ℝ)
  have hShift := hT.scomp_of_eq u hSub rfl
  have h := (ev.hasFDerivAt (x := T (u-(s : ℝ)))).comp_hasDerivAt u hShift
  simp only [one_smul] at h
  apply h.congr_of_eventuallyEq
  have hNear : ∀ᶠ r : ℝ in 𝓝 u, (s : ℝ) < r := Ioi_mem_nhds hu
  exact hNear.mono fun r hr => actualKernelL2Riesz_eq_fixed_anchor F R hNull hc hk x hs hr.le

end InterlacingDiffusions.Stochastic.ScalarStartLaw
