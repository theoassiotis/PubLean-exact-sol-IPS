module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelRiesz
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelOperatorRegularity
import Mathlib.Tactic

/-! Continuous positive-time representatives of the actual speed-L²
semigroup and its positive-time operator derivative. -/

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

include hNull hc hk in
/-- The representative at every interior point, extended by zero off
the source interval. The statement of the backward equation is interior. -/
def actualKernelL2Action (t x : ℝ) (f : H) : ℂ := by
  classical
  exact if hx : x ∈ I then inner ℂ (actualKernelL2Riesz F R hNull hc hk t.toNNReal ⟨x,hx⟩) f
    else 0

local notation "A" => actualKernelL2Action F R hNull hc hk

theorem actualKernelL2Action_eq_evaluation {t x : ℝ} (ht : 0 < t) (hx : x ∈ I) (f : H) :
    A t x f = actualKernelL2Evaluation F R hNull hc hk ⟨x,hx⟩ (Real.toNNReal_pos.mpr ht) f := by
  rw [actualKernelL2Action, dite_eq_left hx, actualKernelL2Riesz_inner]

theorem actualKernelL2Action_of_notMem {t x : ℝ} (hx : x ∉ I) (f : H) :
    A t x f = 0 := by rw [actualKernelL2Action, dite_eq_right hx]

theorem actualKernelL2Action_ae {t : ℝ} (ht : 0 < t) (f : H) :
    (fun x => A t x f) =ᵐ[ν] T t f := by
  filter_upwards [(ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := c) (k := k) R) :
      ∀ᵐ x ∂scalarSpeedMeasure a b I c k, x ∈ I),
    actualLifetimeL2Operator_apply_ae F R (fun N _ hN => hNull N hN) hc hk t.toNNReal f] with x hx hK
  rw [actualKernelL2Action_eq_evaluation F R hNull hc hk ht hx,actualKernelL2Evaluation_apply]
  exact hK.symm

theorem actualKernelL2Action_eq_fixed_anchor {s : ℝ≥0} (hs : 0 < s)
    {t : ℝ} (ht : (s : ℝ) ≤ t) (x : ℝ) (f : H) :
    A t x f = A s x (T (t-(s : ℝ)) f) := by
  by_cases hx : x ∈ I
  · simp only [actualKernelL2Action,dite_eq_left hx,Real.toNNReal_coe]
    rw [actualKernelL2Riesz_eq_fixed_anchor F R hNull hc hk ⟨x,hx⟩ hs ht]
    have hSymm := (actualLifetimeL2Operator_selfAdjoint F R (fun N _ hN => hNull N hN) hc hk
      (t-(s : ℝ)).toNNReal).isSymmetric
    exact hSymm _ _
  · simp only [actualKernelL2Action_of_notMem F R hNull hc hk hx]

theorem actualKernelL2Action_continuousOn {t : ℝ} (ht : 0 < t) (f : H) :
    ContinuousOn (fun x => A t x f) I := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h := (actualKernelL2Evaluation_continuous F R hNull hc hk
    t.toNNReal (Real.toNNReal_pos.mpr ht)).clm_apply (show Continuous (fun _ : I => f) from continuous_const)
  exact h.congr fun x => (actualKernelL2Action_eq_evaluation F R hNull hc hk ht x.property f).symm

theorem actualKernelL2Action_hasDerivAt_fixed_anchor {s : ℝ≥0} (hs : 0 < s)
    {t : ℝ} (ht : (s : ℝ) < t) (x : ℝ) (f : H) :
    HasDerivAt (fun r => A r x f) (A s x ((deriv T (t-(s : ℝ))) f)) t := by
  by_cases hx : x ∈ I
  · let L := actualKernelL2Evaluation F R hNull hc hk (⟨x,hx⟩ : I) hs
    let ev : (H →L[ℂ] H) →L[ℝ] ℂ :=
      (L.comp (ContinuousLinearMap.apply ℂ H f)).restrictScalars ℝ
    have hSub : HasDerivAt (fun r : ℝ => r-(s : ℝ)) 1 t :=
      (hasDerivAt_id t).sub_const (s : ℝ)
    have hT : HasDerivAt T (deriv T (t-(s : ℝ))) (t-(s : ℝ)) :=
      actualLifetimeL2Operator_hasDerivAt F R (fun N _ hN => hNull N hN) hc hk (sub_pos.mpr ht)
    have hShift := hT.scomp_of_eq t hSub rfl
    have h := (ev.hasFDerivAt (x := T (t-(s : ℝ)))).comp_hasDerivAt t hShift
    simp only [one_smul] at h
    have hsR := NNReal.coe_pos.mpr hs
    have hEq (g : H) : A s x g = L g := by
      simpa only [Real.toNNReal_coe] using actualKernelL2Action_eq_evaluation F R hNull hc hk hsR hx g
    rw [hEq]
    apply h.congr_of_eventuallyEq
    have hNear : ∀ᶠ r : ℝ in 𝓝 t, (s : ℝ) < r := Ioi_mem_nhds ht
    filter_upwards [hNear] with r hr
    exact (actualKernelL2Action_eq_fixed_anchor F R hNull hc hk hs hr.le x f).trans (hEq _)
  · simp only [actualKernelL2Action_of_notMem F R hNull hc hk hx]
    exact hasDerivAt_const t 0

theorem actualKernelL2Action_time_deriv_eq_fixed_anchor {s : ℝ≥0} (hs : 0 < s)
    {t : ℝ} (ht : (s : ℝ) < t) (x : ℝ) (f : H) :
    deriv (fun r => A r x f) t = A s x ((deriv T (t-(s : ℝ))) f) :=
  (actualKernelL2Action_hasDerivAt_fixed_anchor F R hNull hc hk hs ht x f).deriv

theorem actualKernelL2Action_time_deriv_ae {t : ℝ} (ht : 0 < t) (f : H) :
    (fun x => deriv (fun r => A r x f) t) =ᵐ[ν] (deriv T t) f := by
  let s := (t/2).toNNReal
  have hs : 0 < s := Real.toNNReal_pos.mpr (by positivity)
  have hsR : (s : ℝ) = t/2 := Real.coe_toNNReal _ (by positivity)
  have hst : (s : ℝ) < t := by rw [hsR]; linarith
  have he : deriv T t = T s * deriv T (t-(s : ℝ)) := by
    have he' := actualLifetimeL2Operator_deriv_add_left F R (fun N _ hN => hNull N hN) hc hk
      s.coe_nonneg (sub_pos.mpr hst)
    rw [show (s : ℝ)+(t-(s : ℝ)) = t by ring] at he'
    exact he'
  filter_upwards [actualKernelL2Action_ae F R hNull hc hk (NNReal.coe_pos.mpr hs)
    ((deriv T (t-(s : ℝ))) f)] with x hx
  rw [actualKernelL2Action_time_deriv_eq_fixed_anchor F R hNull hc hk hs hst,he]
  exact hx

theorem actualKernelL2Action_time_deriv_continuousOn {t : ℝ} (ht : 0 < t) (f : H) :
    ContinuousOn (fun x => deriv (fun r => A r x f) t) I := by
  let s := (t/2).toNNReal
  have hs : 0 < s := Real.toNNReal_pos.mpr (by positivity)
  have hsR : (s : ℝ) = t/2 := Real.coe_toNNReal _ (by positivity)
  have hst : (s : ℝ) < t := by rw [hsR]; linarith
  simp_rw [actualKernelL2Action_time_deriv_eq_fixed_anchor F R hNull hc hk hs hst]
  exact actualKernelL2Action_continuousOn F R hNull hc hk (NNReal.coe_pos.mpr hs) _

end InterlacingDiffusions.Stochastic.ScalarStartLaw
