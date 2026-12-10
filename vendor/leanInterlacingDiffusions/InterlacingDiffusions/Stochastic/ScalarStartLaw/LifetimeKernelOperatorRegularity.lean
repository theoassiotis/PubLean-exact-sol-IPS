module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelL2
import Mathlib.Tactic

/-! Positive-time regularity of the literal operator time derivatives
using only the checked first derivative and the semigroup law. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "S" => actualLifetimeL2Operator F R hnull hc hk
local notation "T" => (fun r : ℝ => S (Real.toNNReal r))

theorem actualLifetimeL2Operator_real_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    T (s+t) = T s * T t := by
  change S (s+t).toNNReal = S s.toNNReal * S t.toNNReal
  rw [show (s+t).toNNReal = s.toNNReal + t.toNNReal from Real.toNNReal_add hs ht]
  exact actualLifetimeL2Operator_add F R hnull hc hk s.toNNReal t.toNNReal

theorem actualLifetimeL2Operator_deriv_add_left {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    deriv T (s+t) = T s * deriv T t := by
  have hAdd : HasDerivAt (fun u : ℝ => s+u) 1 t := (hasDerivAt_id t).const_add s
  have hT : HasDerivAt T (deriv T (s+t)) (s+t) :=
    actualLifetimeL2Operator_hasDerivAt F R hnull hc hk (add_pos_of_nonneg_of_pos hs ht)
  have hL := hT.scomp_of_eq t hAdd rfl
  have hR := (actualLifetimeL2Operator_hasDerivAt F R hnull hc hk ht).const_mul (T s)
  have hE : (fun u : ℝ => T (s+u)) =ᶠ[𝓝 t] (fun u => T s * T u) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact actualLifetimeL2Operator_real_add F R hnull hc hk hs (le_of_lt hu)
  simp only [one_smul] at hL
  exact hL.unique (hR.congr_of_eventuallyEq hE)

theorem actualLifetimeL2Operator_deriv_add_right {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    deriv T (s+t) = deriv T s * T t := by
  have hAdd : HasDerivAt (fun u : ℝ => u+t) 1 s := (hasDerivAt_id s).add_const t
  have hT : HasDerivAt T (deriv T (s+t)) (s+t) :=
    actualLifetimeL2Operator_hasDerivAt F R hnull hc hk (add_pos_of_pos_of_nonneg hs ht)
  have hL := hT.scomp_of_eq s hAdd rfl
  have hR := (actualLifetimeL2Operator_hasDerivAt F R hnull hc hk hs).mul_const (T t)
  have hE : (fun u : ℝ => T (u+t)) =ᶠ[𝓝 s] (fun u => T u * T t) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    exact actualLifetimeL2Operator_real_add F R hnull hc hk (le_of_lt hu) ht
  simp only [one_smul] at hL
  exact hL.unique (hR.congr_of_eventuallyEq hE)

theorem actualLifetimeL2Operator_deriv_continuousAt {t : ℝ} (ht : 0 < t) :
    ContinuousAt (deriv T) t := by
  let s := t/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hst : s < t := by dsimp [s]; linarith
  have hSub : ContinuousAt (fun u : ℝ => u-s) t :=
    (continuous_id.sub continuous_const).continuousAt
  have hT : ContinuousAt T (t-s) :=
    (actualLifetimeL2Operator_hasDerivAt F R hnull hc hk (sub_pos.mpr hst)).continuousAt
  have hA : ContinuousAt (fun u : ℝ => T (u-s)) t := hT.tendsto.comp hSub.tendsto
  apply (hA.mul continuousAt_const).congr
  filter_upwards [Ioi_mem_nhds hst] with u hu
  have hu' : s < u := hu
  change T (u-s) * deriv T s = deriv T u
  rw [← actualLifetimeL2Operator_deriv_add_left F R hnull hc hk (sub_nonneg.mpr hu'.le) hs,
    sub_add_cancel]

theorem actualLifetimeL2Operator_deriv_differentiableAt {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (deriv T) t := by
  let s := t/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hst : s < t := by dsimp [s]; linarith
  have hSub : HasDerivAt (fun u : ℝ => u-s) 1 t := (hasDerivAt_id t).sub_const s
  have hT : HasDerivAt T (deriv T (t-s)) (t-s) :=
    actualLifetimeL2Operator_hasDerivAt F R hnull hc hk (sub_pos.mpr hst)
  have hA : DifferentiableAt ℝ (fun u : ℝ => T (u-s)) t :=
    (hT.scomp_of_eq t hSub rfl).differentiableAt
  apply (hA.mul_const (deriv T s)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hst] with u hu
  have hu' : s < u := hu
  rw [← actualLifetimeL2Operator_deriv_add_left F R hnull hc hk (sub_nonneg.mpr hu'.le) hs,
    sub_add_cancel]

theorem actualLifetimeL2Operator_second_deriv_add_left {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    deriv (deriv T) (s+t) = T s * deriv (deriv T) t := by
  have hAdd : HasDerivAt (fun u : ℝ => s+u) 1 t := (hasDerivAt_id t).const_add s
  have hT : HasDerivAt (deriv T) (deriv (deriv T) (s+t)) (s+t) :=
    (actualLifetimeL2Operator_deriv_differentiableAt F R hnull hc hk
      (add_pos_of_nonneg_of_pos hs ht)).hasDerivAt
  have hL := hT.scomp_of_eq t hAdd rfl
  have hR := (actualLifetimeL2Operator_deriv_differentiableAt F R hnull hc hk ht).hasDerivAt.const_mul (T s)
  have hE : (fun u : ℝ => deriv T (s+u)) =ᶠ[𝓝 t] (fun u => T s * deriv T u) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact actualLifetimeL2Operator_deriv_add_left F R hnull hc hk hs hu
  simp only [one_smul] at hL
  exact hL.unique (hR.congr_of_eventuallyEq hE)

theorem actualLifetimeL2Operator_second_deriv_eq_prod {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    deriv (deriv T) (s+t) = deriv T s * deriv T t := by
  have hAdd : HasDerivAt (fun u : ℝ => u+t) 1 s := (hasDerivAt_id s).add_const t
  have hT : HasDerivAt (deriv T) (deriv (deriv T) (s+t)) (s+t) :=
    (actualLifetimeL2Operator_deriv_differentiableAt F R hnull hc hk (add_pos hs ht)).hasDerivAt
  have hL := hT.scomp_of_eq s hAdd rfl
  have hR := (actualLifetimeL2Operator_hasDerivAt F R hnull hc hk hs).mul_const (deriv T t)
  have hE : (fun u : ℝ => deriv T (u+t)) =ᶠ[𝓝 s] (fun u => T u * deriv T t) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    exact actualLifetimeL2Operator_deriv_add_left F R hnull hc hk (le_of_lt hu) ht
  simp only [one_smul] at hL
  exact hL.unique (hR.congr_of_eventuallyEq hE)

theorem actualLifetimeL2Operator_second_deriv_continuousAt {t : ℝ} (ht : 0 < t) :
    ContinuousAt (deriv (deriv T)) t := by
  let s := t/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hst : s < t := by dsimp [s]; linarith
  have hSub : ContinuousAt (fun u : ℝ => u-s) t :=
    (continuous_id.sub continuous_const).continuousAt
  have hT : ContinuousAt T (t-s) :=
    (actualLifetimeL2Operator_hasDerivAt F R hnull hc hk (sub_pos.mpr hst)).continuousAt
  have hA : ContinuousAt (fun u : ℝ => T (u-s)) t := hT.tendsto.comp hSub.tendsto
  have hC : ContinuousAt (fun _ : ℝ => deriv (deriv T) s) t := continuousAt_const
  apply (hA.mul hC).congr
  filter_upwards [Ioi_mem_nhds hst] with u hu
  have hu' : s < u := hu
  change T (u-s) * deriv (deriv T) s = deriv (deriv T) u
  rw [← actualLifetimeL2Operator_second_deriv_add_left F R hnull hc hk (sub_nonneg.mpr hu'.le) hs,
    sub_add_cancel]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
