module

public import InterlacingDiffusions.Stochastic.PositiveTimeZeroLimit

/-! A continuous positive-time path with a limit at zero extends to its
prescribed initial value. The extension is a Borel map on a conull carrier. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {E : Type*}

section Continuity

variable [MetricSpace E]

/-- Attach a proposed initial value to the punctured path. -/
def atZero (z : E) (p : C(PositiveTime,E)) (t : ℝ≥0) : E :=
  if ht : 0 < t then p ⟨t,ht⟩ else z

@[simp] theorem atZero_zero (z : E) (p : C(PositiveTime,E)) : atZero z p 0 = z := by
  exact dite_eq_right (lt_irrefl (0 : ℝ≥0))

@[simp] theorem atZero_pos (z : E) (p : C(PositiveTime,E)) (t : PositiveTime) :
    atZero z p t.val = p t := dite_eq_left t.property

/-- The attachment is continuous precisely in the case used by the
entrance construction, when its punctured path converges to the value. -/
theorem continuous_atZero (z : E) (p : C(PositiveTime,E)) (h : Tendsto p zeroGerm (𝓝 z)) :
    Continuous (atZero z p) := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : 0 < s
  · let d := s/2
    have hd : 0 < d := div_pos hs (by norm_num)
    have hds : d < s := by
      exact_mod_cast half_lt_self (NNReal.coe_pos.mpr hs)
    let g (t : ℝ≥0) := p ⟨max t d,hd.trans_le (le_max_right _ _)⟩
    have hg : Continuous g := p.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)
    apply hg.continuousAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hds] with t ht
    have ht0 : 0 < t := hd.trans ht
    rw [atZero,dite_eq_left ht0]
    change p ⟨t,ht0⟩ = p ⟨max t d,_⟩
    apply congrArg p
    apply Subtype.ext
    change t = max t d
    have htd : d ≤ t := ht.le
    exact (max_eq_left htd).symm
  · have hs0 : s = 0 := le_antisymm (not_lt.mp hs) bot_le
    subst s
    rw [ContinuousAt,atZero_zero]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he := (Metric.tendsto_nhds.mp h) ε hε
    change {t : PositiveTime | dist (p t) z < ε} ∈ zeroGerm at he
    obtain ⟨U,hU,hSub⟩ := he
    filter_upwards [hU] with t ht
    by_cases ht0 : 0 < t
    · have hv := hSub (show (⟨t,ht0⟩ : PositiveTime) ∈ (Subtype.val : PositiveTime → ℝ≥0) ⁻¹' U from ht)
      rw [atZero,dite_eq_left ht0]
      exact hv
    · simpa only [atZero,dite_eq_right ht0,dist_self] using hε

end Continuity

section Measure

variable [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- The literal restriction of an all-time continuous path to positive times. -/
def puncture (p : C(ℝ≥0,E)) : C(PositiveTime,E) := p.restrict (Ioi 0)

@[fun_prop] theorem measurable_puncture : Measurable (puncture (E := E)) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval t.val

/-- Attach a measurable prescribed initial value, on the probability
space where the path has that right-hand limit. The original path is
preserved simultaneously at every positive time. -/
theorem exists_measurable_attach_zero
    (ν : Measure C(PositiveTime,E)) (z : C(PositiveTime,E) → E) (hz : Measurable z)
    (hLim : ∀ᵐ (p : C(PositiveTime,E)) ∂ν, Tendsto p zeroGerm (𝓝 (z p))) :
    ∃ F : C(PositiveTime,E) → C(ℝ≥0,E), Measurable F ∧
      (∀ p, F p 0 = z p) ∧ (∀ᵐ p ∂ν, puncture (F p) = p) := by
  classical
  obtain ⟨D,hD,hDm,hDzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hLim)
  have hGood (p : C(PositiveTime,E)) (hp : p ∉ D) : Tendsto p zeroGerm (𝓝 (z p)) := by
    by_contra h
    exact hp (hD h)
  let F (p : C(PositiveTime,E)) : C(ℝ≥0,E) :=
    if hp : p ∈ D then ContinuousMap.const _ (z p)
    else ⟨atZero (z p) p,continuous_atZero (z p) p (hGood p hp)⟩
  have hF : Measurable F := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have he : (fun p => F p t) = fun p => if p ∈ D then z p else atZero (z p) p t := by
      funext p
      by_cases hp : p ∈ D <;> simp [F,hp]
    rw [he]
    apply Measurable.ite hDm hz
    by_cases ht : 0 < t
    · have he' : (fun p : C(PositiveTime,E) => atZero (z p) p t) = (fun p => p (⟨t,ht⟩ : PositiveTime)) :=
        funext fun p => atZero_pos (z p) p ⟨t,ht⟩
      rw [he']
      exact ContinuousMap.measurable_eval _
    · have he' : (fun p : C(PositiveTime,E) => atZero (z p) p t) = z := funext fun _ => dite_eq_right ht
      rwa [he']
  refine ⟨F,hF,fun p => ?_,?_⟩
  · by_cases hp : p ∈ D <;> simp [F,hp]
  · have hAe : ∀ᵐ p ∂ν, p ∉ D := by
      apply ae_iff.mpr
      simpa only [not_not, ofPred_mem_eq] using hDzero
    filter_upwards [hAe] with p hp
    ext t
    simp only [puncture,F,dite_eq_right hp,ContinuousMap.restrict_apply,ContinuousMap.coe_mk,atZero_pos]

end Measure

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
