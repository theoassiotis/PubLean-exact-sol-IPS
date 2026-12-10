module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonFiniteLaw

/-! Compatible continuous laws started at positive times decreasing to
zero define a unique law on the open positive-time carrier. Continuity at
zero is a separate condition on that law. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Preorder
open scoped NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

/-- The time carrier of a continuous entrance path before its extension to zero. -/
abbrev PositiveTime := ↥(Ioi (0 : ℝ≥0))

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

section Topological

variable {E : Type*} [TopologicalSpace E]

/-- Shift the elapsed time of a continuous path. -/
def shift (d : ℝ≥0) (f : C(ℝ≥0,E)) : C(ℝ≥0,E) :=
  f.comp ⟨fun t => d + t, continuous_const.add continuous_id⟩

@[simp] theorem shift_apply (d : ℝ≥0) (f : C(ℝ≥0,E)) (t : ℝ≥0) :
    shift d f t = f (d+t) := rfl

@[simp] theorem shift_zero (f : C(ℝ≥0,E)) : shift 0 f = f := by
  ext t
  simp

theorem shift_shift (d e : ℝ≥0) (f : C(ℝ≥0,E)) : shift d (shift e f) = shift (e+d) f := by
  ext t
  simp only [shift_apply,add_assoc]

/-- Restrict an open positive-time path to a whole shifted tail. -/
def restrict (a : PositiveTime) (f : C(PositiveTime,E)) : C(ℝ≥0,E) :=
  f.comp ⟨fun t => ⟨a.val+t, a.property.trans_le (show a.val ≤ a.val+t from le_self_add)⟩,
    (continuous_const.add continuous_id).subtype_mk _⟩

@[simp] theorem restrict_apply (a : PositiveTime) (f : C(PositiveTime,E)) (t : ℝ≥0) :
    restrict a f t = f ⟨a.val+t, a.property.trans_le (show a.val ≤ a.val+t from le_self_add)⟩ := rfl

/-- Deterministic consistency of overlapping elapsed-time paths. -/
def Coherent (a : ℕ → ℝ≥0) (p : ℕ → C(ℝ≥0,E)) : Prop :=
  ∀ m n : ℕ, m ≤ n → shift (a m-a n) (p n) = p m

variable (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hLim : Tendsto a atTop (𝓝 0))

include hLim in
/-- A sequence tending to zero eventually starts before each positive time. -/
theorem exists_restart_lt (t : PositiveTime) : ∃ n, a n < t.val :=
  ((tendsto_order.mp hLim).2 _ t.property).exists

/-- Evaluate an elapsed tail whose starting time is below the given time. -/
def patchAt (p : ℕ → C(ℝ≥0,E)) (t : PositiveTime) : E :=
  let n := (exists_restart_lt a hLim t).choose
  p n (t.val-a n)

include hAnti in
private theorem eval_eq_of_le {p : ℕ → C(ℝ≥0,E)} (hp : Coherent a p)
    {m n : ℕ} (hmn : m ≤ n) {t : ℝ≥0} (ht : a m ≤ t) :
    p m (t-a m) = p n (t-a n) := by
  have h := congrArg (fun f : C(ℝ≥0,E) => f (t-a m)) (hp m n hmn).symm
  simpa only [shift_apply,add_comm (a m-a n),tsub_add_tsub_cancel ht (hAnti hmn)] using h

include hAnti in
private theorem patchAt_eq {p : ℕ → C(ℝ≥0,E)} (hp : Coherent a p)
    (t : PositiveTime) {n : ℕ} (ht : a n ≤ t.val) : patchAt a hLim p t = p n (t.val-a n) := by
  let m := (exists_restart_lt a hLim t).choose
  have hm : a m ≤ t.val := (exists_restart_lt a hLim t).choose_spec.le
  change p m (t.val-a m) = p n (t.val-a n)
  rcases le_total m n with h | h
  · exact eval_eq_of_le a hAnti hp h hm
  · exact (eval_eq_of_le a hAnti hp h ht).symm

include hAnti in
theorem continuous_patchAt {p : ℕ → C(ℝ≥0,E)} (hp : Coherent a p) :
    Continuous (patchAt a hLim p) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨n,hn⟩ := exists_restart_lt a hLim t
  have hc : Continuous (fun s : PositiveTime => p n (s.val-a n)) :=
    (p n).continuous.comp (continuous_subtype_val.sub continuous_const)
  apply hc.continuousAt.congr_of_eventuallyEq
  have ht : {s : PositiveTime | a n < s.val} ∈ 𝓝 t :=
    ((isOpen_Ioi.preimage continuous_subtype_val).mem_nhds hn)
  filter_upwards [ht] with s hs
  exact patchAt_eq a hAnti hLim hp s (show a n < s.val from hs).le

variable [Nonempty E]

/-- The continuous open-time path obtained by joining coherent tails.
Incoherent families are sent to a constant path. -/
def patch (p : ℕ → C(ℝ≥0,E)) : C(PositiveTime,E) := by
  classical
  exact if hp : Coherent a p then ⟨patchAt a hLim p,continuous_patchAt a hAnti hLim hp⟩
    else ContinuousMap.const _ (Classical.choice ‹Nonempty E›)

@[simp] theorem restrict_patch {p : ℕ → C(ℝ≥0,E)} (hp : Coherent a p)
    (n : ℕ) (hn : 0 < a n) : restrict ⟨a n,hn⟩ (patch a hAnti hLim p) = p n := by
  ext t
  rw [restrict_apply,patch,dite_eq_left hp]
  change patchAt a hLim p ⟨a n+t,_⟩ = _
  rw [patchAt_eq a hAnti hLim hp _ (show a n ≤ a n+t from le_self_add),add_tsub_cancel_left]

end Topological

section Measurable

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

@[fun_prop] theorem measurable_shift (d : ℝ≥0) : Measurable (shift (E := E) d) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (d+t)

@[fun_prop] theorem measurable_restrict (a : PositiveTime) : Measurable (restrict (E := E) a) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    ContinuousMap.measurable_eval
      (⟨a.val+t,a.property.trans_le (show a.val ≤ a.val+t from le_self_add)⟩ : PositiveTime)

theorem measurableSet_coherent (a : ℕ → ℝ≥0) :
    MeasurableSet {p : ℕ → C(ℝ≥0,E) | Coherent a p} := by
  let S (m n : ℕ) := {p : ℕ → C(ℝ≥0,E) | shift (a m-a n) (p n) = p m}
  have hS : {p : ℕ → C(ℝ≥0,E) | Coherent a p} = ⋂ m, ⋂ n, ⋂ _ : m ≤ n, S m n := by
    ext p
    simp [Coherent,S]
  rw [hS]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun n => MeasurableSet.iInter (fun _ : m ≤ n =>
    measurableSet_eq_fun ((measurable_shift _).comp (measurable_pi_apply n)) (measurable_pi_apply m))

variable (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hLim : Tendsto a atTop (𝓝 0))

@[fun_prop] theorem measurable_patch [Nonempty E] : Measurable (patch (E := E) a hAnti hLim) := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  let n := (exists_restart_lt a hLim t).choose
  have hm : Measurable (fun p : ℕ → C(ℝ≥0,E) => patchAt a hLim p t) :=
    (ContinuousMap.measurable_eval (t.val-a n)).comp (measurable_pi_apply n)
  have he : (fun p : ℕ → C(ℝ≥0,E) => patch a hAnti hLim p t) =
      fun p => if Coherent a p then patchAt a hLim p t else Classical.choice ‹Nonempty E› := by
    funext p
    by_cases hp : Coherent a p <;> simp [patch,hp]
  rw [he]
  exact Measurable.ite (measurableSet_coherent a) hm measurable_const

include hLim in
/-- The laws of the tails along a sequence decreasing to zero determine
a finite measure on the open positive-time path space. -/
theorem measure_eq_of_restrict_eq (hPos : ∀ n, 0 < a n)
    (P Q : Measure C(PositiveTime,E)) [IsFiniteMeasure P]
    (h : ∀ n, P.map (restrict ⟨a n,hPos n⟩) = Q.map (restrict ⟨a n,hPos n⟩)) : P = Q := by
  apply ContinuousPathHorizon.measure_eq_of_finite_evaluations_eq P Q
  intro I
  have he : ∀ᶠ n in atTop, ∀ i : I, a n < i.val.val :=
    eventually_all.mpr fun i => (tendsto_order.mp hLim).2 _ i.val.property
  obtain ⟨n,hn⟩ := he.exists
  let obs (f : C(ℝ≥0,E)) (i : I) := f (i.val.val-a n)
  have ho : Measurable obs := Measurable.of_eval fun i => ContinuousMap.measurable_eval _
  have hComp : obs ∘ restrict ⟨a n,hPos n⟩ = fun (f : C(PositiveTime,E)) (i : I) => f i.val := by
    funext f i
    change f ⟨a n+(i.val.val-a n),_⟩ = f i.val
    exact congrArg f (Subtype.ext (add_tsub_cancel_of_le (hn i).le))
  rw [← hComp,← Measure.map_map ho (measurable_restrict _),h,
    Measure.map_map ho (measurable_restrict _)]

private def stack (n : ℕ) (p : C(ℝ≥0,E)) : Finset.Iic n → C(ℝ≥0,E) :=
  fun i => shift (a i.val-a n) p

private theorem measurable_stack (n : ℕ) : Measurable (stack (E := E) a n) :=
  Measurable.of_eval fun _ => measurable_shift _

variable [Nonempty E] [CompleteSpace E]

include hAnti hLim in
set_option maxHeartbeats 1200000 in
/-- Probability laws of elapsed-time tails at a decreasing sequence of
positive times fit a continuous path law when they agree under shifts. -/
theorem exists_measure_of_consistent_tails (hPos : ∀ n, 0 < a n)
    (μ : ℕ → Measure C(ℝ≥0,E)) [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ m n : ℕ, m ≤ n → (μ n).map (shift (a m-a n)) = μ m) :
    ∃ ν : Measure C(PositiveTime,E), IsProbabilityMeasure ν ∧
      ∀ n, ν.map (restrict ⟨a n,hPos n⟩) = μ n := by
  let hNonempty : ∀ _ : ℕ, Nonempty C(ℝ≥0,E) :=
    fun _ => ⟨ContinuousMap.const _ (Classical.choice ‹Nonempty E›)⟩
  let β (n : ℕ) := (μ n).map (stack a n)
  let (n : ℕ) : IsProbabilityMeasure (β n) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_stack a n).aemeasurable).2 inferInstance
  have hComp {n m : ℕ} (hmn : m ≤ n) :
      frestrictLe₂ (π := fun _ => C(ℝ≥0,E)) hmn ∘ stack (E := E) a n =
        stack a m ∘ shift (a m-a n) := by
    funext p i
    have hi : i.val ≤ m := Finset.mem_Iic.mp i.property
    change shift (a i.val-a n) p = shift (a i.val-a m) (shift (a m-a n) p)
    rw [shift_shift,add_comm,tsub_add_tsub_cancel (hAnti hi) (hAnti hmn)]
  have hβ (n : ℕ) : (β (n+1)).map (frestrictLe₂ (π := fun _ => C(ℝ≥0,E)) n.le_succ) = β n := by
    change ((μ (n+1)).map (stack a (n+1))).map _ = (μ n).map (stack a n)
    rw [Measure.map_map (measurable_frestrictLe₂ _) (measurable_stack _ _),hComp n.le_succ,
      ← Measure.map_map (measurable_stack _ _) (measurable_shift _),hμ n (n+1) n.le_succ]
  obtain ⟨Q,hQ,hLaw⟩ := @exists_measure_nat_of_consistent_marginals (fun _ => C(ℝ≥0,E))
    inferInstance inferInstance hNonempty β (fun n => inferInstanceAs (IsProbabilityMeasure (β n))) hβ
  let : IsProbabilityMeasure Q := hQ
  have hCons (m n : ℕ) (hmn : m ≤ n) :
      ∀ᵐ p ∂Q, shift (a m-a n) (p n) = p m := by
    let j : Finset.Iic n := ⟨n,Finset.mem_Iic.2 le_rfl⟩
    let i : Finset.Iic n := ⟨m,Finset.mem_Iic.2 hmn⟩
    let S := {p : Finset.Iic n → C(ℝ≥0,E) | shift (a m-a n) (p j) = p i}
    have hS : MeasurableSet S := measurableSet_eq_fun
      ((measurable_shift _).comp (measurable_pi_apply j)) (measurable_pi_apply i)
    have h₁ : ∀ᵐ p ∂β n, p ∈ S := by
      apply (ae_map_iff (measurable_stack a n).aemeasurable hS).2
      exact Eventually.of_forall fun p => by
        change shift (a m-a n) (shift (a n-a n) p) = shift (a m-a n) p
        rw [tsub_self,shift_zero]
    have h₂ : ∀ᵐ p ∂Q.map (frestrictLe n), p ∈ S := by rw [hLaw]; exact h₁
    exact (ae_map_iff (measurable_frestrictLe n).aemeasurable hS).1 h₂
  have hCoherent : ∀ᵐ p ∂Q, Coherent a p :=
    ae_all_iff.mpr fun m => ae_all_iff.mpr fun n => ae_all_iff.mpr (hCons m n)
  refine ⟨Q.map (patch a hAnti hLim),
    (Measure.isProbabilityMeasure_map_iff (measurable_patch a hAnti hLim).aemeasurable).2 hQ,?_⟩
  intro n
  let i : Finset.Iic n := ⟨n,Finset.mem_Iic.2 le_rfl⟩
  have hEval : Q.map (fun p => p n) = μ n := by
    have hMe : Measurable (fun p : Finset.Iic n → C(ℝ≥0,E) => p i) := measurable_pi_apply i
    have hR : Measurable (frestrictLe (π := fun _ => C(ℝ≥0,E)) n) := measurable_frestrictLe n
    change Q.map ((fun p : Finset.Iic n → C(ℝ≥0,E) => p i) ∘ frestrictLe n) = μ n
    rw [← Measure.map_map hMe hR,hLaw]
    change ((μ n).map (stack a n)).map (fun p => p i) = μ n
    rw [Measure.map_map hMe (measurable_stack a n)]
    have he : (fun p : Finset.Iic n → C(ℝ≥0,E) => p i) ∘ stack a n = id := by
      funext p
      change shift (a n-a n) p = p
      rw [tsub_self,shift_zero]
    rw [he,Measure.map_id]
  rw [Measure.map_map (measurable_restrict _) (measurable_patch _ _ _),← hEval]
  exact Measure.map_congr (hCoherent.mono fun _ hp => restrict_patch a hAnti hLim hp n (hPos n))

end Measurable

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
