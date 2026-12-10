module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizon
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedWindowContacts

/-! Exact physical interval occupancy and regulator contact measures
follow from the canonical continuous horizon laws. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  {Q : Measure C(ℝ≥0,E)}
  (P : ℕ → Measure Ω)
  (Z : ℝ≥0 → Ω → E)
  (W : ∀ n : ℕ, Ω → Segment E n)
  (hW : ∀ (n : ℕ), ∀ᵐ ω ∂P n, ∀ t : Iic (n : ℝ≥0), W n ω t = Z t.val ω)
  (hLaw : ∀ (n : ℕ), IdentDistrib (W n) (restrict n) (P n) Q)

include W hW hLaw in
/-- Transport simultaneous membership in a measurable continuous-path
window condition. -/
theorem ae_all_time_mem_of_windows {A : Set E}
    (hA : ∀ n : ℕ, MeasurableSet {f : Segment E n | MapsTo f univ A})
    (hIn : ∀ (n : ℕ), ∀ᵐ ω ∂P n, ∀ t ≤ (n : ℝ≥0), Z t ω ∈ A) :
    ∀ᵐ f ∂Q, ∀ t : ℝ≥0, f t ∈ A := by
  have hInside (n : ℕ) : ∀ᵐ f ∂Q, ∀ t : Iic (n : ℝ≥0), f t.val ∈ A := by
    have hSource : ∀ᵐ ω ∂P n, MapsTo (W n ω) univ A := by
      filter_upwards [hW n,hIn n] with ω hw hi t _
      rw [hw t]
      exact hi t.val t.property
    exact ((hLaw n).ae_snd (hA n) hSource).mono fun f h t => h (mem_univ t)
  filter_upwards [ae_all_iff.mpr hInside] with f h t
  exact h ⌈t⌉₊ ⟨t,Nat.le_ceil t⟩

include W hW hLaw in
/-- Open physical state conditions valid on every full horizon hold
simultaneously at all times on the continuous canonical law. -/
theorem ae_all_time_in_open_of_windows (p : C(E,ℝ)) {J : Set ℝ} (hJ : IsOpen J)
    (hIn : ∀ (n : ℕ), ∀ᵐ ω ∂P n, ∀ t ≤ (n : ℝ≥0), p (Z t ω) ∈ J) :
    ∀ᵐ f ∂Q, ∀ t : ℝ≥0, p (f t) ∈ J := by
  refine ae_all_time_mem_of_windows P Z W hW hLaw (A := p ⁻¹' J) ?_ hIn
  intro n
  have : CompactSpace (Iic (n : ℝ≥0)) := by
    rw [← isCompact_iff_compactSpace]
    simpa only [Icc_bot] using (isCompact_Icc : IsCompact (Icc (⊥ : ℝ≥0) (n : ℝ≥0)))
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ
    (hJ.preimage p.continuous)).measurableSet

include W hW hLaw in
/-- Closed physical state conditions also hold simultaneously at all times. -/
theorem ae_all_time_in_closed_of_windows (p : C(E,ℝ)) {J : Set ℝ} (hJ : IsClosed J)
    (hIn : ∀ (n : ℕ), ∀ᵐ ω ∂P n, ∀ t ≤ (n : ℝ≥0), p (Z t ω) ∈ J) :
    ∀ᵐ f ∂Q, ∀ t : ℝ≥0, p (f t) ∈ J := by
  refine ae_all_time_mem_of_windows P Z W hW hLaw (A := p ⁻¹' J) ?_ hIn
  intro n
  exact (ContinuousMap.isClosed_setOfPred_mapsTo (hJ.preimage p.continuous) univ).measurableSet

/-- Nondecreasing canonical push coordinates retain the exact continuous
Stieltjes carrier. The default value is used on exceptional paths. -/
def canonicalPathRegulator (p : C(E,ℝ)) (f : C(ℝ≥0,E)) : StieltjesFunction ℝ≥0 := by
  classical
  exact if hm : Monotone (fun t => p (f t)) then
    ⟨fun t => p (f t),hm,fun _ => (p.continuous.comp f.continuous).continuousAt.continuousWithinAt⟩
  else 0

theorem canonicalPathRegulator_eq {p : C(E,ℝ)} {f : C(ℝ≥0,E)}
    (hm : Monotone (fun t => p (f t))) :
    (canonicalPathRegulator p f : ℝ≥0 → ℝ) = fun t => p (f t) := by
  rw [canonicalPathRegulator,dite_eq_left hm]

include W hW hLaw in
/-- The source push geometry on every window determines the literal
Stieltjes regulator on the canonical path law. -/
theorem ae_regulator_support_of_windows (push gap : C(E,ℝ))
    (hSource : ∀ (n : ℕ), ∀ᵐ ω ∂P n,
      push (Z 0 ω) = 0 ∧ MonotoneOn (fun t => push (Z t ω)) (Iic (n : ℝ≥0)) ∧
      ∀ s t, s ≤ t → t ≤ (n : ℝ≥0) → (∀ r ∈ Icc s t, gap (Z r ω) ≠ 0) →
        push (Z s ω) = push (Z t ω)) :
    ∀ᵐ f ∂Q, Monotone (fun t => push (f t)) ∧ push (f 0) = 0 ∧
      (∀ᵐ t ∂(canonicalPathRegulator push f).measure, gap (f t) = 0) := by
  have hWindow (n : ℕ) : ∀ᵐ f ∂Q, push (f 0) = 0 ∧
      Monotone (fun t : Iic (n : ℝ≥0) => push (f t.val)) ∧
      RegulatorWindowContact push gap (restrict n f) := by
    let zero : Iic (n : ℝ≥0) := ⟨0,mem_Iic.mpr zero_le⟩
    let A : Set (Segment E n) := {f | push (f zero) = 0 ∧
      Monotone (fun t : Iic (n : ℝ≥0) => push (f t)) ∧ RegulatorWindowContact push gap f}
    have h₀ : MeasurableSet {f : Segment E n | push (f zero) = 0} :=
      measurableSet_eq_fun (push.continuous.measurable.comp (ContinuousMap.measurable_eval zero))
        measurable_const
    have hA : MeasurableSet A := h₀.inter ((isClosed_setOf_monotone_window_regulator n push).measurableSet.inter
      (isClosed_setOf_regulatorWindowContact n push gap).measurableSet)
    have hFrom : ∀ᵐ ω ∂P n, W n ω ∈ A := by
      filter_upwards [hW n,hSource n] with ω hw h
      obtain ⟨hz,hm,hs⟩ := h
      refine ⟨(congrArg push (hw zero)).trans hz,?_ ,?_⟩
      · intro s t hst
        change push (W n ω s) ≤ push (W n ω t)
        rw [hw s,hw t]
        exact hm s.property t.property hst
      · intro s t hst hnc
        change push (W n ω s) = push (W n ω t)
        rw [hw s,hw t]
        apply hs s.val t.val hst t.property
        intro r hr
        let u : Iic (n : ℝ≥0) := ⟨r,hr.2.trans t.property⟩
        have hk : u ∈ Icc s t := ⟨hr.1,hr.2⟩
        have he : gap (W n ω u) ≠ 0 := hnc hk
        rw [hw u] at he
        exact he
    exact (hLaw n).ae_mem_snd hA hFrom
  filter_upwards [ae_all_iff.mpr hWindow] with f hf
  have hMono : Monotone (fun t => push (f t)) := by
    intro s t hst
    let n := ⌈t⌉₊
    have ht : t ≤ (n : ℝ≥0) := Nat.le_ceil t
    exact (hf n).2.1 (show (⟨s,hst.trans ht⟩ : Iic (n : ℝ≥0)) ≤ ⟨t,ht⟩ from hst)
  refine ⟨hMono,(hf 0).1,?_⟩
  have hR := canonicalPathRegulator_eq hMono
  have hPc : Continuous (canonicalPathRegulator push f) := by
    rw [hR]
    exact push.continuous.comp f.continuous
  refine ae_contact_of_stieltjes_eq_on_intervals _ hPc (gap.continuous.comp f.continuous) ?_
  intro s t hst hAway
  let n := ⌈t⌉₊
  have ht : t ≤ (n : ℝ≥0) := Nat.le_ceil t
  let l : Iic (n : ℝ≥0) := ⟨s,hst.trans ht⟩
  let u : Iic (n : ℝ≥0) := ⟨t,ht⟩
  have hN : MapsTo (restrict n f) (Icc l u) {x | gap x ≠ 0} := fun r hr => hAway r ⟨hr.1,hr.2⟩
  exact (congrFun hR s).trans (((hf n).2.2 l u hst hN).trans (congrFun hR t).symm)

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
