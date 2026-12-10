module

public import ExactSolIPS.GapInclusionExclusion

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Topology NNReal

namespace ExactSolIPS
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Physical sites of the triangular signed array, with source row sizes `1,…,N`. -/
abbrev ReflectedArraySite (N : ℕ) := Σ j : Fin N, Fin (j.val + 1)

abbrev ReflectedArray (N : ℕ) := ReflectedArraySite N → ℝ

/-- Only sites on the selected rows are used in the finite gap expansion. -/
abbrev ReflectedSelectedSite {N M : ℕ} (n : Fin M ↪o Fin N) :=
  Σ j : Fin M, Fin ((n j).val + 1)

/-- Rightmost row edge for (3), leftmost row edge for (5). -/
def reflectedArrayEdge {N : ℕ} (d : Direction) (A : ReflectedArray N) : Fin N → ℝ :=
  fun j => match d with
    | .up => A ⟨j, Fin.last j.val⟩
    | .down => A ⟨j, 0⟩

/-- Only weak row ordering is needed to identify a gap with an edge event. -/
def ReflectedArrayOrdered {N : ℕ} (A : ReflectedArray N) : Prop :=
  ∀ j, Monotone (fun a : Fin (j.val + 1) => A ⟨j, a⟩)

/-- The exact weak inequalities of the observed event. -/
def reflectedEdgeConstraint {N M : ℕ} (d : Direction) (n : Fin M ↪o Fin N)
    (z : Fin M → ℝ) : Set (Fin N → ℝ) :=
  {v | ∀ j, match d with | .up => v (n j) ≤ z j | .down => z j ≤ v (n j)}

theorem measurableSet_reflectedEdgeConstraint {N M : ℕ} (d : Direction)
    (n : Fin M ↪o Fin N) (z : Fin M → ℝ) :
    MeasurableSet (reflectedEdgeConstraint d n z) := by
  cases d
  · change MeasurableSet {v : Fin N → ℝ | ∀ j, v (n j) ≤ z j}
    convert (MeasurableSet.iInter fun j => measurableSet_le
      (measurable_pi_apply (n j) : Measurable (fun v : Fin N → ℝ => v (n j)))
      (measurable_const : Measurable (fun _ : Fin N → ℝ => z j))) using 1
    ext v
    simp only [mem_iInter, mem_ofPred_eq]
  · change MeasurableSet {v : Fin N → ℝ | ∀ j, z j ≤ v (n j)}
    convert (MeasurableSet.iInter fun j => measurableSet_le
      (measurable_const : Measurable (fun _ : Fin N → ℝ => z j))
      (measurable_pi_apply (n j) : Measurable (fun v : Fin N → ℝ => v (n j)))) using 1
    ext v
    simp only [mem_iInter, mem_ofPred_eq]

/-- The cutoff attached to each physical point of a selected row. -/
def reflectedArrayWeight {N M : ℕ} (d : Direction) (n : Fin M ↪o Fin N)
    (z : Fin M → ℝ) (A : ReflectedArray N) (a : ReflectedSelectedSite n) : ℝ :=
  cutoff d z (a.1, A ⟨n a.1, a.2⟩)

theorem reflectedArrayWeight_zero_or_one {N M : ℕ} (d : Direction)
    (n : Fin M ↪o Fin N) (z : Fin M → ℝ) (A : ReflectedArray N)
    (a : ReflectedSelectedSite n) :
    reflectedArrayWeight d n z A a = 0 ∨ reflectedArrayWeight d n z A a = 1 := by
  cases d <;> simp only [reflectedArrayWeight, cutoff] <;> split_ifs <;> simp

theorem measurable_reflectedArrayWeight {N M : ℕ} (d : Direction)
    (n : Fin M ↪o Fin N) (z : Fin M → ℝ) (a : ReflectedSelectedSite n) :
    Measurable (fun A : ReflectedArray N => reflectedArrayWeight d n z A a) := by
  cases d
  · change Measurable (fun A : ReflectedArray N =>
      if z a.1 < A ⟨n a.1, a.2⟩ then (1 : ℝ) else 0)
    exact measurable_const.ite
      (measurableSet_lt measurable_const (measurable_pi_apply (⟨n a.1, a.2⟩ : ReflectedArraySite N)))
      measurable_const
  · change Measurable (fun A : ReflectedArray N =>
      if A ⟨n a.1, a.2⟩ < z a.1 then (1 : ℝ) else 0)
    exact measurable_const.ite
      (measurableSet_lt (measurable_pi_apply (⟨n a.1, a.2⟩ : ReflectedArraySite N)) measurable_const)
      measurable_const

/-- No selected array point lies beyond its cutoff exactly when the selected
rightmost/leftmost edges satisfy their weak observed inequalities. -/
theorem reflectedArrayWeight_all_zero_iff {N M : ℕ} (d : Direction)
    (n : Fin M ↪o Fin N) (z : Fin M → ℝ) (A : ReflectedArray N)
    (hA : ReflectedArrayOrdered A) :
    (∀ a : ReflectedSelectedSite n, reflectedArrayWeight d n z A a = 0) ↔
      reflectedArrayEdge d A ∈ reflectedEdgeConstraint d n z := by
  cases d
  · constructor
    · intro h j
      have hj := h ⟨j, Fin.last (n j).val⟩
      have hnot : ¬z j < A ⟨n j, Fin.last (n j).val⟩ := by
        simpa only [reflectedArrayWeight, cutoff, ite_eq_right_iff, one_ne_zero, or_false] using hj
      exact le_of_not_gt hnot
    · intro h a
      have he : A ⟨n a.1, a.2⟩ ≤ A ⟨n a.1, Fin.last (n a.1).val⟩ :=
        hA _ (Fin.le_last _)
      have hb : A ⟨n a.1, Fin.last (n a.1).val⟩ ≤ z a.1 := h a.1
      simp only [reflectedArrayWeight, cutoff, ite_eq_right (not_lt.mpr (he.trans hb))]
  · constructor
    · intro h j
      have hj := h ⟨j, 0⟩
      have hnot : ¬A ⟨n j, 0⟩ < z j := by
        simpa only [reflectedArrayWeight, cutoff, ite_eq_right_iff, one_ne_zero, or_false] using hj
      exact le_of_not_gt hnot
    · intro h a
      have he : A ⟨n a.1, 0⟩ ≤ A ⟨n a.1, a.2⟩ := hA _ (Fin.zero_le _)
      have hb : z a.1 ≤ A ⟨n a.1, 0⟩ := h a.1
      simp only [reflectedArrayWeight, cutoff, ite_eq_right (not_lt.mpr (hb.trans he))]

/-- The finite point-gap product equals the edge-event indicator, including
points exactly on a cutoff. No collision-null-set argument is used. -/
theorem reflectedArrayGap_eq_edgeIndicator {N M : ℕ} (d : Direction)
    (n : Fin M ↪o Fin N) (z : Fin M → ℝ) (A : ReflectedArray N)
    (hA : ReflectedArrayOrdered A) :
    (∏ a : ReflectedSelectedSite n, (1 - reflectedArrayWeight d n z A a)) =
      (reflectedEdgeConstraint d n z).indicator (fun _ => (1 : ℝ)) (reflectedArrayEdge d A) := by
  classical
  by_cases h : reflectedArrayEdge d A ∈ reflectedEdgeConstraint d n z
  · rw [indicator_of_mem h]
    have hw := (reflectedArrayWeight_all_zero_iff d n z A hA).mpr h
    apply Finset.prod_eq_one
    intro a _
    rw [hw a, sub_zero]
  · rw [indicator_of_notMem h]
    have hw : ¬∀ a : ReflectedSelectedSite n, reflectedArrayWeight d n z A a = 0 :=
      fun hh => h ((reflectedArrayWeight_all_zero_iff d n z A hA).mp hh)
    obtain ⟨a, ha⟩ := not_forall.mp hw
    have ha1 := (reflectedArrayWeight_zero_or_one d n z A a).resolve_left ha
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [ha1, sub_self])

/-- The reusable signed edge-marginal identity. Its tests are all Borel sets
of the full edge vector; it asserts integrability as well as equality with
the independently specified reflected-process law. It contains no Fredholm
series or selected gap conclusion. -/
def HasReflectedEdgeMarginal {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure (ReflectedArray N)) (ρ : ReflectedArray N → ℝ)
    (d : Direction) (P : Process Ω N) (t : ℝ≥0) : Prop :=
  ∀ B : Set (Fin N → ℝ), MeasurableSet B →
    Integrable (fun A => ρ A * B.indicator (fun _ => (1 : ℝ)) (reflectedArrayEdge d A)) μ ∧
      (P.law (P.path t ⁻¹' B)).toReal =
        ∫ A, ρ A * B.indicator (fun _ => (1 : ℝ)) (reflectedArrayEdge d A) ∂μ

theorem HasReflectedEdgeMarginal.integrable_density
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {μ : Measure (ReflectedArray N)} {ρ : ReflectedArray N → ℝ}
    {d : Direction} {P : Process Ω N} {t : ℝ≥0}
    (hEdge : HasReflectedEdgeMarginal μ ρ d P t) : Integrable ρ μ := by
  simpa only [indicator_univ, mul_one] using (hEdge univ MeasurableSet.univ).1

/-- Bounded measurable cutoff tests are integrable against the signed array
density. This follows from the marginal identity's integrable total mass. -/
theorem integrable_reflectedArray_tuple_test {N M : ℕ} (d : Direction)
    (n : Fin M ↪o Fin N) (z : Fin M → ℝ)
    (μ : Measure (ReflectedArray N)) (ρ : ReflectedArray N → ℝ)
    (hρ : Integrable ρ μ) (k : ℕ) (e : Fin k ↪ ReflectedSelectedSite n) :
    Integrable (fun A => ρ A * ∏ i, reflectedArrayWeight d n z A (e i)) μ := by
  apply hρ.mul_bdd
    (Finset.measurable_prod _ (fun i _ => measurable_reflectedArrayWeight d n z (e i))).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro A
  rw [norm_prod]
  calc
    (∏ i : Fin k, ‖reflectedArrayWeight d n z A (e i)‖) ≤ ∏ _i : Fin k, (1 : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      rcases reflectedArrayWeight_zero_or_one d n z A (e i) with h | h <;> simp [h]
    _ = 1 := by simp

/-- Source array support is only needed where its signed density is nonzero. -/
def ReflectedArrayDensitySupported {N : ℕ} (μ : Measure (ReflectedArray N))
    (ρ : ReflectedArray N → ℝ) : Prop :=
  ∀ᵐ A ∂μ, ρ A ≠ 0 → ReflectedArrayOrdered A

/-- The process event is the selected edge constraint pulled back
through the actual process coordinate map, with the same weak inequalities. -/
theorem observedEvent_eq_edgeConstraint_preimage
    {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} (d : Direction) (P : Process Ω N)
    (t : ℝ≥0) (n : Fin M ↪o Fin N) (z : Fin M → ℝ) :
    observedEvent d P t n z = P.path t ⁻¹' reflectedEdgeConstraint d n z := rfl

/-- The rightmost/leftmost edge marginal turns the finite array-gap integral
into exactly `eventProbability`, as used in Theorems 1.3 and 1.5. -/
theorem reflectedArrayGap_integral_eq_eventProbability
    {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} (d : Direction) (P : Process Ω N)
    (t : ℝ≥0) (n : Fin M ↪o Fin N) (z : Fin M → ℝ)
    (μ : Measure (ReflectedArray N)) (ρ : ReflectedArray N → ℝ)
    (hSupport : ReflectedArrayDensitySupported μ ρ)
    (hEdge : HasReflectedEdgeMarginal μ ρ d P t) :
    (∫ A, ρ A * ∏ a : ReflectedSelectedSite n,
      (1 - reflectedArrayWeight d n z A a) ∂μ) = eventProbability d P t n z := by
  rw [eventProbability, observedEvent_eq_edgeConstraint_preimage,
    (hEdge (reflectedEdgeConstraint d n z) (measurableSet_reflectedEdgeConstraint d n z)).2]
  apply integral_congr_ae
  filter_upwards [hSupport] with A hA
  by_cases hρ : ρ A = 0
  · simp [hρ]
  · rw [reflectedArrayGap_eq_edgeIndicator d n z A (hA hρ)]

/-- The explicit reusable factorial-measure premise for the selected physical
rows. Its minors use the two-sided cutoff kernel and the selected
order embedding, without reversing the labels for the down-going model. -/
def HasReflectedCutoffFactorialIdentities {N M : ℕ} (I : Interval) (d : Direction)
    (n : Fin M ↪o Fin N) (z : Fin M → ℝ)
    (μ : Measure (ReflectedArray N)) (ρ : ReflectedArray N → ℝ)
    (K : (Fin N × ℝ) → (Fin N × ℝ) → ℝ) : Prop :=
  HasFiniteFactorialMomentIdentities μ ρ (reflectedArrayWeight d n z) I
    (cutoffKernel d n z K)

/-- Finite signed-array inclusion-exclusion proves the exact Fredholm-series
conclusion of either reflected theorem from the marginal and factorial inputs. -/
theorem hasFredholmValue_reflectedEvent_of_array
    {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} (I : Interval) (d : Direction)
    (P : Process Ω N) (t : ℝ≥0) (n : Fin M ↪o Fin N) (z : Fin M → ℝ)
    (K : (Fin N × ℝ) → (Fin N × ℝ) → ℝ)
    (μ : Measure (ReflectedArray N)) (ρ : ReflectedArray N → ℝ)
    (hSupport : ReflectedArrayDensitySupported μ ρ)
    (hEdge : HasReflectedEdgeMarginal μ ρ d P t)
    (hFactorial : HasReflectedCutoffFactorialIdentities I d n z μ ρ K) :
    HasFredholmValue I (cutoffKernel d n z K) (eventProbability d P t n z) := by
  have h := hasFredholmValue_of_finite_factorial_moments μ ρ
    (reflectedArrayWeight d n z) I (cutoffKernel d n z K)
    (integrable_reflectedArray_tuple_test d n z μ ρ hEdge.integrable_density) hFactorial
  rwa [reflectedArrayGap_integral_eq_eventProbability d P t n z μ ρ hSupport hEdge] at h

/-- Existence of an ordered signed-array representation with the two distinct
source obligations exposed: its process edge marginal and its cutoff factorial
measures. There is no assumed value or convergence of a Fredholm series. -/
def HasReflectedGapInputs {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (I : Interval) (d : Direction) (P : Process Ω N) (t : ℝ≥0)
    (n : Fin M ↪o Fin N) (z : Fin M → ℝ)
    (K : (Fin N × ℝ) → (Fin N × ℝ) → ℝ) : Prop :=
  ∃ (μ : Measure (ReflectedArray N)) (ρ : ReflectedArray N → ℝ),
    ReflectedArrayDensitySupported μ ρ ∧ HasReflectedEdgeMarginal μ ρ d P t ∧
      HasReflectedCutoffFactorialIdentities I d n z μ ρ K

theorem hasFredholmValue_reflectedEvent_of_gapInputs
    {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} (I : Interval) (d : Direction)
    (P : Process Ω N) (t : ℝ≥0) (n : Fin M ↪o Fin N) (z : Fin M → ℝ)
    (K : (Fin N × ℝ) → (Fin N × ℝ) → ℝ)
    (hInputs : HasReflectedGapInputs I d P t n z K) :
    HasFredholmValue I (cutoffKernel d n z K) (eventProbability d P t n z) := by
  obtain ⟨μ, ρ, hSupport, hEdge, hFactorial⟩ := hInputs
  exact hasFredholmValue_reflectedEvent_of_array I d P t n z K μ ρ hSupport hEdge hFactorial

/-- The upstream signed-array construction needed for the reflected principal
theorems. The standing assumptions, weak starting chamber, positive time,
interior cutoffs and selected increasing order embedding are exactly those
of the targets. The array statements themselves remain premises. -/
def HasReflectedGapModels (d : Direction) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {N M : ℕ}, 0 < N → 0 < M →
    ∀ (I : Interval) (C₀ : Coefficients), Standing I C₀ N →
    ∀ (p : LevelTransitions I C₀ N) (x : Fin N → ℝ), d.chamber I x →
    ∀ (P : Process Ω N), IsReflected d I C₀ x P →
    ∀ (t : ℝ≥0), 0 < t → ∀ (n : Fin M ↪o Fin N) (z : Fin M → ℝ),
      (∀ j, z j ∈ I.carrier) →
      HasReflectedGapInputs I d P t n z (reflectedKernel p x t)

/-- Exact Theorem 1.3 assembly from the reusable signed-array premises. -/
theorem theorem1_3_of_reflectedGapModels (hModels : HasReflectedGapModels.{u} .up) : Theorem1_3.{u} := by
  intro Ω _ N M hN hM I C₀ hStanding p x hx P hP t ht n z hz
  exact hasFredholmValue_reflectedEvent_of_gapInputs I .up P t n z (reflectedKernel p x t)
    (hModels hN hM I C₀ hStanding p x hx P hP t ht n z hz)

/-- Exact Theorem 1.5 assembly, preserving its reversed weak event inequality. -/
theorem theorem1_5_of_reflectedGapModels (hModels : HasReflectedGapModels.{u} .down) : Theorem1_5.{u} := by
  intro Ω _ N M hN hM I C₀ hStanding p x hx P hP t ht n z hz
  exact hasFredholmValue_reflectedEvent_of_gapInputs I .down P t n z (reflectedKernel p x t)
    (hModels hN hM I C₀ hStanding p x hx P hP t ht n z hz)

end
end ExactSolIPS
