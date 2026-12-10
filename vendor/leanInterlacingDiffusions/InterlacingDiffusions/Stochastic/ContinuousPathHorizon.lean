module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonExtension
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! Consistent laws of continuous paths on integer horizons extend to the
canonical continuous path space. Consistency is literal restriction of
sample paths, with no moment or path regularity estimates required. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Preorder
open scoped NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

/-- Continuous paths up to and including the integer horizon. -/
abbrev Segment (E : Type*) [TopologicalSpace E] (n : ℕ) :=
  C(↥(Iic (n : ℝ≥0)), E)

section Topological

variable {E : Type*} [TopologicalSpace E]

/-- Literal restriction of an all-time path to one integer horizon. -/
def restrict (n : ℕ) (f : C(ℝ≥0, E)) : Segment E n :=
  f.restrict (Iic (n : ℝ≥0))

/-- Literal restriction from a larger integer horizon to a smaller one. -/
def truncate {m n : ℕ} (h : m ≤ n) (f : Segment E n) : Segment E m :=
  f.comp ⟨inclusion (Iic_subset_Iic.2 (Nat.cast_le.mpr h)), continuous_inclusion _⟩

@[simp]
theorem restrict_apply (n : ℕ) (f : C(ℝ≥0, E)) (t : Iic (n : ℝ≥0)) :
    restrict n f t = f t := rfl

@[simp]
theorem truncate_apply {m n : ℕ} (h : m ≤ n) (f : Segment E n) (t : Iic (m : ℝ≥0)) :
    truncate h f t = f ⟨t,t.property.trans (Nat.cast_le.mpr h)⟩ := rfl

@[simp]
theorem truncate_self {n : ℕ} (f : Segment E n) : truncate le_rfl f = f := by
  ext t
  rfl

theorem truncate_truncate {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (f : Segment E n) :
    truncate h₁ (truncate h₂ f) = truncate (h₁.trans h₂) f := by
  ext t
  rfl

@[simp]
theorem truncate_restrict {m n : ℕ} (h : m ≤ n) (f : C(ℝ≥0, E)) :
    truncate h (restrict n f) = restrict m f := by
  ext t
  rfl

/-- The paths of a sequence are coherent if every overlap agrees. -/
def Coherent (f : (n : ℕ) → Segment E n) : Prop :=
  ∀ m n (h : m ≤ n), truncate h (f n) = f m

/-- Evaluate a segment long enough to include the given time. -/
def patchAt (f : (n : ℕ) → Segment E n) (t : ℝ≥0) : E :=
  f ⌈t⌉₊ ⟨t,Nat.le_ceil t⟩

private theorem patchAt_eq {f : (n : ℕ) → Segment E n} (hf : Coherent f)
    {n : ℕ} {t : ℝ≥0} (ht : t ≤ n) :
    patchAt f t = f n ⟨t,ht⟩ := by
  have h := hf _ _ (Nat.ceil_le.2 ht)
  exact (congrArg (fun p : Segment E ⌈t⌉₊ => p ⟨t,Nat.le_ceil t⟩) h).symm

theorem continuous_patchAt {f : (n : ℕ) → Segment E n} (hf : Coherent f) :
    Continuous (patchAt f) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt t
  let g (u : ℝ≥0) := f n ⟨min u n,min_le_right _ _⟩
  have hg : Continuous g := (f n).continuous.comp <|
    (continuous_id.min continuous_const).subtype_mk _
  apply hg.continuousAt.congr_of_eventuallyEq
  filter_upwards [Iic_mem_nhds hn] with u hu
  dsimp [g]
  have hu' : u ≤ (n : ℝ≥0) := hu
  exact (patchAt_eq hf hu').trans (congrArg (f n) (Subtype.ext (min_eq_left hu').symm))

variable [Nonempty E]

/-- Glue a coherent family of integer-horizon paths. The arbitrary constant
value on incoherent inputs allows a total map on the ambient sequence space. -/
def patch (f : (n : ℕ) → Segment E n) : C(ℝ≥0, E) := by
  classical
  exact if h : Coherent f then ⟨patchAt f,continuous_patchAt h⟩
    else ContinuousMap.const _ (Classical.choice ‹Nonempty E›)

@[simp]
theorem restrict_patch {f : (n : ℕ) → Segment E n} (hf : Coherent f) (n : ℕ) :
    restrict n (patch f) = f n := by
  ext t
  rw [patch,dite_eq_left hf]
  exact patchAt_eq hf t.property

@[simp]
theorem patch_restrict (f : C(ℝ≥0, E)) : patch (fun n => restrict n f) = f := by
  have h : Coherent (fun n => restrict n f) := fun _ _ h => truncate_restrict h f
  ext t
  rw [patch,dite_eq_left h]
  rfl

end Topological

section Measurable

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

theorem isCompact_horizon (n : ℕ) : IsCompact (Iic (n : ℝ≥0)) := by
  have h : Iic (n : ℝ≥0) = Icc 0 (n : ℝ≥0) := by ext u; simp [zero_le]
  rw [h]
  exact isCompact_Icc

private instance segmentCompactSpace (n : ℕ) : CompactSpace (Iic (n : ℝ≥0)) :=
  isCompact_iff_compactSpace.mp (isCompact_horizon n)

@[fun_prop]
theorem measurable_restrict (n : ℕ) : Measurable (restrict (E := E) n) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  exact ContinuousMap.measurable_eval (t : ℝ≥0)

@[fun_prop]
theorem measurable_truncate {m n : ℕ} (h : m ≤ n) : Measurable (truncate (E := E) h) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  exact ContinuousMap.measurable_eval (⟨(t : ℝ≥0),t.property.trans (Nat.cast_le.mpr h)⟩ :
    Iic (n : ℝ≥0))

theorem measurableSet_coherent : MeasurableSet {f : (n : ℕ) → Segment E n | Coherent f} := by
  let good (m n : ℕ) (h : m ≤ n) : Set ((j : ℕ) → Segment E j) :=
    {f | truncate h (f n) = f m}
  have hEq : {f : (n : ℕ) → Segment E n | Coherent f} = ⋂ m, ⋂ n, ⋂ h : m ≤ n, good m n h := by
    ext f
    simp [good,Coherent]
  rw [hEq]
  exact MeasurableSet.iInter (fun m => MeasurableSet.iInter (fun n =>
    MeasurableSet.iInter (fun h => measurableSet_eq_fun
      ((measurable_truncate h).comp (measurable_pi_apply n)) (measurable_pi_apply m))))

variable [Nonempty E]

@[fun_prop]
theorem measurable_patch : Measurable (patch (E := E)) := by
  classical
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  have hEval : Measurable (fun f : (n : ℕ) → Segment E n => patchAt f t) :=
    (ContinuousMap.measurable_eval (⟨t,Nat.le_ceil t⟩ : Iic (↑⌈t⌉₊ : ℝ≥0))).comp
      (measurable_pi_apply ⌈t⌉₊)
  have he : (fun (f : (n : ℕ) → Segment E n) => patch f t) =
      fun f => if Coherent f then patchAt f t else Classical.choice ‹Nonempty E› := by
    funext f
    by_cases h : Coherent f <;> simp [patch,h]
  rw [he]
  exact Measurable.ite measurableSet_coherent hEval measurable_const

/-- The tuple of all earlier continuous restrictions of a single segment. -/
private def stack (n : ℕ) (f : Segment E n) : (i : Finset.Iic n) → Segment E i :=
  fun i => truncate (Finset.mem_Iic.mp i.property) f

private theorem measurable_stack (n : ℕ) : Measurable (stack (E := E) n) :=
  Measurable.of_eval fun _ => measurable_truncate _

/-- Finite measures on continuous paths are determined by the laws of their
literal integer-horizon restrictions. -/
theorem measure_eq_of_restrict_eq
    (P Q : Measure C(ℝ≥0, E)) [IsFiniteMeasure P]
    (h : ∀ n, P.map (restrict n) = Q.map (restrict n)) : P = Q := by
  let seq (f : C(ℝ≥0, E)) (n : ℕ) := restrict n f
  have hseq : Measurable seq := Measurable.of_eval measurable_restrict
  let project (I : Finset ℕ) (f : Segment E (I.sup id)) (i : I) :=
    truncate (show i.val ≤ I.sup id from Finset.le_sup (f := id) i.property) f
  have hproject (I : Finset ℕ) : Measurable (project I) :=
    Measurable.of_eval fun _ => measurable_truncate _
  let β (I : Finset ℕ) := (P.map (restrict (I.sup id))).map (project I)
  letI (I : Finset ℕ) : IsFiniteMeasure (β I) := by dsimp [β]; infer_instance
  have hMap (R : Measure C(ℝ≥0, E)) (I : Finset ℕ) :
      (R.map seq).map I.restrict = (R.map (restrict (I.sup id))).map (project I) := by
    have hComp : I.restrict ∘ seq = project I ∘ restrict (I.sup id) := by
      funext f i
      exact (truncate_restrict (Finset.le_sup (f := id) i.property) f).symm
    have hR : Measurable (I.restrict (π := Segment E)) :=
      Measurable.of_eval fun i => measurable_pi_apply i.val
    rw [Measure.map_map hR hseq,
      Measure.map_map (hproject I) (measurable_restrict _),hComp]
  have hP : IsProjectiveLimit (P.map seq) β := hMap P
  have hQ : IsProjectiveLimit (Q.map seq) β := by
    intro I
    rw [hMap Q I,← h (I.sup id)]
  have he := congrArg (fun R : Measure ((n : ℕ) → Segment E n) => R.map patch) (hP.unique hQ)
  have hComp : patch ∘ seq = id := funext patch_restrict
  simpa only [Measure.map_map measurable_patch hseq,hComp,Measure.map_id] using he

variable [CompleteSpace E]

/-- Consistent probability laws of continuous paths on integer horizons
have an all-time probability law on the canonical continuous path space. -/
theorem exists_measure_of_consistent_segments
    (μ : ∀ n : ℕ, Measure (Segment E n))
    [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ m n (h : m ≤ n), (μ n).map (truncate h) = μ m) :
    ∃ ν : Measure C(ℝ≥0, E), IsProbabilityMeasure ν ∧
      ∀ n, ν.map (restrict n) = μ n := by
  letI (n : ℕ) : Nonempty (Segment E n) := ⟨ContinuousMap.const _ (Classical.choice ‹Nonempty E›)⟩
  letI (n : ℕ) : StandardBorelSpace (Segment E n) := by
    letI : PolishSpace (Segment E n) := by constructor
    infer_instance
  let β (n : ℕ) := (μ n).map (stack n)
  letI (n : ℕ) : IsProbabilityMeasure (β n) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_stack n).aemeasurable).2 inferInstance
  have hβ (n : ℕ) : (β (n+1)).map (frestrictLe₂ n.le_succ) = β n := by
    have hComp : frestrictLe₂ n.le_succ ∘ stack (E := E) (n+1) =
        stack n ∘ truncate n.le_succ := by
      funext f i
      exact (truncate_truncate (Finset.mem_Iic.mp i.property) n.le_succ f).symm
    change ((μ (n+1)).map (stack (n+1))).map _ = (μ n).map (stack n)
    rw [Measure.map_map (measurable_frestrictLe₂ _) (measurable_stack _),hComp,
      ← Measure.map_map (measurable_stack n) (measurable_truncate n.le_succ),hμ]
  obtain ⟨Q,hQ,hLaw⟩ := exists_measure_nat_of_consistent_marginals β hβ
  letI : IsProbabilityMeasure Q := hQ
  have hCons (m n : ℕ) (h : m ≤ n) :
      ∀ᵐ q ∂Q, truncate h (q n) = q m := by
    let j : Finset.Iic n := ⟨n,Finset.mem_Iic.2 le_rfl⟩
    let i : Finset.Iic n := ⟨m,Finset.mem_Iic.2 h⟩
    let S : Set ((l : Finset.Iic n) → Segment E l) := {p | truncate h (p j) = p i}
    have hS : MeasurableSet S :=
      measurableSet_eq_fun ((measurable_truncate h).comp (measurable_pi_apply j)) (measurable_pi_apply i)
    have h₁ : ∀ᵐ p ∂β n, p ∈ S := by
      apply (ae_map_iff (measurable_stack n).aemeasurable hS).2
      exact Filter.Eventually.of_forall fun f => by
        change truncate h (truncate le_rfl f) = truncate h f
        rw [truncate_self]
    have h₂ : ∀ᵐ p ∂Q.map (frestrictLe n), p ∈ S := by rw [hLaw]; exact h₁
    exact (ae_map_iff (measurable_frestrictLe n).aemeasurable hS).1 h₂
  have hCoherent : ∀ᵐ q ∂Q, Coherent q :=
    ae_all_iff.mpr fun m => ae_all_iff.mpr fun n => ae_all_iff.mpr (hCons m n)
  refine ⟨Q.map patch,(Measure.isProbabilityMeasure_map_iff measurable_patch.aemeasurable).2 hQ,?_⟩
  intro n
  let i : Finset.Iic n := ⟨n,Finset.mem_Iic.2 le_rfl⟩
  have hEval : Q.map (fun q => q n) = μ n := by
    change Q.map ((fun p : (j : Finset.Iic n) → Segment E j => p i) ∘ frestrictLe n) = μ n
    rw [← Measure.map_map (measurable_pi_apply i) (measurable_frestrictLe n),hLaw]
    change ((μ n).map (stack n)).map (fun p => p i) = μ n
    rw [Measure.map_map (measurable_pi_apply i) (measurable_stack n)]
    have hComp : (fun p : (j : Finset.Iic n) → Segment E j => p i) ∘ stack n = id :=
      funext truncate_self
    rw [hComp,Measure.map_id]
  rw [Measure.map_map (measurable_restrict n) measurable_patch,← hEval]
  exact Measure.map_congr (hCoherent.mono fun _ h => restrict_patch h n)

end Measurable

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
