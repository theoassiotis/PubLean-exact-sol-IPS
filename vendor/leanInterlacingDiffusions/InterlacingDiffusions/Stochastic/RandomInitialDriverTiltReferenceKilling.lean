module

public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltStrictSupport
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Process.Adapted

/-! Transfer an actual future path restart law to the process killed on
first leaving an open set. The survival test is on the full closed prefix. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic

/-- Restrict a future-path kernel to a survival event and evaluate its
surviving path at the terminal observation. -/
def killedFuturePathKernel {E C : Type*} [MeasurableSpace E] [MeasurableSpace C]
    (K : Kernel E C) [IsSFiniteKernel K] (D : Set C) (f : C → E) : Kernel E E :=
  (K.withDensity (fun _ => D.indicator 1)).map f

theorem killedFuturePathKernel_apply {E C : Type*} [MeasurableSpace E] [MeasurableSpace C]
    (K : Kernel E C) [IsSFiniteKernel K] {D : Set C} (hD : MeasurableSet D)
    {f : C → E} (hf : Measurable f) (x : E) :
    killedFuturePathKernel K D f x = ((K x).restrict D).map f := by
  have hw : Measurable (Function.uncurry (fun _ : E => D.indicator (1 : C → ℝ≥0∞))) :=
    (measurable_const.indicator hD).comp measurable_snd
  rw [killedFuturePathKernel, Kernel.map_apply _ hf, Kernel.withDensity_apply _ hw,
    withDensity_indicator_one hD]

/-- A conditional path restart can be restricted by any Borel path event
before reading out the terminal observable. -/
theorem map_restrict_eq_comp_killedFuturePathKernel {Ω E C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace C]
    (P : Measure Ω) (A : Set Ω) (X : Ω → E) (W : Ω → C) (hW : Measurable W)
    (K : Kernel E C) [IsSFiniteKernel K]
    (hRestart : (P.restrict A).map W = K ∘ₘ (P.restrict A).map X)
    {D : Set C} (hD : MeasurableSet D) {f : C → E} (hf : Measurable f) :
    (P.restrict (A ∩ W ⁻¹' D)).map (f ∘ W) =
      killedFuturePathKernel K D f ∘ₘ (P.restrict A).map X := by
  have hw : Measurable (D.indicator (1 : C → ℝ≥0∞)) := measurable_const.indicator hD
  rw [inter_comm, ← Measure.restrict_restrict (hW hD), ← Measure.map_map hf hW,
    ← Measure.restrict_map hW hD, hRestart, ← withDensity_indicator_one hD, Measure.withDensity_comp hw]
  rw [← Measure.deterministic_comp_eq_map hf, Measure.comp_assoc, Kernel.deterministic_comp_eq_map hf]
  rfl

/-- Read out a killed transition in physical coordinates. The inverse
is used only on the earlier alive measure. -/
theorem killedTransition_map_of_inverse_on_earlier_law {Ω E X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace X]
    (P₀ P₁ : Measure Ω) (u v : Ω → E) (hu : Measurable u) (hv : Measurable v)
    (K : Kernel E E) (hStep : P₁.map v = K ∘ₘ P₀.map u)
    (g : E → X) (hg : Measurable g) (f : X → E) (hf : Measurable f)
    (hInverse : (fun ω => f (g (u ω))) =ᵐ[P₀] u) :
    P₁.map (g ∘ v) = (K.map g).comap f hf ∘ₘ P₀.map (g ∘ u) := by
  have hStart : (P₀.map (g ∘ u)).map f = P₀.map u := by
    rw [Measure.map_map hf (hg.comp hu)]
    exact Measure.map_congr hInverse
  rw [← Measure.map_map hg hv, hStep, ← Measure.deterministic_comp_eq_map hg, Measure.comp_assoc,
    Kernel.deterministic_comp_eq_map hg, ← hStart, ← Measure.deterministic_comp_eq_map hf,
    Measure.comp_assoc, Kernel.comp_deterministic_eq_comap]

/-- Survival in an open state domain includes both endpoints of the
observation interval. -/
def openPathSurvival {Ω E : Type*} (S : Set E) (X : ℝ≥0 → Ω → E) (t : ℝ≥0) : Set Ω :=
  {ω | ∀ u ≤ t, X u ω ∈ S}

theorem measurableSet_openPathSurvival {Ω E : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E} (hS : IsOpen S) (X : ℝ≥0 → Ω → E) (t : ℝ≥0)
    (hX : ∀ u ≤ t, Measurable (X u)) (hCont : ∀ ω, Continuous (fun u => X u ω)) :
    MeasurableSet (openPathSurvival S X t) := by
  let : Nonempty (Iic t) := ⟨⟨0,show (0 : ℝ≥0) ≤ t from bot_le⟩⟩
  have hI : Icc (0 : ℝ≥0) t = Iic t := by
    ext u
    exact ⟨fun hu => hu.2,fun hu => ⟨bot_le,hu⟩⟩
  let : CompactSpace (Iic t) := isCompact_iff_compactSpace.mp (hI ▸ isCompact_Icc)
  have he : openPathSurvival S X t = {ω | ∀ u : Iic t, X u ω ∈ S} := by
    ext ω
    exact ⟨fun h u => h u u.property, fun h u hu => h ⟨u,hu⟩⟩
  rw [he]
  exact measurableSet_forall_mem_open_of_continuous_paths (fun (u : Iic t) => X u)
    (fun u => hX u u.property) (fun ω => (hCont ω).comp continuous_subtype_val) hS

/-- A whole-path restart on the original filtration gives the genuine
earlier-event transition of the process killed at first exit from an open
domain, including collision when that domain is a strict chamber. -/
theorem openPathSurvival_earlier_event_transition {Ω E C : Type*}
    {mΩ : MeasurableSpace Ω} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace C] (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    {S : Set E} (hS : IsOpen S) (X : ℝ≥0 → Ω → E)
    (hX : ∀ u, Measurable[ℱ u] (X u)) (hCont : ∀ ω, Continuous (fun u => X u ω))
    (eval : ℝ≥0 → C → E) (hEval : ∀ u, Measurable (eval u))
    (hEvalCont : ∀ w, Continuous (fun u => eval u w))
    (K : Kernel E C) [IsSFiniteKernel K]
    (s t : ℝ≥0) (hst : s ≤ t) (W : Ω → C) (hW : Measurable W)
    (hWObs : ∀ ω u, eval u (W ω) = X (s+u) ω)
    (hRestart : ∀ A, MeasurableSet[ℱ s] A →
      (P.restrict A).map W = K ∘ₘ (P.restrict A).map (X s))
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    (P.restrict (A ∩ openPathSurvival S X t)).map (X t) =
      killedFuturePathKernel K (openPathSurvival S eval (t-s)) (eval (t-s)) ∘ₘ
        (P.restrict (A ∩ openPathSurvival S X s)).map (X s) := by
  let D := openPathSurvival S eval (t-s)
  let A₀ := A ∩ openPathSurvival S X s
  have hS₀ : MeasurableSet[ℱ s] (openPathSurvival S X s) := by
    let : MeasurableSpace Ω := ℱ s
    exact measurableSet_openPathSurvival hS X s
      (fun u hu => (hX u).mono (ℱ.mono hu) le_rfl) hCont
  have hD : MeasurableSet D := measurableSet_openPathSurvival hS eval (t-s)
    (fun u _ => hEval u) hEvalCont
  have hEvents : A ∩ openPathSurvival S X t = A₀ ∩ W ⁻¹' D := by
    ext ω
    change (ω ∈ A ∧ ∀ u ≤ t, X u ω ∈ S) ↔
      (ω ∈ A ∧ (∀ u ≤ s, X u ω ∈ S)) ∧ ∀ u ≤ t-s, eval u (W ω) ∈ S
    constructor
    · rintro ⟨hω, hLive⟩
      exact ⟨⟨hω, fun u hu => hLive u (hu.trans hst)⟩, fun u hu => by
        rw [hWObs]
        exact hLive _ (by rw [add_comm]; exact (le_tsub_iff_right hst).1 hu)⟩
    · rintro ⟨⟨hω, hLive⟩, hFuture⟩
      refine ⟨hω, fun u hu => ?_⟩
      by_cases hus : u ≤ s
      · exact hLive u hus
      · have he : u-s ≤ t-s := tsub_le_tsub_right hu s
        simpa only [hWObs, add_tsub_cancel_of_le (le_of_not_ge hus)] using hFuture (u-s) he
  have hObs : X t = eval (t-s) ∘ W := by
    funext ω
    rw [Function.comp_apply, hWObs, add_tsub_cancel_of_le hst]
  rw [hEvents, hObs]
  exact map_restrict_eq_comp_killedFuturePathKernel P A₀ (X s) W hW K (hRestart A₀ (hA.inter hS₀))
    hD (hEval (t-s))

end InterlacingDiffusions.Stochastic
