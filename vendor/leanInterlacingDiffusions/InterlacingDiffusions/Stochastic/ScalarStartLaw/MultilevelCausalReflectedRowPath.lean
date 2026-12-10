module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRowRandom
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! A Borel full-path readout, assembled from countably many finite
prefix readouts and literal path continuity. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

abbrev ReflectedRowFullHistory (A D Y : Type*) :=
  A × ((ℝ≥0 → D) × (ℝ≥0 → Y))

abbrev ReflectedRowContinuousHistory (A D Y : Type*) [TopologicalSpace D] [TopologicalSpace Y] :=
  A × (C(ℝ≥0,D) × C(ℝ≥0,Y))

/-- Literal input history, retaining the random initial upper row. -/
def reflectedRowFullHistory {Ω A D Y : Type*} (ξ : Ω → A)
    (B : ℝ≥0 → Ω → D) (Z : ℝ≥0 → Ω → Y) (ω : Ω) : ReflectedRowFullHistory A D Y :=
  (ξ ω,(fun t => B t ω),(fun t => Z t ω))

/-- Measurable restriction of the input record to a deterministic horizon. -/
def restrictReflectedRowHistory {A D Y : Type*} (T : ℝ≥0)
    (p : ReflectedRowFullHistory A D Y) : ReflectedRowHistory A D Y T :=
  (p.1,(fun t => p.2.1 t.val),(fun t => p.2.2 t.val))

theorem measurable_restrictReflectedRowHistory {A D Y : Type*}
    [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace Y] (T : ℝ≥0) :
    Measurable (restrictReflectedRowHistory (A := A) (D := D) (Y := Y) T) :=
  measurable_fst.prodMk ((Measurable.of_eval fun t => (measurable_pi_apply t.val).comp measurable_snd.fst).prodMk
    (Measurable.of_eval fun t => (measurable_pi_apply t.val).comp measurable_snd.snd))

/-- The continuous record and its coordinate evaluation record express the
same driver and lower paths. -/
def continuousReflectedRowHistoryCoordinates {A D Y : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    (p : ReflectedRowContinuousHistory A D Y) : ReflectedRowFullHistory A D Y :=
  (p.1,p.2.1,p.2.2)

theorem measurable_continuousReflectedRowHistoryCoordinates {A D Y : Type*}
    [MeasurableSpace A] [TopologicalSpace D] [TopologicalSpace Y]
    [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] :
    Measurable (continuousReflectedRowHistoryCoordinates (A := A) (D := D) (Y := Y)) :=
  measurable_fst.prodMk
    ((Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp measurable_snd.fst).prodMk
      (Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp measurable_snd.snd))

/-- Countable observed values determine a continuous path by a Borel
decoder. Invalid countable records are assigned a fixed continuous path. -/
theorem exists_measurable_continuousPath_decoder
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [Nonempty E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace C(ℝ≥0,E)] (d : ℕ → ℝ≥0) (hd : DenseRange d) :
    ∃ G : (ℕ → E) → C(ℝ≥0,E), Measurable G ∧ ∀ f : C(ℝ≥0,E), G (fun j => f (d j)) = f := by
  let encode (f : C(ℝ≥0,E)) (j : ℕ) := f (d j)
  have hm : Measurable encode := Measurable.of_eval fun j => ContinuousMap.measurable_eval (d j)
  have hi : Injective encode := by
    intro f g he
    apply ContinuousMap.ext
    exact funext_iff.mp (hd.equalizer f.continuous g.continuous he)
  let : Nonempty C(ℝ≥0,E) := ⟨ContinuousMap.const _ (Classical.choice inferInstance)⟩
  let hEmb := hm.measurableEmbedding hi
  exact ⟨hEmb.invFun,hEmb.measurable_invFun,hEmb.leftInverse_invFun⟩

/-- Any family of causal finite-prefix readouts gives a single Borel map
into continuous paths. The identity with the actual process holds on one
full-measure event simultaneously for every nonnegative time. -/
theorem exists_measurable_reflectedRow_allTimeReadout
    {Ω A D Y E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace Y]
    [TopologicalSpace E] [PolishSpace E] [Nonempty E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace C(ℝ≥0,E)]
    (P : Measure Ω) (ξ : Ω → A) (B : ℝ≥0 → Ω → D) (Z : ℝ≥0 → Ω → Y)
    (X : ℝ≥0 → Ω → E) (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hPrefix : ∀ T : ℝ≥0, ∃ F : ReflectedRowHistory A D Y T → Iic T → E, Measurable F ∧
      ∀ᵐ ω ∂P, ∀ t : Iic T, X t.val ω = F (reflectedRowHistory ξ B Z T ω) t) :
    ∃ G : ReflectedRowFullHistory A D Y → C(ℝ≥0,E), Measurable G ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = G (reflectedRowFullHistory ξ B Z ω) t := by
  let d := denseSeq ℝ≥0
  let T (j : ℕ) : ℝ≥0 := (⌈d j⌉₊ : ℝ≥0)
  let u (j : ℕ) : Iic (T j) := ⟨d j,Nat.le_ceil (d j)⟩
  choose F hFm hF using fun j => hPrefix (T j)
  obtain ⟨decode,hDecode,hLeft⟩ := exists_measurable_continuousPath_decoder (E := E) d (denseRange_denseSeq ℝ≥0)
  let R (p : ReflectedRowFullHistory A D Y) (j : ℕ) := F j (restrictReflectedRowHistory (T j) p) (u j)
  have hR : Measurable R := Measurable.of_eval fun j =>
    ((measurable_pi_apply (u j)).comp (hFm j)).comp (measurable_restrictReflectedRowHistory (T j))
  refine ⟨decode ∘ R,hDecode.comp hR,?_⟩
  filter_upwards [ae_all_iff.mpr hF,hX] with ω hω hc t
  let f : C(ℝ≥0,E) := ⟨fun s => X s ω,hc⟩
  have he : R (reflectedRowFullHistory ξ B Z ω) = (fun j => f (d j)) := by
    funext j
    exact (hω j (u j)).symm
  change f t = decode (R (reflectedRowFullHistory ξ B Z ω)) t
  rw [he,hLeft]

/-- The same single all-time map can be read on the standard Borel space
of continuous driver and lower inputs as soon as these versions represent
the original observations. -/
theorem exists_measurable_reflectedRow_continuousInputReadout
    {Ω A D Y E : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace D] [PolishSpace D] [MeasurableSpace D] [BorelSpace D]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace E] [PolishSpace E] [Nonempty E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace C(ℝ≥0,E)]
    (P : Measure Ω) (ξ : Ω → A) (B : ℝ≥0 → Ω → D) (Z : ℝ≥0 → Ω → Y)
    (X : ℝ≥0 → Ω → E) (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hPrefix : ∀ T : ℝ≥0, ∃ F : ReflectedRowHistory A D Y T → Iic T → E, Measurable F ∧
      ∀ᵐ ω ∂P, ∀ t : Iic T, X t.val ω = F (reflectedRowHistory ξ B Z T ω) t)
    (β : Ω → C(ℝ≥0,D)) (y : Ω → C(ℝ≥0,Y))
    (hβ : ∀ᵐ ω ∂P, ∀ t, β ω t = B t ω) (hy : ∀ᵐ ω ∂P, ∀ t, y ω t = Z t ω) :
    ∃ G : ReflectedRowContinuousHistory A D Y → C(ℝ≥0,E), Measurable G ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = G (ξ ω,β ω,y ω) t := by
  obtain ⟨G,hG,h⟩ := exists_measurable_reflectedRow_allTimeReadout P ξ B Z X hX hPrefix
  refine ⟨G ∘ continuousReflectedRowHistoryCoordinates,
    hG.comp measurable_continuousReflectedRowHistoryCoordinates,?_⟩
  filter_upwards [h,hβ,hy] with ω hω hB hY t
  have hInput : continuousReflectedRowHistoryCoordinates (ξ ω,β ω,y ω) =
      reflectedRowFullHistory ξ B Z ω :=
    Prod.ext rfl (Prod.ext (funext hB) (funext hY))
  exact hω t |>.trans (congrArg (fun p => G p t) hInput).symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw
