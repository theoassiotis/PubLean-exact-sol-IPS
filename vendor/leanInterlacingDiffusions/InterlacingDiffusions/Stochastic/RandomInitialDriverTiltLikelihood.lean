module

public import InterlacingDiffusions.Kernel.RandomInitialKilledDoob
public import InterlacingDiffusions.Kernel.LiveYProjection
public import InterlacingDiffusions.Stochastic.NullAugmentedFiltration
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-! The random-start likelihood is a measurable function of the autonomous
input, even when lower paths and survival are constructed on its null augmentation. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace InterlacingDiffusions.Stochastic

/-- Null-augmented observability of a standard Borel output gives a measurable
function of the underlying input, up to the original probability's null sets. -/
theorem exists_measurable_comp_ae_eq_of_eventuallyMeasurable
    {Ω C E : Type*} [MeasurableSpace Ω] [mC : MeasurableSpace C]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (P : Measure Ω) (Y : Ω → C) (g : Ω → E)
    (hg : EventuallyMeasurable (mC.comap Y) (ae P) g) :
    ∃ w : C → E, Measurable w ∧ g =ᵐ[P] w ∘ Y := by
  let := upgradeStandardBorel E
  have hg' : StronglyMeasurable[eventuallyMeasurableSpace (mC.comap Y) (ae P)] g :=
    hg.stronglyMeasurable
  clear hg
  induction g, hg' using StronglyMeasurable.induction' with
  | const c => exact ⟨fun _ => c, measurable_const, EventuallyEq.refl _ _⟩
  | @pcw g₁ g₂ s h₁ h₂ hs ih₁ ih₂ =>
    classical
    obtain ⟨s₀, hs₀, hss₀⟩ := hs
    obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs₀
    obtain ⟨w₁, hw₁, he₁⟩ := ih₁
    obtain ⟨w₂, hw₂, he₂⟩ := ih₂
    refine ⟨S.piecewise w₁ w₂, hw₁.piecewise hS hw₂, ?_⟩
    filter_upwards [hss₀, he₁, he₂] with ω hω e₁ e₂
    change s.piecewise g₁ g₂ ω = S.piecewise w₁ w₂ (Y ω)
    by_cases h : Y ω ∈ S
    · rw [piecewise_eq_of_mem s g₁ g₂ (hω.mpr h), piecewise_eq_of_mem S w₁ w₂ h]
      exact e₁
    · rw [piecewise_eq_of_notMem s g₁ g₂ (fun hm => h (hω.mp hm)),
        piecewise_eq_of_notMem S w₁ w₂ h]
      exact e₂
  | @lim g i hg hi ih hlim =>
    choose w hw he using ih
    refine ⟨fun y => limUnder atTop (w · y),
      (StronglyMeasurable.limUnder fun n => (hw n).stronglyMeasurable).measurable, ?_⟩
    filter_upwards [ae_all_iff.2 he] with ω hω
    change i ω = limUnder atTop (fun n => w n (Y ω))
    have hEq : (fun n => w n (Y ω)) = (g · ω) := funext fun n => (hω n).symm
    rw [hEq, Tendsto.limUnder_eq (hlim ω)]

/-- Identifying the lower clock and both lower observations makes the
literal random-start joint Doob density a function of the autonomous input.
The observed time-zero lower state supplies the denominator. -/
theorem nnrealKilledRandomInitialDoobMeasure_eq_autonomous_input_tilt
    {Ω A Y C : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [mC : MeasurableSpace C] {S : Set A}
    (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → A) (τ : Ω → WithTop ℝ≥0)
    (v : S → Y) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (η : ℝ≥0 → ℝ≥0∞) (T : ℝ≥0)
    (input : Ω → C) (Y₀ YT : Ω → Y) (σ : Ω → WithTop ℝ≥0)
    (h₀m : EventuallyMeasurable (mC.comap input) (ae P) Y₀)
    (hTm : EventuallyMeasurable (mC.comap input) (ae P) YT)
    (hσ : EventuallyMeasurableSet (mC.comap input) (ae P) {ω | (T : WithTop ℝ≥0) < σ ω})
    (hClock : τ =ᵐ[P] σ)
    (h₀ : v ∘ liveCarrierPath z₀ Z 0 =ᵐ[P] Y₀)
    (hT : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω → v (liveCarrierPath z₀ Z T ω) = YT ω) :
    ∃ w : C → ℝ≥0∞, Measurable w ∧
      nnrealKilledRandomInitialDoobMeasure P z₀ Z τ (h ∘ v) η T =
        P.withDensity (w ∘ input) := by
  let g := {ω | (T : WithTop ℝ≥0) < σ ω}.indicator (fun ω =>
      ((η T)⁻¹ / h (Y₀ ω)) * h (YT ω))
  have hg : EventuallyMeasurable (mC.comap input) (ae P) g :=
    ((measurable_const.div (hh.comp_eventuallyMeasurable h₀m)).mul
      (hh.comp_eventuallyMeasurable hTm)).indicator hσ
  obtain ⟨w, hw, he⟩ := exists_measurable_comp_ae_eq_of_eventuallyMeasurable P input g hg
  refine ⟨w, hw, ?_⟩
  unfold nnrealKilledRandomInitialDoobMeasure
  apply withDensity_congr_ae
  filter_upwards [hClock, h₀, hT, he] with ω hω hInit hEnd hWeight
  rw [← hWeight]
  simp only [Function.comp_apply] at hInit ⊢
  by_cases hAlive : (T : WithTop ℝ≥0) < τ ω
  · have hσAlive : (T : WithTop ℝ≥0) < σ ω := hω ▸ hAlive
    simp only [g, indicator_of_mem (show ω ∈ {ω | (T : WithTop ℝ≥0) < τ ω} from hAlive),
      indicator_of_mem (show ω ∈ {ω | (T : WithTop ℝ≥0) < σ ω} from hσAlive),
      hInit, hEnd hAlive]
  · have hσDead : ¬ (T : WithTop ℝ≥0) < σ ω := hω ▸ hAlive
    simp only [g, indicator_of_notMem (show ω ∉ {ω | (T : WithTop ℝ≥0) < τ ω} from hAlive),
      indicator_of_notMem (show ω ∉ {ω | (T : WithTop ℝ≥0) < σ ω} from hσDead)]

/-- A past contained in the input sigma-algebra remains contained there
after both sides are augmented with the same ambient null events. -/
theorem nullAugmentedFiltration_le_eventuallyMeasurableSpace
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [P.IsComplete]
    (ℱ : Filtration ℝ≥0 mΩ) (G : MeasurableSpace Ω)
    (t : ℝ≥0) (hG : ℱ t ≤ G) :
    nullAugmentedFiltration ℱ P t ≤ eventuallyMeasurableSpace G (ae P) :=
  fun _ ⟨A, hA, he⟩ => ⟨A, hG A hA, he⟩

/-- For both interlacing conventions, an autonomous lower solution in the
input filtration identifies the random-start joint Doob law as a weight on
that input. Its starting row and terminal live row enter the weight. -/
theorem nnrealKilledRandomInitialDoobMeasure_eq_interlacing_input_tilt
    {Ω C : Type*} {mΩ : MeasurableSpace Ω} [mC : MeasurableSpace C]
    {nx ny : ℕ} {I J : Set ℝ}
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hJ : IsOpen J)
    (P : Measure Ω) (z₀ : interlacingLiveSet weak I J)
    (Z : ℝ≥0 → Ω → (Fin nx → ℝ) × (Fin ny → ℝ)) (τ : Ω → WithTop ℝ≥0)
    (h : interiorStrictChamber J ny → ℝ≥0∞) (hh : Measurable h)
    (η : ℝ≥0 → ℝ≥0∞) (T : ℝ≥0)
    (input : Ω → C) (Y : ℝ≥0 → Ω → Fin ny → ℝ) (σ : Ω → WithTop ℝ≥0)
    (ℱY : Filtration ℝ≥0 mΩ)
    (hYℱ : ∀ t, ℱY t ≤ eventuallyMeasurableSpace (mC.comap input) (ae P))
    (hY : StronglyAdapted ℱY Y) (hσ : IsStoppingTime ℱY σ)
    (hClock : τ =ᵐ[P] σ)
    (hLive₀ : ∀ᵐ ω ∂P, Z 0 ω ∈ interlacingLiveSet weak I J)
    (hLiveT : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω → Z T ω ∈ interlacingLiveSet weak I J)
    (hObs₀ : (fun ω => (Z 0 ω).2) =ᵐ[P] Y 0)
    (hObsT : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω → (Z T ω).2 = Y T ω) :
    ∃ w : C → ℝ≥0∞, Measurable w ∧
      nnrealKilledRandomInitialDoobMeasure P z₀ Z τ (h ∘ liveYProjection) η T =
        P.withDensity (w ∘ input) := by
  let Yobs (t : ℝ≥0) := liveCarrierPath (liveYProjection z₀) Y t
  have hYm (t : ℝ≥0) : EventuallyMeasurable (mC.comap input) (ae P) (Yobs t) :=
    @liveCarrierPath_measurable Ω _ (eventuallyMeasurableSpace (mC.comap input) (ae P)) _
      (interiorStrictChamber J ny) (isOpen_interiorStrictChamber hJ ny).measurableSet
      (liveYProjection z₀) Y (fun u => (hY u).measurable.mono (hYℱ u) le_rfl) t
  have hSurv : EventuallyMeasurableSet (mC.comap input) (ae P) {ω | (T : WithTop ℝ≥0) < σ ω} :=
    hYℱ T _ (hσ.measurableSet_gt T)
  have hObs (t : ℝ≥0) (ω : Ω) (hLive : Z t ω ∈ interlacingLiveSet weak I J)
      (he : (Z t ω).2 = Y t ω) :
      liveYProjection (liveCarrierPath z₀ Z t ω) = Yobs t ω := by
    have hLow : Y t ω ∈ interiorStrictChamber J ny :=
      he ▸ ⟨hLive.2.1,hLive.2.2.2⟩
    apply Subtype.ext
    change (liveCarrierPath z₀ Z t ω).val.2 = (Yobs t ω).val
    rw [liveCarrierPath_coe_of_mem z₀ Z t ω (by simpa only [Real.toNNReal_coe] using hLive),
      liveCarrierPath_coe_of_mem (liveYProjection z₀) Y t ω
        (by simpa only [Real.toNNReal_coe] using hLow), Real.toNNReal_coe]
    exact he
  apply nnrealKilledRandomInitialDoobMeasure_eq_autonomous_input_tilt P z₀ Z τ
    liveYProjection h hh η T input (Yobs 0) (Yobs T) σ (hYm 0) (hYm T) hSurv hClock
  · filter_upwards [hLive₀,hObs₀] with ω hLive he
    exact hObs 0 ω hLive he
  · filter_upwards [hLiveT,hObsT] with ω hLive he hAlive
    exact hObs T ω (hLive hAlive) (he hAlive)

end InterlacingDiffusions.Stochastic
