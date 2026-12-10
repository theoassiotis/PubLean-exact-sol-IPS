module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRandomInitialConstruction
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalHorizon
public import InterlacingDiffusions.Stochastic.ReflectedChangeMeasure

/-! Finite horizons under a lower-only absolutely continuous change of law,
with the original physical wall, noise and both original pushes. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c₀ : ℝ} {E : ScalarInteriorExhaustion I c₀}
  {y : Ω → Fin (n+1) → ℝ} {isLower : Bool} {wall : ℝ} {x : ι → ℝ}
  (G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
    a (fun z => deriv a z-b z) E (fun ω => y ω i))
  (w : InterlacingWallIndices ι (Fin (n+1)))

set_option quotPrecheck false
local notation "F" => RandomInitialDualClock.prefixes G

namespace RandomInitialStageConstruction

variable {G w}
  (C : RandomInitialStageConstruction (isLower := isLower) (wall := wall) (x := x) G w)

local notation "κ" => randomClock F w C.charts C.prefixes
local notation "τ" => randomLifetime F w C.charts C.prefixes
local notation "X" => randomPath F w C.charts C.prefixes
local notation "Y" => RandomInitialDualClock.path G
local notation "Lp" => randomLowerPush F w C.charts C.prefixes
local notation "Up" => randomUpperPush F w C.charts C.prefixes

/-- The change of measure preserves the actual upper equations, including
their individual ranked and physical reflection supports. -/
def reflectedContactHorizon
    (hy : ∀ ω, StrictMono (y ω)) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hBQ : ∀ i : ι, IsBrownianReal (B (.inl i)) Q)
    (hindQ : ∀ (i : ι) s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B (.inl i) t ω-B (.inl i) s ω) inferInstance)
        (ℱ s) Q)
    (hac : Q ≪ P) (T : ℝ≥0) (hSurvive : ∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < τ ω) :
    ReflectedContactHorizon Q hBQ ℱ (fun i => hBa (.inl i)) hindQ a b
      (oneWallLowerContactGap w isLower wall) (oneWallUpperContactGap w isLower wall)
      (fun t ω => (X t ω,Y t ω)) T :=
  ReflectedContactHorizon.of_aligned_prefixes Lp Up
    (randomLowerPush_adapted F w C.charts C.prefixes)
    (randomUpperPush_adapted F w C.charts C.prefixes)
    κ (randomLower F w C.charts) (randomUpper F w C.charts)
    (fun j i => (randomPrefixEquation F w C.charts C.prefixes j i).changeMeasure (hBQ i) (hindQ i) hac)
    (hSurvive.mono fun ω ht => Exists.imp (fun _ => le_of_lt)
      ((lt_randomLifetime_iff F w C.charts C.prefixes ω T).mp ht))
    (by
      intro i
      filter_upwards [C.patch.filter_mono hac.ae_le] with ω h j t ht
      exact h j t ht i)
    (by
      intro i
      filter_upwards [(C.physicalContacts hy).filter_mono hac.ae_le] with ω h j t ht
      constructor
      · intro hl
        apply (oneWallLowerContactGap_zero_iff w isLower wall i _).mpr
        rcases (h j t ht i).1 hl with ⟨hw,he⟩ | hRank
        · exact Or.inr ⟨(Bool.and_eq_true_iff.mp hw).1,
            Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hw).2,he⟩
        · exact Or.inl hRank
      · intro hu
        apply (oneWallUpperContactGap_zero_iff w isLower wall i _).mpr
        rcases (h j t ht i).2 hu with ⟨hw,he⟩ | hRank
        · exact Or.inr ⟨Bool.eq_false_of_ne_true (Bool.not_eq.mp (Bool.and_eq_true_iff.mp hw).1),
            Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hw).2,he⟩
        · exact Or.inl hRank)

end RandomInitialStageConstruction

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
