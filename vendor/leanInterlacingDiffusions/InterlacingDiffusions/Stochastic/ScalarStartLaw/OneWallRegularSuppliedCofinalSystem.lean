module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedPredeathSystem
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedAutonomousLocalEquation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedReflectedLocalEquation

/-! Cofinal original equations yield the supplied one-wall source record.
Restricting a genuine local equation preserves each physical or ranked
Stieltjes support and each of the supplied regulators. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

section Upper

open ScalarStartLaw

variable {Ω ι κ : Type*} [Fintype ι] [LT κ]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ}
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {w : InterlacingWallIndices ι κ} {isLower : Bool} {wall : ℝ}
  {X : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → κ → ℝ} {ζ : Ω → WithTop ℝ≥0}
  (clock : ℕ → Ω → ℝ≥0)
  (S : ∀ j, SuppliedOneWallRankedReflectedPrefix P B hB ℱ hBa hind σ b w isLower wall X Y (clock j))
  (hCofinal : ∀ᵐ ω ∂P, Monotone (fun j => clock j ω) ∧ ζ ω = ⨆ j, (clock j ω : WithTop ℝ≥0))
  (hPush : ∀ i, ∀ᵐ ω ∂P, ∀ j k t, t ≤ min (clock j ω) (clock k ω) →
    ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
      ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t)
  (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)

include hCofinal hPush hNull in
/-- Stop cofinal reflected equations before the supplied lower death,
with the original individual regulators and contact conditions. -/
theorem exists_suppliedOneWallRankedReflectedPrefix_of_exhausting_local_equations
    (r : Ω → ℝ≥0) (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hBefore : ∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < ζ ω) :
    ∃ U : SuppliedOneWallRankedReflectedPrefix P B hB ℱ hBa hind σ b w isLower wall X Y r,
      ∀ i, ∀ᵐ ω ∂P, ∀ j, r ω ≤ clock j ω → ∀ t ≤ r ω,
        (U.equation i).lowerPush ω t = ((S j).equation i).lowerPush ω t ∧
          (U.equation i).upperPush ω t = ((S j).equation i).upperPush ω t := by
  have hCover : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, r ω ≤ clock j ω := by
    filter_upwards [hCofinal,hBefore] with ω ⟨hMono,hSup⟩ hb
    rw [hSup,lt_iSup_iff] at hb
    obtain ⟨j,hj⟩ := hb
    exact (eventually_ge_atTop j).mono fun k hk => (WithTop.coe_lt_coe.mp hj).le.trans (hMono hk)
  have hEach (i : ι) := exists_reflectedPrefix_of_covering_local_equations hNull clock
    (fun j => (S j).equation i) (fun t ω => X t ω i)
    (fun j => (S j).path_eq.mono fun _ h t ht => h t ht i) (hPush i)
    (fun t ω => (physicalLower w isLower i = true ∧ X t ω i = wall) ∨
      ∃ k, w.lower i = some k ∧ X t ω i = Y t ω k)
    (fun t ω => (physicalUpper w isLower i = true ∧ X t ω i = wall) ∨
      ∃ k, w.upper i = some k ∧ X t ω i = Y t ω k)
    (fun j => (S j).lower_support i) (fun j => (S j).upper_support i) r hr hCover
  choose l u U hU using hEach
  let V : SuppliedOneWallRankedReflectedPrefix P B hB ℱ hBa hind σ b w isLower wall X Y r := {
    lower := l
    upper := u
    equation := U
    path_eq := (ae_all_iff.mpr (fun i => (hU i).1)).mono fun _ h t ht i => h i t ht
    lower_support := fun i => (hU i).2.1
    upper_support := fun i => (hU i).2.2.1 }
  exact ⟨V,fun i => (hU i).2.2.2⟩

end Upper

namespace SuppliedOneWallPredeathSystem

open ScalarStartLaw

variable {Ω ι : Type*} [Fintype ι] {n : ℕ} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {isLower : Bool} {wall : ℝ} {x : ι → ℝ} {y : Ω → Fin (n+1) → ℝ}

local notation "σ" => fun z => Real.sqrt (2*a z)

/-- Assemble the actual source witness from cofinal local equations,
with no use of continuation of the supplied paths through death. -/
def of_localEquations
    (R : ScalarDiffusionRegularOn a b I)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (ζ : Ω → WithTop ℝ≥0)
    (hζ : IsStoppingTime ℱ ζ)
    (hX₀ : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i)
    (hY₀ : Y 0 =ᵐ[P] y)
    (hYa : StronglyAdapted ℱ Y)
    (hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      (∀ i, Y t ω i ∈ I) ∧ StrictMono (Y t ω) ∧ ContinuousAt (fun s => Y s ω) t)
    (hUpperLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      ∀ i, X t ω i ∈ insert wall I)
    (hInc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
      (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))
    (hDeath : ∀ᵐ ω ∂P, ∀ d : ℝ≥0, ζ ω = (d : WithTop ℝ≥0) →
      0 < d ∧ IsLowerDeathTrace I (fun t => Y t ω) d)
    (clock : ℕ → Ω → ℝ≥0)
    (lowerEquation : ∀ j i, UnreflectedPrefixEquation P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i))
      (hind (.inr i)) σ (fun z => deriv a z-b z) (clock j))
    (hLowerEq : ∀ j, ∀ᵐ ω ∂P, ∀ t ≤ clock j ω, ∀ i, (lowerEquation j i).path t ω = Y t ω i)
    (upperEquation : ∀ j, SuppliedOneWallRankedReflectedPrefix P (fun i => B (.inl i))
      (fun i => hB (.inl i)) ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i))
      σ b w isLower wall X Y (clock j))
    (hPush : ∀ i, ∀ᵐ ω ∂P, ∀ j k t, t ≤ min (clock j ω) (clock k ω) →
      ((upperEquation j).equation i).lowerPush ω t = ((upperEquation k).equation i).lowerPush ω t ∧
      ((upperEquation j).equation i).upperPush ω t = ((upperEquation k).equation i).upperPush ω t)
    (hCofinal : ∀ᵐ ω ∂P, Monotone (fun j => clock j ω) ∧ ζ ω = ⨆ j, (clock j ω : WithTop ℝ≥0)) :
    SuppliedOneWallPredeathSystem P B hB ℱ hBa hind a b I w isLower wall x y where
  upper := X
  lower := Y
  lifetime := ζ
  lifetime_isStoppingTime := hζ
  upper_initial := hX₀
  lower_initial := hY₀
  lower_adapted := hYa
  lower_live := hLive
  upper_live := hUpperLive
  ranked_incidence := hInc
  lower_death := hDeath
  lower_prefix _ r hr _ hBefore :=
    exists_unreflectedVectorPrefix_of_exhausting_local_equations R.isOpen.measurableSet
      (continuousOn_const.mul R.diffusion.continuousOn).sqrt R.dual.drift hNull Y ζ
      (hLive.mono fun _ h t ht => (h t ht).1) clock lowerEquation hLowerEq hCofinal r hr hBefore
  upper_prefix r hr _ hBefore :=
    let ⟨U,_⟩ := exists_suppliedOneWallRankedReflectedPrefix_of_exhausting_local_equations
      clock upperEquation hCofinal hPush hNull r hr hBefore
    ⟨U⟩

end SuppliedOneWallPredeathSystem
end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
