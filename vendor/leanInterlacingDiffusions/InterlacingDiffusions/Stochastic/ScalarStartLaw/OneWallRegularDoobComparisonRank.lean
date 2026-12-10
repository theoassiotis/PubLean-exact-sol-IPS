module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedPredeathSystem
public import Mathlib.Order.Fin.Tuple

/-! Encode the original fixed reflector as an extra constant-ranked wall
only for comparing two original reflected equations. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

variable {n : ℕ} {ι : Type*}

def oneWallComparisonRank (isLower : Bool) : Fin (n+2) :=
  if isLower then 0 else Fin.last (n+1)

def oneWallComparisonRow (isLower : Bool) (wall : ℝ) (y : Fin (n+1) → ℝ) : Fin (n+2) → ℝ :=
  (oneWallComparisonRank isLower : Fin (n+2)).insertNth wall y

local notation "p" => (oneWallComparisonRank (n := n))

@[simp] theorem oneWallComparisonRow_wall (isLower : Bool) (wall : ℝ) (y : Fin (n+1) → ℝ) :
    oneWallComparisonRow isLower wall y (p isLower) = wall :=
  Fin.insertNth_apply_same _ _ _

@[simp] theorem oneWallComparisonRow_original (isLower : Bool) (wall : ℝ)
    (y : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    oneWallComparisonRow isLower wall y ((p isLower).succAbove i) = y i :=
  Fin.insertNth_apply_succAbove _ _ _ _

theorem continuous_oneWallComparisonRow (isLower : Bool) (wall : ℝ) :
    Continuous (oneWallComparisonRow (n := n) isLower wall) := by
  apply continuous_pi
  intro k
  rcases Fin.eq_self_or_eq_succAbove (p isLower) k with rfl|⟨i,rfl⟩
  · simpa only [oneWallComparisonRow_wall] using
      (continuous_const : Continuous (fun _ : Fin (n+1) → ℝ => wall))
  · simpa only [oneWallComparisonRow_original] using (continuous_apply i)

private theorem rank_lower_lt (i : Fin (n+1)) :
    p true < (p true).succAbove i := by
  simp [oneWallComparisonRank]

private theorem rank_lt_upper (i : Fin (n+1)) :
    (p false).succAbove i < p false := by
  simp [oneWallComparisonRank]

theorem oneWallComparisonRow_strictMono (isLower : Bool) (wall : ℝ) (y : Fin (n+1) → ℝ)
    (hy : StrictMono y) (hSide : ∀ i, if isLower then wall < y i else y i < wall) :
    StrictMono (oneWallComparisonRow isLower wall y) := by
  intro j k hjk
  rcases Fin.eq_self_or_eq_succAbove (p isLower) j with rfl|⟨l,rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove (p isLower) k with rfl|⟨r,rfl⟩
  · exact (lt_irrefl _ hjk).elim
  · simp only [oneWallComparisonRow_wall,oneWallComparisonRow_original]
    cases isLower
    · exact (hjk.not_gt (rank_lt_upper r)).elim
    · exact hSide r
  · simp only [oneWallComparisonRow_wall,oneWallComparisonRow_original]
    cases isLower
    · exact hSide l
    · exact (hjk.not_gt (rank_lower_lt l)).elim
  · simpa only [oneWallComparisonRow_original] using
      hy (((p isLower).succAboveOrderEmb.lt_iff_lt).mp hjk)

theorem oneWallComparisonRow_mem {J : Set ℝ} {isLower : Bool} {wall : ℝ}
    {y : Fin (n+1) → ℝ} (hWall : wall ∈ J) (hy : ∀ i, y i ∈ J) (k : Fin (n+2)) :
    oneWallComparisonRow isLower wall y k ∈ J := by
  rcases Fin.eq_self_or_eq_succAbove (p isLower) k with rfl|⟨i,rfl⟩
  · simpa only [oneWallComparisonRow_wall] using hWall
  · simpa only [oneWallComparisonRow_original] using hy i

private def comparisonOption (isLower enabled : Bool) (r : Option (Fin (n+1))) : Option (Fin (n+2)) :=
  match r with
  | some j => some ((p isLower).succAbove j)
  | none => if enabled then some (p isLower) else none

private theorem comparisonOption_eq_some_iff (isLower enabled : Bool) (r : Option (Fin (n+1)))
    (k : Fin (n+2)) :
    comparisonOption isLower enabled r = some k ↔
      (∃ j, r = some j ∧ (p isLower).succAbove j = k) ∨
        (enabled = true ∧ r = none ∧ p isLower = k) := by
  cases r <;> cases enabled <;> simp [comparisonOption]

@[no_expose] def oneWallComparisonIndices (w : InterlacingWallIndices ι (Fin (n+1))) (isLower : Bool) :
    InterlacingWallIndices ι (Fin (n+2)) where
  lower i := comparisonOption isLower isLower (w.lower i)
  upper i := comparisonOption isLower (!isLower) (w.upper i)
  ordered i j k hj hk := by
    rcases (comparisonOption_eq_some_iff _ _ _ _).mp hj with ⟨l,hl,rfl⟩|⟨hl,_,rfl⟩ <;>
      rcases (comparisonOption_eq_some_iff _ _ _ _).mp hk with ⟨r,hr,rfl⟩|⟨hr,_,rfl⟩
    · exact Fin.strictMono_succAbove _ (w.ordered i l r hl hr)
    · cases isLower
      · exact rank_lt_upper l
      · simp at hr
    · cases isLower
      · simp at hl
      · exact rank_lower_lt r
    · cases isLower <;> simp_all

variable (w : InterlacingWallIndices ι (Fin (n+1))) (isLower : Bool) (wall : ℝ)

theorem oneWallComparisonIncidence (x : ι → ℝ) (y : Fin (n+1) → ℝ)
    (hSide : ∀ i, if isLower then wall ≤ x i else x i ≤ wall)
    (hL : ∀ i j, w.lower i = some j → y j ≤ x i)
    (hU : ∀ i j, w.upper i = some j → x i ≤ y j) :
    (∀ i j, (oneWallComparisonIndices w isLower).lower i = some j →
      oneWallComparisonRow isLower wall y j ≤ x i) ∧
    (∀ i j, (oneWallComparisonIndices w isLower).upper i = some j →
      x i ≤ oneWallComparisonRow isLower wall y j) := by
  constructor
  · intro i j h
    rcases (comparisonOption_eq_some_iff _ _ _ _).mp h with ⟨r,hr,rfl⟩|⟨hl,_,rfl⟩
    · simpa only [oneWallComparisonRow_original] using hL i r hr
    · simpa only [oneWallComparisonRow_wall,hl,ite_true] using hSide i
  · intro i j h
    rcases (comparisonOption_eq_some_iff _ _ _ _).mp h with ⟨r,hr,rfl⟩|⟨hu,_,rfl⟩
    · simpa only [oneWallComparisonRow_original] using hU i r hr
    · have hb : isLower = false := Bool.eq_false_of_ne_true (Bool.not_eq.mp hu)
      simpa only [oneWallComparisonRow_wall,hb,Bool.false_eq_true,ite_false] using hSide i

private theorem lowerContact_comparisonRank (x : ι → ℝ) (y : Fin (n+1) → ℝ) (i : ι)
    (h : (physicalLower w isLower i = true ∧ x i = wall) ∨
      ∃ j, w.lower i = some j ∧ x i = y j) :
    ∃ j, (oneWallComparisonIndices w isLower).lower i = some j ∧
      x i = oneWallComparisonRow isLower wall y j := by
  rcases h with ⟨hl,he⟩|⟨j,hj,he⟩
  · have hl' := Bool.and_eq_true_iff.mp hl
    refine ⟨p isLower,(comparisonOption_eq_some_iff _ _ _ _).mpr (Or.inr
      ⟨hl'.1,Option.isNone_iff_eq_none.mp hl'.2,rfl⟩),?_⟩
    simpa only [oneWallComparisonRow_wall] using he
  · refine ⟨(p isLower).succAbove j,(comparisonOption_eq_some_iff _ _ _ _).mpr (Or.inl ⟨j,hj,rfl⟩),?_⟩
    simpa only [oneWallComparisonRow_original] using he

private theorem upperContact_comparisonRank (x : ι → ℝ) (y : Fin (n+1) → ℝ) (i : ι)
    (h : (physicalUpper w isLower i = true ∧ x i = wall) ∨
      ∃ j, w.upper i = some j ∧ x i = y j) :
    ∃ j, (oneWallComparisonIndices w isLower).upper i = some j ∧
      x i = oneWallComparisonRow isLower wall y j := by
  rcases h with ⟨hu,he⟩|⟨j,hj,he⟩
  · have hu' := Bool.and_eq_true_iff.mp hu
    refine ⟨p isLower,(comparisonOption_eq_some_iff _ _ _ _).mpr (Or.inr
      ⟨hu'.1,Option.isNone_iff_eq_none.mp hu'.2,rfl⟩),?_⟩
    simpa only [oneWallComparisonRow_wall] using he
  · refine ⟨(p isLower).succAbove j,(comparisonOption_eq_some_iff _ _ _ _).mpr (Or.inl ⟨j,hj,rfl⟩),?_⟩
    simpa only [oneWallComparisonRow_original] using he

/-- The supplied original equation becomes a ranked comparison equation
with the same paths, drivers, and individual Stieltjes regulators. -/
@[no_expose] def SuppliedOneWallRankedReflectedPrefix.toComparisonRank
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {σ b σ' b' : ℝ → ℝ} {J : Set ℝ}
    {X : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ} {r : Ω → ℝ≥0}
    (U : SuppliedOneWallRankedReflectedPrefix P B hB ℱ hBa hind σ b w isLower wall X Y r)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, X t ω i ∈ J)
    (hσ : EqOn σ σ' J) (hb : EqOn b b' J) :
    SuppliedRankedReflectedPrefix P B hB ℱ hBa hind σ' b' (oneWallComparisonIndices w isLower)
      X (fun t ω => oneWallComparisonRow isLower wall (Y t ω)) r where
  lower := U.lower
  upper := U.upper
  equation i := {
    U.equation i with
    noise_prefix := by
      filter_upwards [U.path_eq,hX,(U.equation i).noise_prefix] with ω he hx hn t ht
      rw [hn t ht,he t ht i]
      exact hσ (hx t ht i)
    drift_prefix := by
      filter_upwards [U.path_eq,hX,(U.equation i).drift_prefix] with ω he hx hn t ht
      rw [hn t ht,he t ht i]
      exact hb (hx t ht i) }
  path_eq := U.path_eq
  lower_rank i := (U.lower_support i).mono fun _ h =>
    h.mono fun t ht => lowerContact_comparisonRank w isLower wall _ _ i ht
  upper_rank i := (U.upper_support i).mono fun _ h =>
    h.mono fun t ht => upperContact_comparisonRank w isLower wall _ _ i ht

/-- Inserting the physical rank preserves each original regulator. -/
theorem SuppliedOneWallRankedReflectedPrefix.toComparisonRank_pushes
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {σ b σ' b' : ℝ → ℝ} {J : Set ℝ}
    {X : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ} {r : Ω → ℝ≥0}
    (U : SuppliedOneWallRankedReflectedPrefix P B hB ℱ hBa hind σ b w isLower wall X Y r)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, X t ω i ∈ J)
    (hσ : EqOn σ σ' J) (hb : EqOn b b' J) (i : ι) :
    ((U.toComparisonRank w isLower wall hX hσ hb).equation i).lowerPush = (U.equation i).lowerPush ∧
      ((U.toComparisonRank w isLower wall hX hσ hb).equation i).upperPush = (U.equation i).upperPush :=
  ⟨rfl,rfl⟩

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
