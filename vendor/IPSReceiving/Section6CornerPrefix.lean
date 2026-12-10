import Section6EdgeConsumer
import InterlacingDiffusions.Stochastic.C12CompactJoinedPrefix

/-! At a natural or entrance exterior boundary, the corner of a row
has exactly one moving-wall contact, as in Proposition 6.1 of
arXiv:2210.12450v2. This is a pathwise statement on the original drivers. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

private def section6ContinuousCoord {Ω : Type*} (f : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    C(ℝ≥0, ℝ) := by
  classical
  exact if hc : Continuous (fun t => f t ω) then ⟨_, hc⟩ else 0

private theorem section6ContinuousCoord_apply {Ω : Type*} {f : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (h : Continuous (fun t => f t ω)) (t : ℝ≥0) :
    section6ContinuousCoord f ω t = f t ω := by
  unfold section6ContinuousCoord
  rw [dite_eq_left h]
  rfl

section
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {m : ℕ} {B : Fin (m+2) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) μ} {hBa : ∀ i, StronglyAdapted F (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (F s) μ}
  {σ b : ℝ → ℝ} {r : Ω → ℝ≥0}
  {X LP UP : ℝ≥0 → Ω → Fin (m+2) → ℝ} {Y : ℝ≥0 → Ω → Fin (m+1) → ℝ}

local notation "walls" => InterlacingWallIndices.unequal (m+1)
local notation "Original" =>
  MultilevelOriginalRowPrefix μ B hB F hBa hind σ b walls none none X Y LP UP r

/-- The rightmost coordinate has the lower rightmost coordinate as its only
active wall. The upper Stieltjes regulator vanishes throughout the prefix. -/
theorem section6_rightCornerPrefix (Q : Original)
    (hY : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω)) :
    let j : Fin (m+2) := Fin.last (m+1)
    let k : Fin (m+1) := Fin.last m
    ∃ (lo hi : Ω → C(ℝ≥0, ℝ))
      (S : ReflectedPrefixEquation μ (B j) (hB j) F (hBa j) (hind j) σ b lo hi r),
      (∀ᵐ ω ∂μ, ∀ t ≤ r ω, S.path t ω = X t ω j ∧
        S.lowerPush ω t = LP t ω j ∧ S.upperPush ω t = UP t ω j) ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ r ω, lo ω t = Y t ω k ∧
        hi ω t = X t ω j + 1 ∧ UP t ω j = 0 := by
  dsimp only
  let j : Fin (m+2) := Fin.last (m+1)
  let k : Fin (m+1) := Fin.last m
  have hLow : (walls).lower j = some k := InterlacingWallIndices.unequal_lower_succ k
  have hHigh : (walls).upper j = none := InterlacingWallIndices.unequal_upper_last (m+1)
  let U := Q.equation j
  let lo := section6ContinuousCoord (fun t ω => Y t ω k)
  let hi (ω : Ω) := section6ContinuousCoord U.path ω + ContinuousMap.const _ 1
  have hLo : ∀ᵐ ω ∂μ, ∀ t, lo ω t = Y t ω k := by
    filter_upwards [hY] with ω hc t
    exact section6ContinuousCoord_apply ((continuous_apply k).comp hc) t
  have hHi : ∀ᵐ ω ∂μ, ∀ t, hi ω t = U.path t ω + 1 := by
    filter_upwards [U.continuous_path] with ω hc t
    change section6ContinuousCoord U.path ω t + 1 = _
    rw [section6ContinuousCoord_apply hc]
  have hNo : ∀ᵐ ω ∂μ, ∀ᵐ _ ∂(U.upperPush ω).measure.restrict (Iic (r ω)), False := by
    simpa [hHigh, MultilevelRowContact]
      using Q.upper_contact j
  let S : ReflectedPrefixEquation μ (B j) (hB j) F (hBa j) (hind j) σ b lo hi r :=
    { U with
      lower_bound := by
        filter_upwards [hLo,Q.incidence,Q.readout] with ω hlo hI hX t ht
        rw [hlo t,(hX t ht j).1]
        exact (hI t ht).1 j k hLow
      upper_bound := by
        filter_upwards [hHi] with ω hh t _
        rw [hh t]
        linarith
      lower_contact := by
        filter_upwards [hLo,Q.lower_contact j,Q.readout] with ω hlo hC hX
        filter_upwards [hC,ae_restrict_mem measurableSet_Iic] with t hc ht
        rw [hlo t,(hX t ht j).1]
        rcases hc with ⟨w, hw, he⟩ | ⟨e, hw, _, _⟩
        · rw [hLow] at hw
          obtain rfl := Option.some.inj hw
          exact he
        · simp [hLow] at hw
      upper_contact := hNo.mono fun _ hn => hn.mono fun _ h => h.elim }
  refine ⟨lo,hi,S,Q.readout.mono (fun _ he t ht => he t ht j),?_⟩
  filter_upwards [hLo,hHi,Q.readout,U.continuous_upper,U.upper_zero,hNo]
    with ω hlo hhi hX hc h0 hn t ht
  refine ⟨hlo t,(hhi t).trans (congrArg (· + 1) (hX t ht j).1),?_⟩
  rw [← (hX t ht j).2.2]
  exact EqualRegularLeftStage.regulator_zero_through_of_no_contact _ hc h0 ht
    (contact := ∅) hn (fun _ _ => notMem_empty _)

/-- The leftmost coordinate has the lower leftmost coordinate as its only
active wall. The lower Stieltjes regulator vanishes throughout the prefix. -/
theorem section6_leftCornerPrefix (Q : Original)
    (hY : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω)) :
    let j : Fin (m+2) := 0
    let k : Fin (m+1) := 0
    ∃ (lo hi : Ω → C(ℝ≥0, ℝ))
      (S : ReflectedPrefixEquation μ (B j) (hB j) F (hBa j) (hind j) σ b lo hi r),
      (∀ᵐ ω ∂μ, ∀ t ≤ r ω, S.path t ω = X t ω j ∧
        S.lowerPush ω t = LP t ω j ∧ S.upperPush ω t = UP t ω j) ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ r ω, lo ω t = X t ω j - 1 ∧
        hi ω t = Y t ω k ∧ LP t ω j = 0 := by
  dsimp only
  let j : Fin (m+2) := 0
  let k : Fin (m+1) := 0
  have hLow : (walls).lower j = none := InterlacingWallIndices.unequal_lower_zero (m+1)
  have hHigh : (walls).upper j = some k := InterlacingWallIndices.unequal_upper_castSucc k
  let U := Q.equation j
  let lo (ω : Ω) := section6ContinuousCoord U.path ω - ContinuousMap.const _ 1
  let hi := section6ContinuousCoord (fun t ω => Y t ω k)
  have hLo : ∀ᵐ ω ∂μ, ∀ t, lo ω t = U.path t ω - 1 := by
    filter_upwards [U.continuous_path] with ω hc t
    change section6ContinuousCoord U.path ω t - 1 = _
    rw [section6ContinuousCoord_apply hc]
  have hHi : ∀ᵐ ω ∂μ, ∀ t, hi ω t = Y t ω k := by
    filter_upwards [hY] with ω hc t
    exact section6ContinuousCoord_apply ((continuous_apply k).comp hc) t
  have hNo : ∀ᵐ ω ∂μ, ∀ᵐ _ ∂(U.lowerPush ω).measure.restrict (Iic (r ω)), False := by
    simpa [hLow, MultilevelRowContact]
      using Q.lower_contact j
  let S : ReflectedPrefixEquation μ (B j) (hB j) F (hBa j) (hind j) σ b lo hi r :=
    { U with
      lower_bound := by
        filter_upwards [hLo] with ω hl t _
        rw [hl t]
        linarith
      upper_bound := by
        filter_upwards [hHi,Q.incidence,Q.readout] with ω hhi hI hX t ht
        rw [hhi t,(hX t ht j).1]
        exact (hI t ht).2.1 j k hHigh
      lower_contact := hNo.mono fun _ hn => hn.mono fun _ h => h.elim
      upper_contact := by
        filter_upwards [hHi,Q.upper_contact j,Q.readout] with ω hhi hC hX
        filter_upwards [hC,ae_restrict_mem measurableSet_Iic] with t hc ht
        rw [hhi t,(hX t ht j).1]
        rcases hc with ⟨w, hw, he⟩ | ⟨e, hw, _, _⟩
        · rw [hHigh] at hw
          obtain rfl := Option.some.inj hw
          exact he
        · simp [hHigh] at hw }
  refine ⟨lo,hi,S,Q.readout.mono (fun _ he t ht => he t ht j),?_⟩
  filter_upwards [hLo,hHi,Q.readout,U.continuous_lower,U.lower_zero,hNo]
    with ω hlo hhi hX hc h0 hn t ht
  refine ⟨(hlo t).trans (congrArg (· - 1) (hX t ht j).1),hhi t,?_⟩
  rw [← (hX t ht j).2.1]
  exact EqualRegularLeftStage.regulator_zero_through_of_no_contact _ hc h0 ht
    (contact := ∅) hn (fun _ _ => notMem_empty _)

end
end ExactSolIPS.Reuse
