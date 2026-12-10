module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayUnitEquation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayConstruction

/-! The actual strict-start reference is the same pathwise map as the
deterministic closed Gelfand–Tsetlin construction, on the same drivers. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ} {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω-B n i s ω) inferInstance) (ℱ s) μ}
  {ξ : ∀ n, Ω → GTInteriorRow (univ : Set ℝ) n} {N : ℕ}
  {ν : Measure (GTInteriorRow (univ : Set ℝ) N)}
  (G : BrownianGTArrayOnBasis (B := B) hB hBa hind ξ N ν)
  (D : Ω → ClosedGTInputs)
  (hDrive : ∀ᵐ ω ∂μ, ∀ n ≤ N, ∀ i t,
    (D ω).path n i t = (ξ n ω).val i + B n i t ω)

include hDrive in
set_option maxHeartbeats 1800000 in
private theorem ae_closedGTStep_eq (n : ℕ) (hn : n < N) :
    ∀ᵐ ω ∂μ,
      (∀ (t : ℝ≥0) (i : Fin (n+1)), (G.ref n).path t ω i = closedGTMap (D ω) n i t) →
      ∀ (t : ℝ≥0) (i : Fin (n+2)), (G.ref (n+1)).path t ω i = closedGTMap (D ω) (n+1) i t := by
  classical
  have hOn (m : ℕ) :
      ∀ᵐ ω ∂μ,
        (∀ (t : ℝ≥0) (i : Fin (n+1)), (G.ref n).path t ω i = closedGTMap (D ω) n i t) →
        ∀ t ≤ (m : ℝ≥0), ∀ i,
          (G.ref (n+1)).path t ω i = closedGTMap (D ω) (n+1) i t := by
    let T : ℝ≥0 := m
    let S := (G.upper_equation n hn T).some
    have hCoord (i : Fin (n+2)) : ∀ᵐ ω ∂μ,
        Continuous (fun t => (S.equation i).path t ω) ∧
        Continuous ((S.equation i).lowerPush ω) ∧ Continuous ((S.equation i).upperPush ω) ∧
        (S.equation i).lowerPush ω 0 = 0 ∧ (S.equation i).upperPush ω 0 = 0 := by
      filter_upwards [(S.equation i).continuous_path,(S.equation i).continuous_lower,
        (S.equation i).continuous_upper,(S.equation i).lower_zero,(S.equation i).upper_zero]
        with ω h hp hq hl hu
      exact ⟨h,hp,hq,hl,hu⟩
    filter_upwards [ae_all_iff.mpr hCoord, S.readout,S.incidence,
      ae_all_iff.mpr S.lower_contact,ae_all_iff.mpr S.upper_contact,
      G.ae_unit_path_equation (n+1) (Nat.succ_le_of_lt hn),hDrive]
        with ω hc hr hi hL hU hEq hD hPrev t ht i
    let E := closedGTStep (D ω) n
    let X (j : Fin (n+2)) : C(ℝ≥0,ℝ) := ⟨fun t => (S.equation j).path t ω,(hc j).1⟩
    let A (j : Fin (n+2)) := (S.equation j).lowerPush ω
    let C (j : Fin (n+2)) := (S.equation j).upperPush ω
    have hX (r : ℝ≥0) (hrT : r ≤ T) (j : Fin (n+2)) :
        X j r = (G.ref (n+1)).path r ω j := (hr r hrT j).1
    have hE (r : ℝ≥0) (hrT : r ≤ T) (j : Fin (n+2)) :
        X j r = E.input j r + A j r - C j r := by
      change X j r = (D ω).path (n+1) j r + (S.equation j).lowerPush ω r - (S.equation j).upperPush ω r
      rw [hX r hrT j,hD (n+1) (Nat.succ_le_of_lt hn) j r,(hr r hrT j).2.1,(hr r hrT j).2.2]
      exact hEq r j
    have hBound (r : ℝ≥0) (hrT : r ≤ T) :
        (∀ i k, (InterlacingWallIndices.unequal (n+1)).lower i = some k → E.walls k r ≤ X i r) ∧
        (∀ i k, (InterlacingWallIndices.unequal (n+1)).upper i = some k → X i r ≤ E.walls k r) := by
      constructor
      · intro j k h
        change closedGTMap (D ω) n k r ≤ X j r
        rw [← hPrev r k,hX r hrT j]
        exact (hi r hrT).1 j k h
      · intro j k h
        change X j r ≤ closedGTMap (D ω) n k r
        rw [← hPrev r k,hX r hrT j]
        exact (hi r hrT).2.1 j k h
    have hWall (r : ℝ≥0) : (fun k => E.walls k r) = (G.ref n).path r ω :=
      funext fun k => (hPrev r k).symm
    have hAL (j : Fin (n+2)) : ∀ᵐ r ∂(A j).measure.restrict (Iic T),
        MultilevelRowContact ((InterlacingWallIndices.unequal (n+1)).lower j) none
          (fun k => E.walls k r) (X j r) := by
      filter_upwards [hL j,ae_restrict_mem measurableSet_Iic] with r h hrT
      rw [hWall,hX r hrT j]
      exact h
    have hCU (j : Fin (n+2)) : ∀ᵐ r ∂(C j).measure.restrict (Iic T),
        MultilevelRowContact ((InterlacingWallIndices.unequal (n+1)).upper j) none
          (fun k => E.walls k r) (X j r) := by
      filter_upwards [hU j,ae_restrict_mem measurableSet_Iic] with r h hrT
      rw [hWall,hX r hrT j]
      exact h
    have hPath := closedUnequal_eq_of_ranked_prefix E T X A C
      (fun j => (hc j).2.1) (fun j => (hc j).2.2.1) (fun j => (hc j).2.2.2.1)
      (fun j => (hc j).2.2.2.2) hE hBound hAL hCU
    rw [closedGTMap_succ,← hX t ht i]
    exact hPath t ht i
  filter_upwards [ae_all_iff.mpr hOn] with ω hm hPrev t i
  obtain ⟨m,ht⟩ := exists_nat_ge t
  exact hm m hPrev t ht i

include hDrive in
/-- The actual reference and the closed-wall map agree simultaneously
at every time and coordinate through the selected top row. -/
theorem BrownianGTArrayOnBasis.ae_eq_closedGTMap :
    ∀ᵐ ω ∂μ, ∀ n ≤ N, ∀ t i, (G.ref n).path t ω i = closedGTMap (D ω) n i t := by
  have hStep (n : ℕ) : ∀ᵐ ω ∂μ, n < N →
      (∀ (t : ℝ≥0) (i : Fin (n+1)), (G.ref n).path t ω i = closedGTMap (D ω) n i t) →
      ∀ (t : ℝ≥0) (i : Fin (n+2)), (G.ref (n+1)).path t ω i = closedGTMap (D ω) (n+1) i t := by
    by_cases hn : n < N
    · exact (ae_closedGTStep_eq G D hDrive n hn).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hn h).elim
  filter_upwards [ae_all_iff.mpr hStep,G.ae_unit_path_equation 0 (Nat.zero_le _),hDrive]
      with ω hS hBottom hI n hn
  induction n with
  | zero =>
    intro t i
    rw [closedGTMap_bottom,hI 0 hn i t]
    simpa [G.lowerPush_zero,G.upperPush_zero] using hBottom t i
  | succ n ih =>
    have ht := Nat.lt_of_succ_le hn
    exact hS n ht (ih ht.le)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
