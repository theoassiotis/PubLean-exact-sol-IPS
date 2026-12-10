module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPredeathRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedPredeathSystem
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointSupplied

/-! The original adjacent equations of the array present the same paths
and both original pushes in each of the endpoint-specific causal proofs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelOriginalRowPrefix

open OneWallRegularTwoLevelStage TwoRegularJointStage

variable {Ω ι κ : Type*} [Preorder κ] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {w : InterlacingWallIndices ι κ}
  {eL eU : Option ℝ} {r : Ω → ℝ≥0}
  {X LP UP : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → κ → ℝ}

omit [Preorder κ] in
private theorem rank_contact_of_none {k : Option κ} {y : κ → ℝ} {x : ℝ}
    (h : MultilevelRowContact k none y x) :
    ∃ j, k = some j ∧ x = y j := by
  rcases h with hr | ⟨_,_,he,_⟩
  · exact hr
  · cases he

omit [Preorder κ] in
private theorem rank_or_fixed_contact {k : Option κ} {y : κ → ℝ} {x e : ℝ}
    (h : MultilevelRowContact k (some e) y x) :
    (k = none ∧ x = e) ∨ ∃ j, k = some j ∧ x = y j := by
  rcases h with hr | ⟨v,hk,he,hx⟩
  · exact Or.inr hr
  · exact Or.inl ⟨hk,hx.trans (Option.some.inj he).symm⟩

/-- The interior chart sees exactly the true moving contacts. -/
def toRanked
    (U : MultilevelOriginalRowPrefix P B hB ℱ hBa hind σ b w none none X Y LP UP r) :
    SuppliedRankedReflectedPrefix P B hB ℱ hBa hind σ b w X Y r where
  lower := U.lower
  upper := U.upper
  equation := U.equation
  path_eq := U.readout.mono fun _ h t ht i => (h t ht i).1
  lower_rank i := by
    exact (U.lower_contact i).mono fun _ h => h.mono fun _ => rank_contact_of_none
  upper_rank i := by
    exact (U.upper_contact i).mono fun _ h => h.mono fun _ => rank_contact_of_none

/-- The original rank and endpoint contacts give the one-regular-wall
format on either orientation of the physical interval. -/
def toOneWall {isLower : Bool} {wall : ℝ}
    (U : MultilevelOriginalRowPrefix P B hB ℱ hBa hind σ b w
      (if isLower then some wall else none) (if isLower then none else some wall) X Y LP UP r) :
    SuppliedOneWallRankedReflectedPrefix P B hB ℱ hBa hind σ b w isLower wall X Y r where
  lower := U.lower
  upper := U.upper
  equation := U.equation
  path_eq := U.readout.mono fun _ h t ht i => (h t ht i).1
  lower_support i := (U.lower_contact i).mono fun _ h => h.mono fun _ hh => by
    cases isLower with
    | false => exact Or.inr (rank_contact_of_none hh)
    | true =>
      rcases rank_or_fixed_contact hh with ⟨hk,hx⟩ | hr
      · exact Or.inl ⟨by simp [physicalLower,hk],hx⟩
      · exact Or.inr hr
  upper_support i := (U.upper_contact i).mono fun _ h => h.mono fun _ hh => by
    cases isLower with
    | false =>
      rcases rank_or_fixed_contact hh with ⟨hk,hx⟩ | hr
      · exact Or.inl ⟨by simp [physicalUpper,hk],hx⟩
      · exact Or.inr hr
    | true => exact Or.inr (rank_contact_of_none hh)

/-- The two-regular-wall format records either the corresponding
genuine exterior endpoint or the original moving wall. -/
def toTwoWall {l u : ℝ}
    (U : MultilevelOriginalRowPrefix P B hB ℱ hBa hind σ b w (some l) (some u) X Y LP UP r) :
    SuppliedTwoRegularRankedReflectedPrefix P B hB ℱ hBa hind σ b w l u X Y r where
  lower := U.lower
  upper := U.upper
  equation := U.equation
  path_eq := U.readout.mono fun _ h t ht i => (h t ht i).1
  lower_support i := by
    exact (U.lower_contact i).mono fun _ h => h.mono fun _ => rank_or_fixed_contact
  upper_support i := by
    exact (U.upper_contact i).mono fun _ h => h.mono fun _ => rank_or_fixed_contact

/-- Actual incidence with the preceding row is read through any
deterministic horizon, and hence simultaneously for all times. -/
theorem allTime_ranked_incidence
    (hSupplied : ∀ T : ℝ≥0, Nonempty (MultilevelOriginalRowPrefix P B hB ℱ hBa hind
      σ b w eL eU X Y LP UP (fun _ => T))) :
    ∀ᵐ ω ∂P, ∀ t,
      (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
      (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k) := by
  have hN (m : ℕ) := ((hSupplied m).some).incidence
  filter_upwards [ae_all_iff.mpr hN] with ω h t
  obtain ⟨m,hm⟩ := exists_nat_ge t
  exact ⟨(h m t hm).1,(h m t hm).2.1⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelOriginalRowPrefix
