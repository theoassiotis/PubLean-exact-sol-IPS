module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelLiveReference
public import InterlacingDiffusions.Kernel.MultilevelDriverGlue

/-! Adjoining successive original SDER rows to the reference array. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon InterlacingDiffusions.Multilevel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {I : Set ℝ}
  {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ}
  {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω-B n i s ω) inferInstance) (ℱ s) μ}

abbrev GTReferenceRowEquation (C : ℕ → MultilevelUpperCoefficients)
    (n : ℕ) (L : GTLiveReferenceRow μ ℱ n) (U : GTLiveReferenceRow μ ℱ (n+1)) (t : ℝ≥0) :=
  MultilevelOriginalRowPrefix μ (B (n+1)) (hB (n+1)) ℱ (hBa (n+1)) (hind (n+1))
    (C n).σ (C n).b (InterlacingWallIndices.unequal (n+1)) (C n).eL (C n).eU
    U.path L.path U.lowerPush U.upperPush (fun _ => t)

def GTReferenceBottomCausal (z : GTInteriorRow I 0)
    (U : GTLiveReferenceRow μ ℱ 0) (B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ t, ∃ f : GTInteriorRow I 0 × (Iic t → GTPhysicalRow 0) → (Iic t → GTInteriorRow I 0),
    Measurable f ∧ (fun ω => f (U.observe z 0 ω,rowDriverHistory B t 0 ω)) =ᵐ[μ]
      fun ω s => U.observe z s.val ω

def GTReferenceUpperCausal {n : ℕ} (z : ∀ n, GTInteriorRow I n)
    (L : GTLiveReferenceRow μ ℱ n) (U : GTLiveReferenceRow μ ℱ (n+1))
    (B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ t, ∃ f : (Iic t → GTInteriorRow I n) × (GTInteriorRow I (n+1) ×
      (Iic t → GTPhysicalRow (n+1))) → (Iic t → GTInteriorRow I (n+1)),
    Measurable f ∧ (fun ω => f ((fun (s : Iic t) => L.observe (z n) s.val ω),
      U.observe (z (n+1)) 0 ω,rowDriverHistory B t (n+1) ω)) =ᵐ[μ]
      fun ω s => U.observe (z (n+1)) s.val ω

variable (z : ∀ n, GTInteriorRow I n) (hI : IsOpen I)
  (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
  (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n))
  (ξ : ∀ n, Ω → GTInteriorRow I n) (noise : ∀ n, Ω → GTPhysicalPath n)
  (C : ℕ → MultilevelUpperCoefficients) (N : ℕ)

/-- Data constructed at each row of the same-basis induction. A row is
proved to stay in the strict interior if it will serve as a barrier. -/
structure GTReferenceRowContract (n : ℕ) (U : GTLiveReferenceRow μ ℱ n) : Prop where
  initial : ∀ᵐ ω ∂μ, U.path 0 ω = (ξ n ω).val
  markov : HasNaturalMarkovProperty μ (U.observe (z n)) (U.observe_measurable hI (z n)) (K n)
  at_time : ∀ t, ∀ᵐ ω ∂μ, U.path t ω ∈ (interiorStrictChamber I (n+1) : Set _)
  barrier : n < N → ∀ᵐ ω ∂μ, ∀ t, U.path t ω ∈ (interiorStrictChamber I (n+1) : Set _)

/-- Add one actual upper SDER row over the given lower physical path.
The local causal readouts use the row's own initial state and drivers. -/
structure GTReferenceUpperStep (n : ℕ) (L : GTLiveReferenceRow μ ℱ n) where
  upper : GTLiveReferenceRow μ ℱ (n+1)
  row : GTReferenceRowContract z hI K ξ N (n+1) upper
  domain : ∀ᵐ ω ∂μ, ∀ t i, upper.path t ω i ∈ (C n).domain
  equation : ∀ t, Nonempty (GTReferenceRowEquation (B := B) (hB := hB)
    (hBa := hBa) (hind := hind) C n L upper t)
  posterior : GTAdjacentPosterior z L upper (link n)
  causal : GTReferenceUpperCausal z L upper B
  factor : ∃ f : GTPhysicalPath n × (GTInteriorRow I (n+1) × GTPhysicalPath (n+1)) → GTPhysicalPath (n+1),
    Measurable f ∧
      (fun ω => f (L.continuousPath ω,ξ (n+1) ω,noise (n+1) ω)) =ᵐ[μ] upper.continuousPath

/-- The induction invariant through row `k+1`, including the exact
adjacent posteriors and the two regulators appearing in each equation. -/
structure GTReferenceThrough (k : ℕ) (X : GTReferenceFamily μ ℱ) : Prop where
  row : ∀ n ≤ k, GTReferenceRowContract z hI K ξ N n (X n)
  factor : ∀ n ≤ k, GTInitialPathFactor ξ noise (X n)
  bottom : GTReferenceBottomCausal (z 0) (X 0) B
  causal : ∀ n < k, GTReferenceUpperCausal z (X n) (X (n+1)) B
  domain : ∀ n < k, ∀ᵐ ω ∂μ, ∀ t i, (X (n+1)).path t ω i ∈ (C n).domain
  equation : ∀ n < k, ∀ t, Nonempty (GTReferenceRowEquation (B := B) (hB := hB)
    (hBa := hBa) (hind := hind) C n (X n) (X (n+1)) t)
  posterior : ∀ n < k, GTAdjacentPosterior z (X n) (X (n+1)) (link n)

set_option maxHeartbeats 900000 in
/-- Preserve every completed row while adjoining the next one. -/
theorem append_gtReference (k : ℕ) (X : GTReferenceFamily μ ℱ)
    (H : GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z hI K link ξ noise C N k X)
    (U : GTReferenceUpperStep (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z hI K link ξ noise C N k (X k)) :
    GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z hI K link ξ noise C N (k+1) (Function.update X (k+1) U.upper) := by
  let Y := Function.update X (k+1) U.upper
  have hOld (n : ℕ) (hn : n ≤ k) : Y n = X n := by
    exact Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hn)) _ _
  have hNew : Y (k+1) = U.upper := Function.update_self _ _ _
  have hFactor : GTInitialPathFactor ξ noise U.upper := by
    obtain ⟨f,hf,he⟩ := U.factor
    obtain ⟨g,hg,he'⟩ := H.factor k le_rfl
    exact adjacent_full_path_factor μ ξ noise k (X k).continuousPath U.upper.continuousPath g hg he' f hf he
  change GTReferenceThrough z hI K link ξ noise C N (k+1) Y
  constructor
  · intro n hn
    rcases Nat.eq_or_lt_of_le hn with rfl | h
    · rw [hNew]
      exact U.row
    · have hK := Nat.le_of_lt_succ h
      rw [hOld n hK]
      exact H.row n hK
  · intro n hn
    rcases Nat.eq_or_lt_of_le hn with rfl | h
    · rw [hNew]
      exact hFactor
    · have hK := Nat.le_of_lt_succ h
      rw [hOld n hK]
      exact H.factor n hK
  · rw [hOld 0 (Nat.zero_le _)]
    exact H.bottom
  · intro n hn
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with he | h
    · subst n
      rw [hOld k le_rfl,hNew]
      exact U.causal
    · rw [hOld n h.le,hOld (n+1) (Nat.succ_le_of_lt h)]
      exact H.causal n h
  · intro n hn
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with he | h
    · subst n
      rw [hNew]
      exact U.domain
    · rw [hOld (n+1) (Nat.succ_le_of_lt h)]
      exact H.domain n h
  · intro n hn t
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with he | h
    · subst n
      rw [hOld k le_rfl,hNew]
      exact U.equation t
    · rw [hOld n h.le,hOld (n+1) (Nat.succ_le_of_lt h)]
      exact H.equation n h t
  · intro n hn
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with he | h
    · subst n
      rw [hOld k le_rfl,hNew]
      exact U.posterior
    · rw [hOld n h.le,hOld (n+1) (Nat.succ_le_of_lt h)]
      exact H.posterior n h


/-- Finite induction on the supplied basis and supplied initial array. -/
theorem exists_gtReference_of_step
    (base : GTLiveReferenceRow μ ℱ 0) (hBase : GTReferenceRowContract z hI K ξ N 0 base)
    (hFactor : GTInitialPathFactor ξ noise base) (hCausal : GTReferenceBottomCausal (z 0) base B)
    (step : ∀ n < N, ∀ L : GTLiveReferenceRow μ ℱ n,
      GTReferenceRowContract z hI K ξ N n L → GTInitialPathFactor ξ noise L →
      Nonempty (GTReferenceUpperStep (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        z hI K link ξ noise C N n L)) :
    ∃ X : GTReferenceFamily μ ℱ,
      X 0 = base ∧ GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        z hI K link ξ noise C N N X := by
  classical
  have hP (k : ℕ) (hk : k ≤ N) : ∃ X : GTReferenceFamily μ ℱ,
      X 0 = base ∧ GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        z hI K link ξ noise C N k X := by
    induction k with
    | zero =>
      let X : GTReferenceFamily μ ℱ := Function.update
        (fun n => GTLiveReferenceRow.const (P := μ) (ℱ := ℱ) (z n).val) 0 base
      have h₀ : X 0 = base := Function.update_self _ _ _
      refine ⟨X,h₀,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
      · intro n hn
        have he : n = 0 := Nat.eq_zero_of_le_zero hn
        subst n
        exact h₀.symm ▸ hBase
      · intro n hn
        have he : n = 0 := Nat.eq_zero_of_le_zero hn
        subst n
        exact h₀.symm ▸ hFactor
      · exact h₀.symm ▸ hCausal
      · exact fun n h => (Nat.not_lt_zero n h).elim
      · exact fun n h => (Nat.not_lt_zero n h).elim
      · exact fun n h => (Nat.not_lt_zero n h).elim
      · exact fun n h => (Nat.not_lt_zero n h).elim
    | succ k ih =>
      obtain ⟨X,h₀,H⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨U⟩ := step k (Nat.lt_of_succ_le hk) (X k) (H.row k le_rfl) (H.factor k le_rfl)
      exact ⟨Function.update X (k+1) U.upper,
        (Function.update_of_ne (Nat.ne_of_lt (Nat.zero_lt_succ k)) _ _).trans h₀,
        append_gtReference z hI K link ξ noise C N k X H U⟩
  exact hP N le_rfl

namespace GTReferenceThrough

variable {k : ℕ} {X : GTReferenceFamily μ ℱ}
  (H : GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    z hI K link ξ noise C N k X)

/-- Recover all finite causal readouts including their dependence on the
lower initial data and the disjoint coordinate driver prefixes. -/
def rowCausalMaps (t : ℝ≥0) : RowCausalMaps μ (X.observe z) (rowDriverHistory B t) t k where
  bottom := (H.bottom t).choose
  bottom_measurable := (H.bottom t).choose_spec.1
  bottom_eq := (H.bottom t).choose_spec.2
  upper := fun n hn => ((H.causal n hn) t).choose
  upper_measurable := fun n hn => ((H.causal n hn) t).choose_spec.1
  upper_eq := fun n hn => ((H.causal n hn) t).choose_spec.2

end GTReferenceThrough

end InterlacingDiffusions.Stochastic.ScalarStartLaw
