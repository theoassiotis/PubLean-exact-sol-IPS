module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedPredeathPairAgreement
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedLowerCommonClock

/-! A source SDER specified only before its first lower collision or
physical death. The stopped-prefix equations carry the literal original
coefficients and wall contact, including initially weak interlacing. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- The finite lower death visible from strictly before that death. The
endpoint alternative uses the genuine physical interior. The collision
alternative is the vanishing gap of two adjacent lower coordinates. -/
def IsLowerDeathTrace {n : ℕ} (I : Set ℝ) (Y : ℝ≥0 → Fin (n+1) → ℝ) (d : ℝ≥0) : Prop :=
  (∃ (i : Fin (n+1)) (e : EReal), ((∀ r ∈ I, e < (r : EReal)) ∨ (∀ r ∈ I, (r : EReal) < e)) ∧
      Tendsto (fun t => (Y t i : EReal)) (𝓝[<] d) (𝓝 e)) ∨
    ∃ i : Fin n, Tendsto (fun t => Y t i.succ - Y t i.castSucc) (𝓝[<] d) (𝓝 0)

/-- An actual source pair with only local equations strictly before the
joint lower collision or endpoint death. No values at or beyond death
are used by the identification. -/
structure SuppliedPredeathSystem {Ω ι : Type*} {n : ℕ}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) {I : Set ℝ} (w : InterlacingWallIndices ι (Fin (n+1)))
    (x : ι → I) (y : Ω → Fin (n+1) → ℝ) where
  upper : ℝ≥0 → Ω → ι → ℝ
  lower : ℝ≥0 → Ω → Fin (n+1) → ℝ
  lifetime : Ω → WithTop ℝ≥0
  lifetime_isStoppingTime : IsStoppingTime ℱ lifetime
  upper_initial : ∀ᵐ ω ∂P, ∀ i, upper 0 ω i = (x i).val
  lower_initial : lower 0 =ᵐ[P] y
  lower_adapted : StronglyAdapted ℱ lower
  lower_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    (∀ i, lower t ω i ∈ I) ∧ StrictMono (lower t ω) ∧ ContinuousAt (fun s => lower s ω) t
  ranked_incidence : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    (∀ i k, w.lower i = some k → lower t ω k ≤ upper t ω i) ∧
    (∀ i k, w.upper i = some k → upper t ω i ≤ lower t ω k)
  lower_death : ∀ᵐ ω ∂P, ∀ d : ℝ≥0, lifetime ω = (d : WithTop ℝ≥0) →
    0 < d ∧ IsLowerDeathTrace I (fun t => lower t ω) d
  lower_prefix : ∀ (T : ℝ≥0) (r : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    ∃ U : ∀ i, UnreflectedPrefixEquation P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i))
      (hind (.inr i)) (fun z => Real.sqrt (2*a z)) (fun z => deriv a z-b z) r,
      ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (U i).path t ω = lower t ω i
  upper_prefix : ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    Nonempty (SuppliedRankedReflectedPrefix P (fun i => B (.inl i)) (fun i => hB (.inl i))
      ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i)) (fun z => Real.sqrt (2*a z))
      b w upper lower r)

namespace SuppliedPredeathSystem

variable {Ω ι : Type*} {n : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {x : ι → I} {y : Ω → Fin (n+1) → ℝ}
  (S : SuppliedPredeathSystem P B hB ℱ hBa hind a b w x y)

/-- Literal source observation of both coordinate rows. -/
def observation (t : ℝ≥0) (ω : Ω) : (ι → ℝ) × (Fin (n+1) → ℝ) :=
  (S.upper t ω,S.lower t ω)

theorem ae_lifetime_pos : ∀ᵐ ω ∂P, 0 < S.lifetime ω := by
  filter_upwards [S.lower_death] with ω h
  by_contra! h'
  have he : S.lifetime ω = (0 : WithTop ℝ≥0) := le_antisymm h' bot_le
  exact (lt_irrefl (0 : ℝ≥0)) ((h 0 he).1)

end SuppliedPredeathSystem

namespace RandomInitialTwoLevelCompactStage
open ScalarStartLaw

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {y : Ω → Fin (n+1) → ℝ} {w : InterlacingWallIndices ι (Fin (n+1))} {x : ι → I}

set_option quotPrecheck false
local notation "LowerFamily" =>
  ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱ
    (hBa (.inr i)) (hind (.inr i)) a (fun v => deriv a v-b v) E (fun ω => y ω i)

local notation "UpperConstruction" G =>
  InteriorStageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G w x

/-- The original source local equations determine the actual killed
reference on the very same Brownian basis. This reads the supplied row
only on the live side of its physical death. -/
theorem suppliedPredeathSystem_agrees_with_ranked_reference
    (S : SuppliedPredeathSystem P B hB ℱ hBa hind a b w x y)
    (G : LowerFamily) (C : UpperConstruction G)
    (hy : ∀ ω, StrictMono (y ω))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (L Ly K : ℝ≥0) (hb : LipschitzOnWith L b I)
    (hyb : LipschitzOnWith Ly (fun v => deriv a v-b v) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|) :
    let F := RandomInitialDualClock.prefixes G
    let τ := lifetime F w x C.outer C.inner C.prefixes
    S.lifetime =ᵐ[P] τ ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
        S.observation t ω = (path F w x C.outer C.prefixes t ω,RandomInitialDualClock.path G t ω) := by
  obtain ⟨hStages,hLife⟩ := predeathLowerLifetime_eq_reference_of_equations G S.lower
    S.lower_adapted S.lifetime S.lifetime_isStoppingTime S.lower_initial hy hNull
    S.lower_live S.lower_death S.lower_prefix hρ K Ly hnoise hyb
  exact C.supplied_pair_agreement_of_lower_stages S.upper S.lower S.lifetime S.upper_initial hy
    (hLife.mono fun _ h => h.1) hStages S.ranked_incidence S.upper_prefix L K hb hρ hnoise

end RandomInitialTwoLevelCompactStage
end InterlacingDiffusions.Stochastic
