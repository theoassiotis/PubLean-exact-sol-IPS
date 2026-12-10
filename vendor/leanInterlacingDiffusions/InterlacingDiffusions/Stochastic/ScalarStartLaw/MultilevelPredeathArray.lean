module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPredeathRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBarrierStops

/-! Same-basis uniqueness up to the literal source barrier clock on the
original Brownian basis, and closure at a possible finite collision. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Coefficient and physical-wall data used in the original unequal
row equation. The scalar base does not require a YW drift assumption. -/
structure MultilevelUpperCoefficients where
  σ : ℝ → ℝ
  b : ℝ → ℝ
  domain : Set ℝ
  eL : Option ℝ
  eU : Option ℝ
  ρ : ℝ → ℝ
  modulus : Analysis.YWModulusData ρ
  K : ℝ≥0
  noise_le : ∀ x ∈ domain, ∀ y ∈ domain, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|
  L : ℝ≥0
  drift_lipschitz : LipschitzOnWith L b domain
  wall_order : ∀ a d, eL = some a → eU = some d → a < d

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
  {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) P}
  {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i s ω) inferInstance) (ℱ s) P}

/-- The literal source unequal ranks and original (32) for row `n+2`,
including its named increasing processes. -/
abbrev MultilevelOriginalUpperPrefix
    (C : ℕ → MultilevelUpperCoefficients)
    (X LP UP : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (n : ℕ) (r : Ω → ℝ≥0) :=
  MultilevelOriginalRowPrefix P (B (n+1)) (hB (n+1)) ℱ (hBa (n+1)) (hind (n+1))
    (C n).σ (C n).b (InterlacingWallIndices.unequal (n+1)) (C n).eL (C n).eU
    (X (n+1)) (X n) (LP (n+1)) (UP (n+1)) r

set_option maxHeartbeats 900000 in
/-- The supplied stopped array agrees with its same-basis reference
whenever the reference solves the actual triangular equations and
its barrier rows remain live. The reference's existence and laws
are proved separately. -/
theorem ae_gtArray_agreement_of_original_prefixes
    (N : ℕ) (C : ℕ → MultilevelUpperCoefficients)
    (X X' LP UP LP' UP' : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (hA : ∀ n : BarrierRow N, StronglyAdapted ℱ (X n.val))
    (hXc : ∀ n ≤ N, ∀ᵐ ω ∂P, Continuous (fun t => X n t ω))
    (hXc' : ∀ n ≤ N, ∀ᵐ ω ∂P, Continuous (fun t => X' n t ω))
    (hInitial : ∀ n ≤ N, X n 0 =ᵐ[P] X' n 0)
    (hSinit : ∀ n : BarrierRow N, ∀ᵐ ω ∂P, StrictMono (X n.val 0 ω))
    (hStrict : ∀ n < N, ∀ᵐ ω ∂P, ∀ t, StrictMono (X' n t ω))
    (hL : ∀ n < N, ∀ a, (C n).eL = some a → ∀ᵐ ω ∂P, ∀ t k, a < X' n t ω k)
    (hU : ∀ n < N, ∀ a, (C n).eU = some a → ∀ᵐ ω ∂P, ∀ t k, X' n t ω k < a)
    (hDom : ∀ n < N, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω →
      ∀ i, X (n+1) t ω i ∈ (C n).domain)
    (hDom' : ∀ n < N, ∀ᵐ ω ∂P, ∀ t i, X' (n+1) t ω i ∈ (C n).domain)
    (hNull : ∀ Z : Set Ω, P Z = 0 → MeasurableSet[ℱ 0] Z)
    (hBottom : ∀ j, ∀ᵐ ω ∂P, ∀ t ≤ gtBarrierPrefixStop X N j ω,
      X 0 t ω = X' 0 t ω ∧ LP 0 t ω = LP' 0 t ω ∧ UP 0 t ω = UP' 0 t ω)
    (hSupplied : ∀ n < N, ∀ r : Ω → ℝ≥0,
      IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
      (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω) →
      Nonempty (MultilevelOriginalUpperPrefix (B := B) (hB := hB) (hBa := hBa) (hind := hind) C X LP UP n r))
    (hRef : ∀ n < N, ∀ T : ℝ≥0,
      Nonempty (MultilevelOriginalUpperPrefix (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        C X' LP' UP' n (fun _ => T))) :
    ∀ᵐ ω ∂P, gtFirstBarrierCollisionTime X N ω = ⊤ ∧
      ∀ t n, n ≤ N → X n t ω = X' n t ω ∧ LP n t ω = LP' n t ω ∧ UP n t ω = UP' n t ω := by
  obtain ⟨hStop,hBound,hCoal⟩ := gtBarrierPrefixStop_contract ℱ X N hA
    (fun n => hXc n.val n.property.2.le) hSinit hNull
  have hStage (j : ℕ) : ∀ᵐ ω ∂P, ∀ n ≤ N, ∀ t ≤ gtBarrierPrefixStop X N j ω,
      X n t ω = X' n t ω ∧ LP n t ω = LP' n t ω ∧ UP n t ω = UP' n t ω := by
    let q := fun t ω => gtBarrierCollisionSensor X N t ω - 1/(j+1 : ℝ)
    let T : ℝ≥0 := j+1
    have hqa : StronglyAdapted ℱ q := fun t =>
      (gtBarrierCollisionSensor_adapted ℱ X N hA t).sub stronglyMeasurable_const
    have hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω) := by
      filter_upwards [ae_all_iff.mpr (fun n : BarrierRow N => hXc n.val n.property.2.le)] with ω hc
      exact (gtBarrierCollisionSensor_continuous X N ω hc).sub continuous_const
    have hCut : ∀ᵐ ω ∂P, (gtBarrierPrefixStop X N j ω : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω :=
      hCoal.mono fun _ h => h.2.2.1 j
    apply ae_all_iff.mpr
    intro n
    induction n with
    | zero => exact (hBottom j).mono fun _ h _ => h
    | succ n ih =>
      by_cases hn : n < N
      · obtain ⟨S⟩ := hSupplied n hn _ (hStop j) ⟨T,hBound j⟩ hCut
        obtain ⟨R⟩ := hRef n hn T
        have hY := ih.mono fun _ h t ht => (h hn.le t ht).1
        have hD : ∀ᵐ ω ∂P, ∀ t ≤ gtBarrierPrefixStop X N j ω, ∀ i, X (n+1) t ω i ∈ (C n).domain := by
          filter_upwards [hDom n hn,hCut] with ω hd hc t ht
          exact hd t ((WithTop.coe_le_coe.mpr ht).trans_lt hc)
        have h := S.agreement R q T (Eventually.of_forall fun _ => le_rfl)
          (Eventually.of_forall (hBound j)) hqa hqc (hXc n hn.le) (hXc' n hn.le) hY
          (hStrict n hn) (hL n hn) (hU n hn) (C n).wall_order
          (C n).modulus (C n).K (C n).noise_le hD
          ((hDom' n hn).mono fun _ g t _ => g t)
          (C n).L (C n).drift_lipschitz (hInitial (n+1) (Nat.succ_le_of_lt hn))
        exact h.mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => (hn (Nat.lt_of_succ_le h)).elim
  have hBefore : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω →
      ∀ n ≤ N, X n t ω = X' n t ω ∧ LP n t ω = LP' n t ω ∧ UP n t ω = UP' n t ω := by
    filter_upwards [hCoal,ae_all_iff.mpr hStage] with ω hc hs t ht n hn
    obtain ⟨j,hj⟩ := (hc.2.2.2 t ht).exists
    exact hs j n hn t hj.le
  filter_upwards [hBefore,
    ae_all_iff.mpr (fun n : BarrierRow N => hXc n.val n.property.2.le),
    ae_all_iff.mpr (fun n : BarrierRow N => hXc' n.val n.property.2.le),
    ae_all_iff.mpr (fun n : BarrierRow N => hInitial n.val n.property.2.le),
    ae_all_iff.mpr (fun n : BarrierRow N => hStrict n.val n.property.2)] with ω h hx hy hi hs
  have hl := gtFirstBarrierCollisionTime_eq_top_of_predeath_agreement X X' N ω hx hy hi
    (fun t ht n => (h t ht n.val n.property.2.le).1) hs
  exact ⟨hl,fun t n hn => h t (hl.symm ▸ WithTop.coe_lt_top t) n hn⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
