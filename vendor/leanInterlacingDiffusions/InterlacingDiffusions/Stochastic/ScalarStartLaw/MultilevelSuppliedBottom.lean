module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomReference

/-! Apply the constructed scalar bottom to the actual original bottom
equations on the announced predeath stopping prefixes of (32). -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB0 : IsBrownianReal (B 0 0) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa0 : StronglyAdapted ℱ (B 0 0)}
  {hind0 : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B 0 0 t ω - B 0 0 s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ}

/-- On the bottom row of a nontrivial array, (32) has no moving-wall
pushes. The named scalar path and zero regulators are retained through
each supplied closed stopping prefix. -/
structure GTSuppliedBottomPrefix
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B₀ : ℝ≥0 → Ω → ℝ) (hB₀ : IsBrownianReal B₀ P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa₀ : StronglyAdapted ℱ B₀)
    (hind₀ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (X LP UP : ℝ≥0 → Ω → GTPhysicalRow 0) (r : Ω → ℝ≥0) where
  equation : UnreflectedPrefixEquation P B₀ hB₀ ℱ hBa₀ hind₀ (fun x => Real.sqrt (2*a x)) b r
  path_eq : ∀ᵐ ω ∂P, ∀ t ≤ r ω, equation.path t ω = X t ω 0
  zero_pushes : ∀ᵐ ω ∂P, ∀ t ≤ r ω, LP t ω = 0 ∧ UP t ω = 0

/-- The actual reflecting presentation of the first row of a nontrivial
array has an unreflected form when neither side supplies physical contact. -/
theorem GTSuppliedBottomPrefix.of_absent_contacts
    {lo hi : Ω → C(ℝ≥0,ℝ)} {r : Ω → ℝ≥0} (X LP UP : ℝ≥0 → Ω → GTPhysicalRow 0)
    (U : ReflectedPrefixEquation P (B 0 0) hB0 ℱ hBa0 hind0
      (fun x => Real.sqrt (2*a x)) b lo hi r)
    (hPath : ∀ᵐ ω ∂P, ∀ t ≤ r ω, U.path t ω = X t ω 0)
    (hPush : ∀ᵐ ω ∂P, ∀ t ≤ r ω, U.lowerPush ω t = LP t ω 0 ∧ U.upperPush ω t = UP t ω 0)
    (hLo : ∀ᵐ ω ∂P, ∀ᵐ _ ∂(U.lowerPush ω).measure.restrict (Iic (r ω)), False)
    (hHi : ∀ᵐ ω ∂P, ∀ᵐ _ ∂(U.upperPush ω).measure.restrict (Iic (r ω)), False) :
    Nonempty (GTSuppliedBottomPrefix P (B 0 0) hB0 ℱ hBa0 hind0 a b X LP UP r) := by
  have hK := reflectedPrefix_pushes_zero_of_no_support U hLo hHi
  refine ⟨⟨unreflectedPrefix_of_zero_pushes U hK,hPath,?_⟩⟩
  filter_upwards [hPush,hK] with ω hp hk t ht
  have he (i : Fin 1) : i = 0 := by omega
  exact ⟨funext fun i => by rw [he i]; exact (hp t ht).1.symm.trans (hk t ht).1,
    funext fun i => by rw [he i]; exact (hp t ht).2.symm.trans (hk t ht).2⟩

variable {z : ∀ n, GTInteriorRow I n} {hI : IsOpen I}
  {K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n)}
  {ξ : ∀ n, Ω → GTInteriorRow I n} {noise : ∀ n, Ω → GTPhysicalPath n} {N : ℕ}
  (U : GTReferenceBottomStep (B := B) z hI K ξ noise N hB0 hBa0 hind0 a b)

/-- Agreement with the actual source bottom equations on every bounded
barrier announcement used in the supplied-array comparison. -/
theorem GTReferenceBottomStep.agrees_with_supplied_at_barrier_stops
    (X LP UP : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n)
    (hA : ∀ n : BarrierRow N, StronglyAdapted ℱ (X n.val))
    (hC : ∀ n : BarrierRow N, ∀ᵐ ω ∂P, Continuous (fun t => X n.val t ω))
    (hInit : ∀ n : BarrierRow N, ∀ᵐ ω ∂P, StrictMono (X n.val 0 ω))
    (hInit₀ : X 0 0 =ᵐ[P] fun ω => (ξ 0 ω).val)
    (hNull : ∀ Z : Set Ω, P Z = 0 → MeasurableSet[ℱ 0] Z)
    (hPrefix : ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
      (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω) →
      Nonempty (GTSuppliedBottomPrefix P (B 0 0) hB0 ℱ hBa0 hind0 a b (X 0) (LP 0) (UP 0) r)) :
    ∀ j, ∀ᵐ ω ∂P, ∀ t ≤ gtBarrierPrefixStop X N j ω,
      X 0 t ω = U.bottom.path t ω ∧ LP 0 t ω = U.bottom.lowerPush t ω ∧ UP 0 t ω = U.bottom.upperPush t ω := by
  obtain ⟨hStop,hBound,hCoal⟩ := gtBarrierPrefixStop_contract ℱ X N hA hC hInit hNull
  intro j
  let q (t : ℝ≥0) (ω : Ω) := gtBarrierCollisionSensor X N t ω - 1/(j+1 : ℝ)
  let T : ℝ≥0 := j+1
  obtain ⟨S⟩ := hPrefix (gtBarrierPrefixStop X N j) (hStop j) ⟨T,hBound j⟩
    (hCoal.mono fun _ h => h.2.2.1 j)
  have hqa : StronglyAdapted ℱ q := fun t =>
    (gtBarrierCollisionSensor_adapted ℱ X N hA t).sub stronglyMeasurable_const
  have hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω) := by
    filter_upwards [ae_all_iff.mpr hC] with ω hc
    exact (gtBarrierCollisionSensor_continuous X N ω hc).sub continuous_const
  have h0 : S.equation.path 0 =ᵐ[P] fun ω => (ξ 0 ω).val 0 := by
    filter_upwards [S.path_eq,hInit₀] with ω hp hi
    exact (hp 0 bot_le).trans (congrFun hi 0)
  have hEq := U.supplied_agreement q T hqa hqc S.equation h0
  filter_upwards [hEq,S.path_eq,S.zero_pushes] with ω he hp hk t ht
  refine ⟨funext fun i => ?_,?_,?_⟩
  · have hi : i = 0 := by omega
    rw [hi]
    exact (hp t ht).symm.trans (he t ht)
  · rw [U.lowerPush_zero]
    exact (hk t ht).1
  · rw [U.upperPush_zero]
    exact (hk t ht).2

end InterlacingDiffusions.Stochastic.ScalarStartLaw
