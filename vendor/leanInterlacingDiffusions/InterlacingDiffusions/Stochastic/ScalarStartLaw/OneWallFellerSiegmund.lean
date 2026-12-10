module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSiegmundLimit
public import InterlacingDiffusions.Stochastic.FellerOneWallNonarrival
public import InterlacingDiffusions.Stochastic.FellerNonarrival
public import InterlacingDiffusions.Stochastic.RegularOneWallConstruction

/-! Appendix 6 Feller data discharge the physical one-wall comparison.
The opposite end can be entrance, exit, or natural, retaining finite
physical absorption whenever the source classification permits it. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall x y : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall} {J : ScalarInteriorExhaustion I y}

theorem ScalarInteriorFamily.absorbedPath_ne_oppositeEndpoint_ae_of_fellerSigma_eq_top
    (F : ScalarInteriorFamily P B hB ℱ hBa hind a b J)
    (E : ScalarOneWallExhaustion I isLower wall) (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k q = ⊤
      else scalarFellerLowerSigma a b I c k q = ⊤) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, F.absorbedPath t ω ≠ E.oppositeEndpoint := by
  have hy : y ∈ I := J.inside 0 ⟨(J.lower_initial 0).le,(J.upper_initial 0).le⟩
  have hNe : (y : EReal) ≠ E.oppositeEndpoint := E.coe_ne_oppositeEndpoint_of_mem (mem_insert_of_mem _ hy)
  have hNo : ∀ᵐ ω ∂P, ¬ (∃ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) ∧
      F.endpoint ω = E.oppositeEndpoint) := by
    cases isLower
    · have h := F.lower_endpoint_measure_zero_of_fellerSigma_eq_top hnull R hc hk hq hSigma
      have he : ∀ᵐ ω ∂P, ¬ (∃ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) ∧
          F.endpoint ω < (y : EReal)) := by
        simpa only [ae_iff,not_not] using h
      filter_upwards [he] with ω he hs
      obtain ⟨L,hL,hOpp⟩ := hs
      have hLt : E.oppositeEndpoint < (y : EReal) :=
        lt_of_le_of_ne (coe_mem_scalarAbsorbingBounds hy).1 hNe.symm
      exact he ⟨L,hL,by rw [hOpp]; exact hLt⟩
    · have h := F.upper_endpoint_measure_zero_of_fellerSigma_eq_top hnull R hc hk hq hSigma
      have he : ∀ᵐ ω ∂P, ¬ (∃ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) ∧
          (y : EReal) < F.endpoint ω) := by
        simpa only [ae_iff,not_not] using h
      filter_upwards [he] with ω he hs
      obtain ⟨L,hL,hOpp⟩ := hs
      have hLt : (y : EReal) < E.oppositeEndpoint :=
        lt_of_le_of_ne (coe_mem_scalarAbsorbingBounds hy).2 hNe
      exact he ⟨L,hL,by rw [hOpp]; exact hLt⟩
  filter_upwards [hNo,F.path_mem_before_lifetime] with ω hNo hi
  by_cases h : (t : WithTop ℝ≥0) < F.lifetime ω
  · rw [ScalarInteriorFamily.absorbedPath,ite_eq_left h]
    exact E.coe_ne_oppositeEndpoint_of_mem (mem_insert_of_mem _ (hi t h))
  · rw [ScalarInteriorFamily.absorbedPath,ite_eq_right h]
    obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (le_of_not_gt h))
    exact fun hOpp => hNo ⟨L,hL.symm,hOpp⟩

namespace ScalarStartLaw

open Analysis

/-- Exact physical Siegmund comparison with one regular reflecting primal
wall and an opposite natural, entrance, or exit endpoint. The full dual
law absorbs at the regular physical wall; the original primal and dual
laws retain all accessible opposite-end atoms permitted by Appendix 6. -/
theorem regularReflecting_absorbed_siegmund_of_opposite_nonregular_noYW
    (X : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E (fun _ => x))
    (Y : ScalarInteriorFamily P B hB ℱ hBa hind a (fun z => deriv a z - b z) J)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
        else scalarFellerLowerSigma a b I c k q = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))
    (hx : x ∈ I) (hy : y ∈ I) (t : ℝ≥0) :
    (X.absorbedLaw t).real (Iic (y : EReal)) = (Y.absorbedLaw t).real (Ici (x : EReal)) := by
  rcases hEnd with hX | hY
  · exact regularReflecting_absorbed_siegmund_of_opposite_nonarrival_noYW X Y R D hnull
      hx hy t false (fun _ => X.lifetime_eq_top_ae_of_opposite_fellerSigma_eq_top R D hc hk hq hX)
      (fun h => Bool.noConfusion h)
  · have hkDual : 0 < 1 / (a c * k) := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
    have hSigma : if isLower then
          scalarFellerUpperSigma a (fun z => deriv a z - b z) I c (1 / (a c * k)) q = ⊤
        else scalarFellerLowerSigma a (fun z => deriv a z - b z) I c (1 / (a c * k)) q = ⊤ := by
      cases isLower
      · exact (R.dual_fellerLowerSigma_eq_lowerN hc hk hq).trans hY
      · exact (R.dual_fellerUpperSigma_eq_upperN hc hk hq).trans hY
    exact regularReflecting_absorbed_siegmund_of_opposite_nonarrival_noYW X Y R D hnull
      hx hy t true (fun h => Bool.noConfusion h)
      (fun _ => Y.absorbedPath_ne_oppositeEndpoint_ae_of_fellerSigma_eq_top E R.dual hnull hc hkDual hq hSigma t)


set_option linter.unusedVariables false in
theorem regularReflecting_absorbed_siegmund_of_opposite_nonregular
    (X : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E (fun _ => x))
    (Y : ScalarInteriorFamily P B hB ℱ hBa hind a (fun z => deriv a z - b z) J)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
        else scalarFellerLowerSigma a b I c k q = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))
    (hx : x ∈ I) (hy : y ∈ I) (t : ℝ≥0) :
    (X.absorbedLaw t).real (Iic (y : EReal)) = (Y.absorbedLaw t).real (Ici (x : EReal)) :=
  regularReflecting_absorbed_siegmund_of_opposite_nonregular_noYW X Y R D hnull hc hk hq hEnd hx hy t


/-- The (BC+) chart construction produces the genuine reflected process,
and the full dual law satisfies the same comparison at every time. -/
theorem exists_regularReflecting_absorbed_siegmund_of_opposite_nonregular_noYW
    (Y : ScalarInteriorFamily P B hB ℱ hBa hind a (fun z => deriv a z - b z) J)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hWall : wall ∈ closure I) (hSide : ∀ z ∈ I, if isLower then wall < z else z < wall)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
        else scalarFellerLowerSigma a b I c k q = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))
    (hx : x ∈ I) (hy : y ∈ I) :
    ∃ E : ScalarOneWallExhaustion I isLower wall,
      ∃ X : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E (fun _ => x),
        ∀ t : ℝ≥0, (X.absorbedLaw t).real (Iic (y : EReal)) =
          (Y.absorbedLaw t).real (Ici (x : EReal)) := by
  obtain ⟨E,⟨X⟩⟩ := exists_scalarOneWallLifetime_of_bcPlus_noYW hB ℱ hBa hind hnull R isLower D
    hWall hSide (mem_insert_of_mem wall hx)
  exact ⟨E,X,fun t => regularReflecting_absorbed_siegmund_of_opposite_nonregular_noYW X Y R D
    hnull hc hk hq hEnd hx hy t⟩

end ScalarStartLaw
end InterlacingDiffusions.Stochastic
