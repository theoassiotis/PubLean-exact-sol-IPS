module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.AbsorbedCDFEndpointTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerSiegmund

/-! Every finite physical death of a nonregular dual is at a true endpoint
where the primal Feller accessibility integral is infinite. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

theorem eq_endpoint_of_mem_interior_closure {I : Set ℝ} (hOrd : OrdConnected I) {z : EReal}
    (hc : z ∈ closure (Real.toEReal '' I)) (hz : z ∉ Real.toEReal '' I) :
    z = scalarAbsorbingLower I ∨ z = scalarAbsorbingUpper I := by
  have hClosure : closure (Real.toEReal '' I) ⊆ Icc (scalarAbsorbingLower I) (scalarAbsorbingUpper I) := by
    apply closure_minimal _ isClosed_Icc
    rintro _ ⟨r,hr,rfl⟩
    exact coe_mem_scalarAbsorbingBounds hr
  by_contra! h
  have hb := hClosure hc
  exact hz (mem_coe_image_of_scalarAbsorbingBounds hOrd (hb.1.lt_of_ne h.1.symm) (hb.2.lt_of_ne h.2))

namespace ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (Y : ScalarInteriorFamily P B hB ℱ hBa hind a (fun r => deriv a r-b r) E)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)

include R hNull in
/-- The only possible physical dual exit rows are those with the matching
primal infinite Σ. This keeps the two endpoint conventions distinct. -/
theorem dual_finite_lifetime_endpoint_of_nonregular {c k v : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hl : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤ ∨ scalarFellerUpperN a b I c k v = ⊤) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, Y.lifetime ω = (T : WithTop ℝ≥0) →
      (Y.endpoint ω = scalarAbsorbingLower I ∧ scalarFellerLowerSigma a b I c k v = ⊤) ∨
      (Y.endpoint ω = scalarAbsorbingUpper I ∧ scalarFellerUpperSigma a b I c k v = ⊤) := by
  have hX : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  have hk' : 0 < 1/(a c*k) := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hLower : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, Y.lifetime ω = (T : WithTop ℝ≥0) →
      Y.endpoint ω = scalarAbsorbingLower I → scalarFellerLowerSigma a b I c k v = ⊤ := by
    rcases hl with h | h
    · exact Eventually.of_forall fun _ _ _ _ => h
    · have hZero := Y.lower_endpoint_measure_zero_of_fellerSigma_eq_top hNull R.dual hc hk' hv
        ((R.dual_fellerLowerSigma_eq_lowerN hc hk hv).trans h)
      have hn : ∀ᵐ ω ∂P, ¬ ∃ T : ℝ≥0, Y.lifetime ω = (T : WithTop ℝ≥0) ∧ Y.endpoint ω < (x : EReal) := by
        apply ae_iff.mpr
        simpa only [not_not] using hZero
      exact hn.mono fun ω hNo T hζ hz => (hNo ⟨T,hζ,hz ▸ scalarAbsorbingLower_lt_coe R.isOpen hX⟩).elim
  have hUpper : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, Y.lifetime ω = (T : WithTop ℝ≥0) →
      Y.endpoint ω = scalarAbsorbingUpper I → scalarFellerUpperSigma a b I c k v = ⊤ := by
    rcases hu with h | h
    · exact Eventually.of_forall fun _ _ _ _ => h
    · have hZero := Y.upper_endpoint_measure_zero_of_fellerSigma_eq_top hNull R.dual hc hk' hv
        ((R.dual_fellerUpperSigma_eq_upperN hc hk hv).trans h)
      have hn : ∀ᵐ ω ∂P, ¬ ∃ T : ℝ≥0, Y.lifetime ω = (T : WithTop ℝ≥0) ∧ (x : EReal) < Y.endpoint ω := by
        apply ae_iff.mpr
        simpa only [not_not] using hZero
      exact hn.mono fun ω hNo T hζ hz => (hNo ⟨T,hζ,hz ▸ coe_lt_scalarAbsorbingUpper R.isOpen hX⟩).elim
  filter_upwards [Y.finite_lifetime_endpoint_boundary hNull R.dual,hLower,hUpper] with ω hb hL hU T hT
  rcases eq_endpoint_of_mem_interior_closure R.ordConnected (hb T hT).1 (hb T hT).2 with he | he
  · exact Or.inl ⟨he,hL T hT he⟩
  · exact Or.inr ⟨he,hU T hT he⟩

end ScalarInteriorFamily
end InterlacingDiffusions.Stochastic
