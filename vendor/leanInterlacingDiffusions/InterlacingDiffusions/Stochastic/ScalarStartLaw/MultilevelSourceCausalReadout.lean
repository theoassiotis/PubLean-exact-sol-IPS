module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelConstructedUpper
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceEndpointShape
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGlueCausal

/-! The actual constructed upper row and both its pushes are causal
functions of the original initial value, drivers, and lower history. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.GTConstructedUpper

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {I : Set ℝ} {n : ℕ} {C : MultilevelUpperCoefficients}
  {B : Fin (n+2) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) μ}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) μ}
  {ξ : Ω → GTInteriorRow I (n+1)} {L : GTLiveReferenceRow μ ℱ n}
  (U : GTConstructedUpper (B := B) (hB := hB) (hBa := hBa) (hind := hind) C ξ L)

theorem original_reflected_row_readouts
    (R : GTSourceRowRegularity I C) (hξ : Measurable[ℱ 0] ξ)
    (hLower : ∀ᵐ ω ∂μ, ∀ t, L.path t ω ∈ (interiorStrictChamber I (n+1) : Set _))
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (R.a x)-Real.sqrt (R.a y))^2 ≤ ρ |x-y|) :
    HasOriginalReflectedRowReadouts μ (fun ω => (ξ ω).val) B
      U.ref.path U.ref.lowerPush U.ref.upperPush L.path := by
  let w := InterlacingWallIndices.unequal (n+1)
  let x := fun ω => (ξ ω).val
  let X := U.ref.path
  let Y := L.path
  let LP := U.ref.lowerPush
  let UP := U.ref.upperPush
  have hx : StronglyMeasurable[ℱ 0] x := (measurable_subtype_coe.comp hξ).stronglyMeasurable
  have hb : LipschitzOnWith C.L C.b I := C.drift_lipschitz.mono R.interior_subset
  have hy : ∀ᵐ ω ∂μ, ∀ t, StrictMono (Y t ω) ∧ ∀ i, Y t ω i ∈ I := hLower
  have hOne (side : Bool) (wall : ℝ)
      (hL : C.eL = if side then some wall else none)
      (hU : C.eU = if side then none else some wall) :
      HasOriginalReflectedRowReadouts μ x B X LP UP Y := by
    obtain ⟨W,hDom,_,_,D,_⟩ := R.oneWall_package side wall hL hU
    have hXI : ∀ᵐ ω ∂μ, ∀ t i, X t ω i ∈ insert wall I := by
      simpa only [hDom] using U.domain
    apply original_reflected_row_readouts_oneRegular ℱ B hB hBa hind w x X LP UP Y hx
      U.ref.adapted L.adapted U.ref.continuous L.continuous U.initial
      W R.regular D C.L hb hρ hNoise hXI hy
    intro T
    simpa only [R.diffusion_eq,hL,hU] using U.equation (fun _ => T)
  rcases C.eL.eq_none_or_eq_some with hL | ⟨l,hL⟩
  · rcases C.eU.eq_none_or_eq_some with hU | ⟨u,hU⟩
    · obtain ⟨E⟩ := R.exists_interiorExhaustion
      have hσ : ContinuousOn C.σ I := R.continuousOn_noise.mono R.interior_subset
      have hDom := R.domain_eq_of_no_walls hL hU
      have hXI : ∀ᵐ ω ∂μ, ∀ t i, X t ω i ∈ I := by
        simpa only [hDom] using U.domain
      have hN : ∀ s ∈ I, ∀ t ∈ I, s ≠ t → (C.σ s-C.σ t)^2 ≤ (C.K : ℝ)*C.ρ |s-t| :=
        fun s hs t ht hst => C.noise_le s (R.interior_subset hs) t (R.interior_subset ht) hst
      apply original_reflected_row_readouts_nonregular ℱ B hB hBa hind w x X LP UP Y hx
        U.ref.adapted L.adapted U.ref.continuous L.continuous U.initial
        E C.L C.K hb hσ C.modulus hN hXI hy
      intro T
      simpa only [hL,hU] using U.equation (fun _ => T)
    · exact hOne false u hL hU
  · rcases C.eU.eq_none_or_eq_some with hU | ⟨u,hU⟩
    · exact hOne true l hL hU
    · obtain ⟨hlu,hI,hDom⟩ := R.twoWall_shape hL hU
      have hReg : ScalarDiffusionRegularOn R.a C.b (Ioo l u) := hI ▸ R.regular
      have Dl : ScalarRegularEndpointLimits R.a C.b (Ioo l u) l := hI ▸ (R.left_wall l hL).2
      have Du : ScalarRegularEndpointLimits R.a C.b (Ioo l u) u := hI ▸ (R.right_wall u hU).2
      have hb' : LipschitzOnWith C.L C.b (Ioo l u) := hI ▸ hb
      have hy' : ∀ᵐ ω ∂μ, ∀ t, StrictMono (Y t ω) ∧ ∀ i, Y t ω i ∈ Ioo l u := hI ▸ hy
      have hXI : ∀ᵐ ω ∂μ, ∀ t i, X t ω i ∈ Icc l u := by
        simpa only [hDom] using U.domain
      apply original_reflected_row_readouts_twoRegular ℱ B hB hBa hind w x X LP UP Y hx
        U.ref.adapted L.adapted U.ref.continuous L.continuous U.initial
        hReg hlu Dl Du C.L hb' hXI hy'
      intro T
      simpa only [R.diffusion_eq,hL,hU] using U.equation (fun _ => T)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.GTConstructedUpper
