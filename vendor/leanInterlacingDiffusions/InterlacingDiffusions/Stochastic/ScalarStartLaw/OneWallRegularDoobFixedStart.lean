module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobSourceReference
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPathMixture
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PhysicalWallGeometry

/-! The joint continuous position law under the lower Doob transform
of the actual regular-wall SDER, at each deterministic live start. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw ContinuousPathHorizon

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion I isLower wall} {E₀ : ScalarInteriorExhaustion I c}
  (X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hB₀a hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)
  {n : ℕ}

local notation "J" => Fin (n+2) ⊕ Fin (n+1)
local notation "A" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "weak" => {z : A | unequalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (insert wall I) I
local notation "Y" => interiorStrictChamber I (n+1)
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "Q" => actualOneWallUnequalSemigroupKernel (n := n) X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v
local notation "Kdual" => actualFellerKMKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

include hSigma huv q₀ in
/-- Every row of the actual half-closed kernel has subprobability mass. -/
theorem actualOneWallUnequalSemigroupKernel_isFinite_forDoob
    (t : ℝ≥0) : IsFiniteKernel (Q t) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [actualOneWallUnequalSemigroupKernel_zero]
    infer_instance
  rw [actualOneWallUnequalSemigroupKernel_pos X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v t ht]
  apply X₀.actualOneWallBlockKernel_isFinite_of_terminal_mass_le_one Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv (Or.inl hSigma)
  intro z
  simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity] using
    X₀.actualOneWallUnequalDensity_terminal_mass_le_one Y₀ R D hNull₀ hc hk L hb hρ hNoise
      u v q₀ huv hSigma ht z.val.1 z.val.2 z.property.2.2.1 z.property.2.2.2 z.property.1

/-- A surviving carrier observation is unaffected by the fallback. -/
theorem killedCarrierMeasure_fallback_eq
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) (z z' : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0)
    (hτ : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω})
    (hLive : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → Z t ω ∈ S) :
    nnrealKilledCarrierMeasure P z Z τ t = nnrealKilledCarrierMeasure P z' Z τ t := by
  unfold nnrealKilledCarrierMeasure
  simp only [Real.toNNReal_coe]
  apply Measure.map_congr
  refine (ae_restrict_iff' hτ).mpr ?_
  filter_upwards [hLive] with ω h hs
  exact Subtype.ext ((liveCarrierPath_coe_of_mem z Z t ω (by
      simpa only [Real.toNNReal_coe] using h hs)).trans
    (liveCarrierPath_coe_of_mem z' Z t ω (by simpa only [Real.toNNReal_coe] using h hs)).symm)

include hSigma huv q₀ in
/-- Each starting point of the actual regular-wall reference process has
a continuous joint Doob position law. This law retains the physical
wall and strictly ordered lower coordinates simultaneously at all times.
All conditional transitions use the literal block kernel tilted by the
actual projected lower eigenfunction. -/
theorem exists_actualOneWallUnequalDoobPositionLaw
    (z₀ z : Live) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y) :
    letI (d : ℝ≥0) : IsFiniteKernel (Q d) :=
      actualOneWallUnequalSemigroupKernel_isFinite_forDoob X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv hSigma d
    ∃ ν : Measure C(ℝ≥0,A),
      ∃ hν : IsProbabilityMeasure ν,
        letI := hν
        let Obs (t : ℝ≥0) (f : C(ℝ≥0,A)) := observationIn z₀ id (f t)
        (∀ᵐ f ∂ν, ∀ t : ℝ≥0, f t ∈ Live) ∧
        ∃ M : MarkovTransitionFamily Live,
          (∀ s t, M.kernel s t = hTransform (Q (t-s)) (η (t-s)) (h ∘ liveYProjection)) ∧
          HasMarkovFiniteDimensionalLaws ν Obs (Measure.dirac z) M := by
  let P := constructedBrownianDriverMeasure J
  let _ : IsProbabilityMeasure P := constructedBrownianDriverMeasure_probability J
  let Ω := ConstructedBrownianDriverSpace J
  let ℱ := constructedBrownianDriverFiltration J
  let B := constructedBrownianDriver J
  let hbasis := constructedBrownianDrivers_contract J
  have hNull (N : Set Ω) (hN : P N = 0) : MeasurableSet[ℱ 0] N := hbasis.2.2.2.2.2 N hN
  let x := z.val.1
  let y := z.val.2
  have hSide (r : ℝ) (hr : r ∈ I) := W.strict_side_of_mem R.ordConnected D.endpoint_outside hr
  have hS : IsLocallyClosed (Live : Set A) :=
    interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1))
      (isLocallyClosed_oneWall_physicalSpace W hSide) R.isOpen.isLocallyClosed
  obtain ⟨hL,hU⟩ := InterlacingWallIndices.unequal_weak_incidence z.property.1
  obtain ⟨ER,FR,⟨C⟩⟩ := exists_source_stageConstruction
    (YB := fun j => B (.inr j)) (hYB := fun j => hbasis.1 (.inr j))
    (hYBa := fun j => hbasis.2.1 (.inr j)) (hindY := fun j => hbasis.2.2.1 (.inr j))
    (XB := fun i => B (.inl i)) (hXB := fun i => hbasis.1 (.inl i))
    (hXBa := fun i => hbasis.2.1 (.inl i)) (hindX := fun i => hbasis.2.2.1 (.inl i))
    w isLower wall x R D hNull (OneWallLifetimeKernelFamily.physicalWall_mem_closure (W := W))
    hSide hc hk q₀.property hSigma L hb hρ hNoise z.property.2.1 z.property.2.2.2
    z.property.2.2.1 hL hU
  let Z (t : ℝ≥0) (ω : Ω) := (path FR w C.delta C.charts C.prefixes t ω,DualInterlacingClock.path FR t ω)
  let τ := lifetime FR w C.delta C.charts C.prefixes
  have hτ : IsStoppingTime ℱ τ := lifetime_isStoppingTime FR w C.delta C.charts C.prefixes
  have hZ : StronglyAdapted ℱ Z := fun t =>
    (path_adapted FR w C.delta C.charts C.prefixes t).prodMk (DualInterlacingClock.path_adapted FR t)
  have hLive := unequalRegular_observation_live FR C
  have hCont := unequalRegular_observation_continuous FR C
  have hStart (ω : Ω) : Z 0 ω = z.val := by
    have he := state_initial C.charts FR w C.delta C.prefixes ω
    exact Prod.ext (funext fun i => congrFun he (.inl i)) (funext fun j => congrFun he (.inr j))
  have hLife := lifetime_pos_of_dual C.charts FR w C.delta C.prefixes (C.delta_pos 0) (C.gap 0) C.lifetime_eq
  have hSum : Sum.elim (fun i => B (.inl i)) (fun j => B (.inr j)) = B := by
    funext i
    cases i <;> rfl
  have hPaths := constructedBrownianDrivers_iIndepFun_paths J
  have hInd (i : Fin (n+2)) (j : Fin (n+1)) : IndepFun
      (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P :=
    hPaths.indepFun (show (Sum.inl i : J) ≠ Sum.inr j from Sum.inl_ne_inr)
  have hfallback : unequalRegularInitialState FR x C z.property.1 z.property.2.1 = z := Subtype.ext rfl
  have hStop (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    measurableSet_lt measurable_const hτ.measurable'
  have hStep (s t : ℝ≥0) (hst : s < t) (E : Set Ω) (hE : MeasurableSet[ℱ s] E) :
      nnrealKilledCarrierMeasure (P.restrict E) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict E) z₀ Z τ s).bind (Q (t-s)) := by
    rw [killedCarrierMeasure_fallback_eq (P.restrict E) z₀ z Z τ t (hStop t)
        (ae_restrict_of_ae (hLive.mono fun _ hw => hw t)),
      killedCarrierMeasure_fallback_eq (P.restrict E) z₀ z Z τ s (hStop s)
        (ae_restrict_of_ae (hLive.mono fun _ hw => hw s)),
      actualOneWallUnequalSemigroupKernel_pos X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v
        (t-s) (tsub_pos_of_lt hst)]
    have hStep := unequalRegular_killedLaw_eq_bind X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hSigma FR x C (by simpa only [hSum] using hbasis.2.2.2.1)
      (by simpa only [hSum] using hbasis.2.2.2.2.1) hInd z.property.1 z.property.2.1 hNull hst E hE
    simpa only [hfallback] using hStep
  let hP := h ∘ (liveYProjection : Live → Y)
  have hPm : Measurable hP := hh.comp measurable_liveYProjection
  have hPf (z : Live) : 0 < hP z ∧ hP z < ∞ := hPosFin _
  let _ (d : ℝ≥0) : IsFiniteKernel (Q d) :=
    actualOneWallUnequalSemigroupKernel_isFinite_forDoob X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv hSigma d
  have hEigenPair (d : ℝ≥0) (z : Live) : ∫⁻ z', hP z' ∂Q d z = η d * hP z :=
    eigen_comp_projection measurable_liveYProjection (Q d) (Kdual d)
      (X₀.actualOneWallUnequalSemigroupKernel_project_y Y₀ R D hNull₀ hc hk L hb hρ hNoise
        u v q₀ huv hSigma d) hh (hEigen d) z
  obtain ⟨ν,G,hν,_,_,_,hPhysical,hInitial,M,hJ,hM,hNatural⟩ :=
    exists_continuousPositionLaw_of_killedDoob hS z₀ P ℱ Z τ hτ (fun N _ => hNull N)
      hZ hCont hLive hLife Q
      (actualOneWallUnequalSemigroupKernel_zero X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v)
      (actualOneWallUnequalSemigroupKernel_add X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv hSigma)
      hP hPm hPf η hη₀ hη hηAdd hEigenPair hStep
  let _ : IsProbabilityMeasure ν := hν
  have hInitEq : liveCarrierPath z₀ Z 0 = fun _ => z := by
    funext ω
    exact Subtype.ext ((liveCarrierPath_coe_of_mem z₀ Z 0 ω (by simpa [hStart] using z.property)).trans
      (by simpa only [Real.toNNReal_zero] using hStart ω))
  rw [hInitEq,Measure.map_const,measure_univ,one_smul] at hInitial
  have hFDD := markovFDD_of_natural_markov ν _ hJ M hNatural
  rw [hInitial] at hFDD
  exact ⟨ν,hν,hPhysical.mono (fun f hf t => hf t ▸ (observationIn z₀ id (f t)).property),M,hM,hFDD⟩

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
