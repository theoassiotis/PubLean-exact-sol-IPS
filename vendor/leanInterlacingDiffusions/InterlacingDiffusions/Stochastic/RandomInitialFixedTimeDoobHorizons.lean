module

public import InterlacingDiffusions.Stochastic.RandomInitialJointMarkov
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltBasis
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalHorizon
public import InterlacingDiffusions.Kernel.LiveYProjection
public import InterlacingDiffusions.Kernel.KilledDoobPhysicalUpper

/-! The coherent lower-coordinate tilt for reflecting systems with a
fixed-time interior observation carrier. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- The original path and the random initial state are on the same
Brownian basis. Its killed kernel only observes deterministic times. -/
structure ReflectedFixedTimeKernelBasis {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {nx ny : ℕ} {I J : Set ℝ} {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ ℱY : Filtration ℝ≥0 mΩ)
    (XB : Fin nx → ℝ≥0 → Ω → ℝ) (a b : ℝ → ℝ)
    (lower upper : Fin nx → C(((Fin nx → ℝ) × (Fin ny → ℝ)), ℝ))
    (x : Fin nx → ℝ) (y : Ω → Fin ny → ℝ)
    (K : ℝ≥0 → Kernel (interlacingLiveSet weak I J) (interlacingLiveSet weak I J)) where
  observation : ℝ≥0 → Ω → (Fin nx → ℝ) × (Fin ny → ℝ)
  lowerPush : ℝ≥0 → Ω → Fin nx → ℝ
  upperPush : ℝ≥0 → Ω → Fin nx → ℝ
  lifetime : Ω → WithTop ℝ≥0
  lowerLifetime : Ω → WithTop ℝ≥0
  initial : ∀ ω, observation 0 ω = (x,y ω)
  adapted : StronglyAdapted ℱ observation
  lower_adapted : StronglyAdapted ℱY (fun t ω => (observation t ω).2)
  lowerPush_adapted : StronglyAdapted ℱ lowerPush
  upperPush_adapted : StronglyAdapted ℱ upperPush
  lifetime_isStoppingTime : IsStoppingTime ℱ lifetime
  lowerLifetime_isStoppingTime : IsStoppingTime ℱY lowerLifetime
  lifetime_eq_lower : lifetime =ᵐ[P] lowerLifetime
  lifetime_pos : ∀ᵐ ω ∂P, 0 < lifetime ω
  continuous_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    ContinuousAt (fun u => observation u ω) t
  regulator_continuous_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    ContinuousOn (fun u => lowerPush u ω) (Iic t) ∧ ContinuousOn (fun u => upperPush u ω) (Iic t)
  fixedTime_live : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < lifetime ω →
    observation t ω ∈ interlacingLiveSet weak I J
  killed : ∀ z₀ : interlacingLiveSet weak I J, ∀ s t : ℝ≥0, s < t →
    ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ observation lifetime t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ observation lifetime s).bind (K (t-s))
  reflected : ∀ (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hB : ∀ i, IsBrownianReal (XB i) Q) (hBa : ∀ i, StronglyAdapted ℱ (XB i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q),
    Q ≪ P → ∀ T : ℝ≥0, (∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < lifetime ω) →
    ∃ A : ReflectedContactHorizon Q hB ℱ hBa hind a b lower upper observation T,
      A.lowerPush = lowerPush ∧ A.upperPush = upperPush

theorem ReflectedFixedTimeKernelBasis.lowerDoob_horizons
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω] {nx ny : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : (Fin nx ⊕ Fin ny) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBm : ∀ i t, Measurable (B i t)) (hBi : iIndepFun (fun i ω t => B i t ω) P)
    {I J : Set ℝ} {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hJ : IsOpen J)
    {a b : ℝ → ℝ} {lower upper : Fin nx → C(((Fin nx → ℝ) × (Fin ny → ℝ)), ℝ)}
    {x : Fin nx → ℝ} {y : InitialProductSpace μ P → Fin ny → ℝ}
    (K : ℝ≥0 → Kernel (interlacingLiveSet weak I J) (interlacingLiveSet weak I J))
    [∀ d, IsSFiniteKernel (K d)]
    (hK₀ : K 0 = Kernel.id) (hKAdd : ∀ s t, K (s+t) = K t ∘ₖ K s)
    (z₀ : interlacingLiveSet weak I J) (hS : MeasurableSet (interlacingLiveSet weak I J))
    (h : interiorStrictChamber J ny → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1)
    (hη : ∀ t, 0 < η t ∧ η t < ∞) (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (heigen : ∀ d z, ∫⁻ z', h (liveYProjection z') ∂K d z = η d * h (liveYProjection z)) :
    let Ξ := InitialProductSpace μ P
    let Pj := (μ.prod P).completion
    let ℱj := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm)
    let BL := B ∘ Sum.inr
    let ℱl := initialProductCompleteFiltration μ P
      (driverVectorNaturalFiltration BL (fun i => hBm (.inr i)))
    let XB (i : Fin nx) (t : ℝ≥0) (ω : Ξ) := B (.inl i) t ω.2
    letI : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
    ∀ (C : ReflectedFixedTimeKernelBasis Pj ℱj ℱl XB a b lower upper x y K),
      let Q (T : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pj z₀ C.observation
        C.lifetime (h ∘ liveYProjection) η T
      (∀ s T : ℝ≥0, s ≤ T → ∀ A, MeasurableSet[ℱj s] A → Q T A = Q s A) ∧
      ∀ T : ℝ≥0, ∃ (hQ : IsProbabilityMeasure (Q T))
        (tilt : BrownianVectorTilt Pj (Q T) XB (initialDriverInput BL) ℱj),
        letI := hQ
        (∀ᵐ ω ∂Q T, (T : WithTop ℝ≥0) < C.lifetime ω) ∧
        iIndepFun (fun i ω t => XB i t ω) (Q T) ∧
        IndepFun (fun ω t i => XB i t ω) (fun ω t => (C.observation t ω).2) (Q T) ∧
        ∃ A : ReflectedContactHorizon (Q T) tilt.brownian ℱj tilt.adapted
          tilt.coordinate_increment_indep a b lower upper C.observation T,
          A.lowerPush = C.lowerPush ∧ A.upperPush = C.upperPush := by
  intro Ξ Pj ℱj BL ℱl XB C Q
  let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
  let Z := C.observation
  let τ := C.lifetime
  let hf : interlacingLiveSet weak I J → ℝ≥0∞ := h ∘ liveYProjection
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ℱj.le t _ (C.lifetime_isStoppingTime.measurableSet_gt t)
  have hAdapt (t : ℝ≥0) : Measurable[ℱj t] (liveCarrierPath z₀ Z t) :=
    @liveCarrierPath_measurable_at Ξ _ (ℱj t) _ _ hS z₀ Z t (C.adapted t).measurable
  have hMeas : Measurable hf := hh.comp measurable_liveYProjection
  have hPos (z : interlacingLiveSet weak I J) : 0 < hf z ∧ hf z < ∞ := hPosFin _
  refine ⟨nnrealKilledRandomInitialDoobMeasure_consistent Pj z₀ Z τ ℱj hτ hAdapt K
    hf hMeas hPos η hη hηAdd heigen (C.killed z₀),?_⟩
  intro T
  have hQ : IsProbabilityMeasure (Q T) :=
    (nnrealKilledRandomInitialDoobMeasure_finite_laws Pj z₀ Z τ ℱj hτ hAdapt K hK₀ hKAdd
      hf hMeas hPos η hη₀ hη hηAdd heigen (C.killed z₀) C.lifetime_pos T).1
  let _ : IsProbabilityMeasure (Q T) := hQ
  have hZ₀ : ∀ᵐ ω ∂Pj, Z 0 ω ∈ interlacingLiveSet weak I J := by
    filter_upwards [C.fixedTime_live 0,C.lifetime_pos] with ω hl ht
    exact hl (by simpa only [WithTop.coe_zero] using ht)
  have hInput := initialProductComplete_driverFiltration_le_input μ P BL (fun i => hBm (.inr i))
  obtain ⟨w,hw,hTilt⟩ := nnrealKilledRandomInitialDoobMeasure_eq_interlacing_input_tilt hJ
    Pj z₀ Z τ h hh η T (initialDriverInput BL) (fun t ω => (Z t ω).2)
    C.lowerLifetime ℱl hInput C.lower_adapted C.lowerLifetime_isStoppingTime
    C.lifetime_eq_lower hZ₀ (C.fixedTime_live T) (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ _ => rfl)
  have tilt := initialProductComplete_brownianVectorTilt μ P B hB hBm hBi (Q T) w hw hTilt
  have hDrivers := tilt.iIndepFun_paths
    (initialProductComplete_iIndepFun_paths μ P (B ∘ Sum.inl)
      (fun i => hBm (.inl i)) (hBi.precomp Sum.inl_injective))
  have hLower := tilt.indep_autonomous_path (fun t ω => (Z t ω).2)
    (fun t => (C.lower_adapted t).measurable) hInput
  have hSurv : ∀ᵐ ω ∂Q T, (T : WithTop ℝ≥0) < τ ω :=
    (ae_survives_under_nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hf η T (hτ T)).mono
      fun _ h => h T le_rfl
  exact ⟨hQ,tilt,hSurv,hDrivers,hLower,
    C.reflected (Q T) tilt.brownian tilt.adapted tilt.coordinate_increment_indep
      tilt.absolutelyContinuous T hSurv⟩

end InterlacingDiffusions.Stochastic
