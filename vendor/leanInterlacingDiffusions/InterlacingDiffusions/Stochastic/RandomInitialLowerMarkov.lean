module

public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltConsistency
public import InterlacingDiffusions.Kernel.KilledDoobPhysicalUpper
public import InterlacingDiffusions.Kernel.MarkovFunctionsNatural
public import InterlacingDiffusions.Kernel.ProjectedDoob
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob

/-! The actual finite-horizon lower Markov law for random starting
configurations. Its transitions come from the transformed lower kernel by
projection of the checked joint earlier-event law. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory

namespace InterlacingDiffusions

/-- The joint carrier path stopped at the change-of-measure horizon is
continuous under the random-start Doob law. -/
theorem ae_nnrealKilledRandomInitialDoobMeasure_continuous_stopped_carrier
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [TopologicalSpace E] {S : Set E}
    (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (h : S → ℝ≥0∞) (η : ℝ≥0 → ℝ≥0∞) (T : ℝ≥0)
    (hτ : MeasurableSet {ω | (T : WithTop ℝ≥0) < τ ω})
    (hCont : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun u => Z u ω) t)
    (hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → Z t ω ∈ S) :
    ∀ᵐ ω ∂nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η T,
      Continuous (fun t : ℝ≥0 => liveCarrierPath z₀ Z (min t T : ℝ≥0) ω) := by
  have hQP : nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η T ≪ P :=
    withDensity_absolutelyContinuous P _
  have hSurv := ae_survives_under_nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η T hτ
  filter_upwards [hQP.ae_le hCont, hQP.ae_le hLive, hSurv] with ω hc hm hs
  apply continuous_iff_continuousAt.mpr
  intro t
  have hLive' : (((min t T : ℝ≥0) : ℝ) : WithTop ℝ) < nnrealClockToReal (τ ω) :=
    (lt_nnrealClockToReal_iff NNReal.zero_le_coe (τ ω)).mpr
      (by simpa only [Real.toNNReal_coe] using hs (min t T) (min_le_right t T))
  have hMin : Continuous (fun u : ℝ≥0 => ((min u T : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp (continuous_id.min continuous_const)
  exact (continuousAt_liveCarrierPath_of_alive z₀ Z τ ω hc hm hLive').comp
    (f := fun u : ℝ≥0 => ((min u T : ℝ≥0) : ℝ)) (x := t) hMin.continuousAt

/-- The lower Doob observation is the original physical lower path at
every time up to the tilt horizon, on one event of full tilted probability. -/
theorem ae_stopped_liveYProjection_coe_eq_under_randomInitialDoob
    {Ω : Type*} [MeasurableSpace Ω] {nx ny : ℕ} {I J : Set ℝ}
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))}
    (P : Measure Ω) (z₀ : interlacingLiveSet weak I J)
    (Z : ℝ≥0 → Ω → (Fin nx → ℝ) × (Fin ny → ℝ)) (τ : Ω → WithTop ℝ≥0)
    (h : interlacingLiveSet weak I J → ℝ≥0∞) (η : ℝ≥0 → ℝ≥0∞) (T : ℝ≥0)
    (hτ : MeasurableSet {ω | (T : WithTop ℝ≥0) < τ ω})
    (hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      Z t ω ∈ interlacingLiveSet weak I J) :
    ∀ᵐ ω ∂nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η T, ∀ t : ℝ≥0,
      (liveYProjection (liveCarrierPath z₀ Z (min t T : ℝ≥0) ω)).val = (Z (min t T) ω).2 := by
  have hQP : nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η T ≪ P :=
    withDensity_absolutelyContinuous P _
  have hSurv := ae_survives_under_nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η T hτ
  filter_upwards [hQP.ae_le hLive, hSurv] with ω hm hs t
  change (liveCarrierPath z₀ Z (min t T : ℝ≥0) ω).val.2 = (Z (min t T) ω).2
  rw [liveCarrierPath_coe_of_mem z₀ Z (min t T : ℝ≥0) ω (by
    simpa only [Real.toNNReal_coe] using hm (min t T) (hs _ (min_le_right _ _))), Real.toNNReal_coe]

/-- The original earlier-event identity entails the conditional Markov
property in the natural filtration of an adapted observation. -/
theorem hasNaturalMarkovProperty_of_earlier_event
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [TopologicalSpace E] [MetrizableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → E) (hX : ∀ t, StronglyMeasurable (X t))
    (hXa : ∀ t, Measurable[ℱ t] (X t)) (K : MarkovTransitionFamily E)
    (hStep : ∀ s t : ℝ≥0, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
      (P.restrict A).map (X t) = K.kernel s t ∘ₘ (P.restrict A).map (X s)) :
    HasNaturalMarkovProperty P X hX K := by
  apply hasNaturalMarkovProperty_of_finite_future_laws P X hX K
  intro ts _ s t hBefore hst U hU
  apply hStep s t hst
  have hCyl : markovCylinder X ts U = ⋂ r ∈ {r | r ∈ ts}, X r ⁻¹' U r := by
    ext ω
    simp only [markovCylinder, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [hCyl]
  exact ts.finite_toSet.measurableSet_biInter fun r hr => ℱ.mono (hBefore r hr) _ (hXa r (hU r))

/-- If the original killed joint kernel projects to a lower semigroup, the
lower observation in the literal random-start Doob law follows the lower
h-transformed semigroup and retains the original projected initial law. -/
theorem nnrealKilledRandomInitialDoobMeasure_projected_natural_markov
    {Ω E Y : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    [MeasurableSpace Y] [TopologicalSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y]
    [BorelSpace Y] {S : Set E}
    (P : Measure Ω) [IsProbabilityMeasure P] (z₀ : S)
    (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hAdapt : ∀ u : ℝ≥0, Measurable[ℱ u] (liveCarrierPath z₀ Z u))
    (K : ℝ≥0 → Kernel S S) [∀ d, IsSFiniteKernel (K d)] (hK₀ : K 0 = Kernel.id)
    (L : ℝ≥0 → Kernel Y Y) [∀ d, IsSFiniteKernel (L d)] (hL₀ : L 0 = Kernel.id)
    (hLAdd : ∀ s t, L (s+t) = L t ∘ₖ L s)
    (φ : S → Y) (hφ : Measurable φ)
    (hProj : ∀ d, Kernel.deterministic φ hφ ∘ₖ K d = L d ∘ₖ Kernel.deterministic φ hφ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEigen : ∀ d y, ∫⁻ y', h y' ∂L d y = η d * h y)
    (hTransition : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (K (t-s)))
    (hAlive : ∀ᵐ ω ∂P, 0 < τ ω) (T : ℝ≥0) :
    let Q := nnrealKilledRandomInitialDoobMeasure P z₀ Z τ (h ∘ φ) η T
    let Yobs (t : ℝ≥0) (ω : Ω) := φ (liveCarrierPath z₀ Z (min t T : ℝ≥0) ω)
    let ν := P.map (φ ∘ liveCarrierPath z₀ Z 0)
    IsProbabilityMeasure Q ∧ Q.map (Yobs 0) = ν ∧
      ∃ (M : MarkovTransitionFamily Y) (hY : ∀ t, StronglyMeasurable (Yobs t)),
        (∀ s t, M.kernel s t = hTransform (L (min t T-min s T)) (η (min t T-min s T)) h) ∧
        HasNaturalMarkovProperty Q Yobs hY M := by
  intro Q Yobs ν
  let Obs (t : ℝ≥0) := liveCarrierPath z₀ Z (min t T : ℝ≥0)
  let M₀ (d : ℝ≥0) := hTransform (L d) (η d) h
  let H := hTransform_semigroup L η hh hPosFin hη hη₀ hηAdd hL₀ hLAdd hEigen
  let M := MarkovTransitionFamily.ofStoppedSemigroup M₀ H.2.1 H.1 H.2.2 T
  have hLiftPosFin (z : S) : 0 < (h ∘ φ) z ∧ (h ∘ φ) z < ∞ := hPosFin (φ z)
  have hLiftEigen (d : ℝ≥0) (z : S) : ∫⁻ z', (h ∘ φ) z' ∂K d z = η d * (h ∘ φ) z :=
    eigen_comp_projection hφ (K d) (L d) (hProj d) hh (hEigen d) z
  have hCons := nnrealKilledRandomInitialDoobMeasure_consistent P z₀ Z τ ℱ hτ hAdapt
    K (h ∘ φ) (hh.comp hφ) hLiftPosFin η hη hηAdd hLiftEigen hTransition
  have hProb : IsProbabilityMeasure Q := by
    constructor
    change (nnrealKilledRandomInitialDoobMeasure P z₀ Z τ (h ∘ φ) η T) univ = 1
    rw [hCons 0 T bot_le univ MeasurableSet.univ,
      nnrealKilledRandomInitialDoobMeasure_zero P z₀ Z τ _ hLiftPosFin η hη₀ hAlive]
    exact measure_univ
  have hZ₀ : Measurable (liveCarrierPath z₀ Z 0) := by
    simpa only [NNReal.coe_zero] using (hAdapt 0).mono (ℱ.le 0) le_rfl
  have hY₀ : Q.map (Yobs 0) = ν := by
    simp only [ν,Yobs,min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le),NNReal.coe_zero]
    change Q.map (φ ∘ liveCarrierPath z₀ Z 0) = P.map (φ ∘ liveCarrierPath z₀ Z 0)
    rw [← Measure.map_map hφ hZ₀, ← Measure.map_map hφ hZ₀,
      nnrealKilledRandomInitialDoobMeasure_initial_map P z₀ Z τ ℱ hτ hAdapt K _ (hh.comp hφ)
        hLiftPosFin η hη hηAdd hLiftEigen hTransition hη₀ hAlive T]
  have hYadapt (u : ℝ≥0) : Measurable[ℱ u] (Yobs u) :=
    hφ.comp ((hAdapt _).mono (ℱ.mono (min_le_left u T)) le_rfl)
  have hY (u : ℝ≥0) : StronglyMeasurable (Yobs u) :=
    ((hYadapt u).mono (ℱ.le u) le_rfl).stronglyMeasurable
  refine ⟨hProb, hY₀, M, hY, fun _ _ => rfl, ?_⟩
  apply hasNaturalMarkovProperty_of_earlier_event Q ℱ Yobs hY hYadapt M
  intro s t hst A hA
  let d := min t T - min s T
  have hJ : (Q.restrict A).map (Obs t) =
      hTransform (K d) (η d) (h ∘ φ) ∘ₘ (Q.restrict A).map (Obs s) :=
    nnrealKilledRandomInitialDoobMeasure_stopped_transition P z₀ Z τ ℱ hτ hAdapt K
      (h ∘ φ) (hh.comp hφ) hLiftPosFin η hη hηAdd hLiftEigen hTransition hK₀ hη₀ hst A hA
  have hLower := (projected_hTransform hφ (K d) (L d) (hProj d) hh hPosFin
    (hη d) (hEigen d)).2.2
  have hObs (u : ℝ≥0) : Measurable (Obs u) := (hAdapt _).mono (ℱ.le _) le_rfl
  change (Q.restrict A).map (φ ∘ Obs t) = M₀ d ∘ₘ (Q.restrict A).map (φ ∘ Obs s)
  rw [← Measure.map_map hφ (hObs t), ← Measure.map_map hφ (hObs s), hJ,
    ← Measure.deterministic_comp_eq_map hφ, ← Measure.deterministic_comp_eq_map hφ,
    Measure.comp_assoc, hLower, ← Measure.comp_assoc]

end InterlacingDiffusions

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

set_option quotPrecheck false
local notation "kd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)

section Unequal

variable {n : ℕ}
local notation "W" => {z : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) | unequalInterlaces z.1 z.2}
local notation "S" => interlacingLiveSet W I I
local notation "K" => actualUnequalFellerBlockKernel (n := n+1) F G R hNull hc hk
local notation "L" => actualFellerKMKernel (n := n+1) G R.dual hNull hc kd
local notation "Y" => interiorStrictChamber I (n+1)

/-- The actual unequal-size random-start Doob system has the lower
nonintersecting h-transformed diffusion kernel. -/
theorem actualFellerUnequalLowerMarkov_of_killed_random_start
    {Ξ : Type*} {mΞ : MeasurableSpace Ξ}
    (P₀ : Measure Ξ) [IsProbabilityMeasure P₀] (ℱ₀ : Filtration ℝ≥0 mΞ)
    (z₀ : S) (Z : ℝ≥0 → Ξ → (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ))
    (τ : Ξ → WithTop ℝ≥0)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hAdapt : ∀ u : ℝ≥0, Measurable[ℱ₀ u] (liveCarrierPath z₀ Z u))
    (hv : v ∈ I) (hl : scalarFellerLowerSigma a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂L t y = fellerDoobEigenvalue rate t * h y)
    (hKilled : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ₀ s] A →
      nnrealKilledCarrierMeasure (P₀.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P₀.restrict A) z₀ Z τ s).bind (K (t-s)))
    (hAlive : ∀ᵐ ω ∂P₀, 0 < τ ω) (T : ℝ≥0) :
    let η := fellerDoobEigenvalue rate
    let Q := nnrealKilledRandomInitialDoobMeasure P₀ z₀ Z τ (h ∘ liveYProjection) η T
    let Yobs (t : ℝ≥0) (ω : Ξ) := liveYProjection (liveCarrierPath z₀ Z (min t T : ℝ≥0) ω)
    IsProbabilityMeasure Q ∧ Q.map (Yobs 0) = P₀.map (liveYProjection ∘ liveCarrierPath z₀ Z 0) ∧
      ∃ (M : MarkovTransitionFamily Y) (hY : ∀ t, StronglyMeasurable (Yobs t)),
        (∀ s t, M.kernel s t = actualFellerKMDoobKernel G R.dual hNull hc kd (min t T-min s T)
          (η (min t T-min s T)) h) ∧ HasNaturalMarkovProperty Q Yobs hY M := by
  let _ (d : ℝ≥0) : IsFiniteKernel (K d) :=
    actualUnequalFellerBlockKernel_isFinite F G R hNull hc hk hv hl hu d
  let _ (d : ℝ≥0) : IsFiniteKernel (L d) :=
    actualFellerKMKernel_isFinite G R.dual hNull hc kd d
  have hK₀ : K 0 = Kernel.id := by
    unfold actualUnequalFellerBlockKernel
    exact actualFellerBlockKernel_zero F G R hNull hc hk _ _ _
  exact nnrealKilledRandomInitialDoobMeasure_projected_natural_markov P₀ z₀ Z τ ℱ₀ hτ hAdapt K hK₀ L
    (actualFellerKMKernel_zero G R.dual hNull hc kd) (actualFellerKMKernel_add G R.dual hNull hc kd)
    liveYProjection measurable_liveYProjection
    (actualUnequalFellerBlockKernel_project_y F G R hNull hc hk hv hl hu)
    h hh hPosFin (fellerDoobEigenvalue rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_add rate) hEigen hKilled hAlive T

end Unequal

section Equal

variable {n : ℕ}
local notation "W" => {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | equalInterlaces z.1 z.2}
local notation "S" => interlacingLiveSet W I I
local notation "K" => actualEqualFellerBlockKernel (n := n+1) F G R hNull hc hk
local notation "L" => actualFellerKMKernel (n := n+1) G R.dual hNull hc kd
local notation "Y" => interiorStrictChamber I (n+1)

/-- The actual equal-size random-start Doob system has the lower
nonintersecting h-transformed diffusion kernel. -/
theorem actualFellerEqualLowerMarkov_of_killed_random_start
    {Ξ : Type*} {mΞ : MeasurableSpace Ξ}
    (P₀ : Measure Ξ) [IsProbabilityMeasure P₀] (ℱ₀ : Filtration ℝ≥0 mΞ)
    (z₀ : S) (Z : ℝ≥0 → Ξ → (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ))
    (τ : Ξ → WithTop ℝ≥0)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hAdapt : ∀ u : ℝ≥0, Measurable[ℱ₀ u] (liveCarrierPath z₀ Z u))
    (hv : v ∈ I) (hl : scalarFellerLowerN a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂L t y = fellerDoobEigenvalue rate t * h y)
    (hKilled : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ₀ s] A →
      nnrealKilledCarrierMeasure (P₀.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P₀.restrict A) z₀ Z τ s).bind (K (t-s)))
    (hAlive : ∀ᵐ ω ∂P₀, 0 < τ ω) (T : ℝ≥0) :
    let η := fellerDoobEigenvalue rate
    let Q := nnrealKilledRandomInitialDoobMeasure P₀ z₀ Z τ (h ∘ liveYProjection) η T
    let Yobs (t : ℝ≥0) (ω : Ξ) := liveYProjection (liveCarrierPath z₀ Z (min t T : ℝ≥0) ω)
    IsProbabilityMeasure Q ∧ Q.map (Yobs 0) = P₀.map (liveYProjection ∘ liveCarrierPath z₀ Z 0) ∧
      ∃ (M : MarkovTransitionFamily Y) (hY : ∀ t, StronglyMeasurable (Yobs t)),
        (∀ s t, M.kernel s t = actualFellerKMDoobKernel G R.dual hNull hc kd (min t T-min s T)
          (η (min t T-min s T)) h) ∧ HasNaturalMarkovProperty Q Yobs hY M := by
  let _ (d : ℝ≥0) : IsFiniteKernel (K d) :=
    actualEqualFellerBlockKernel_isFinite F G R hNull hc hk hv hl hu d
  let _ (d : ℝ≥0) : IsFiniteKernel (L d) :=
    actualFellerKMKernel_isFinite G R.dual hNull hc kd d
  have hK₀ : K 0 = Kernel.id := by
    unfold actualEqualFellerBlockKernel
    exact actualFellerBlockKernel_zero F G R hNull hc hk _ _ _
  exact nnrealKilledRandomInitialDoobMeasure_projected_natural_markov P₀ z₀ Z τ ℱ₀ hτ hAdapt K hK₀ L
    (actualFellerKMKernel_zero G R.dual hNull hc kd) (actualFellerKMKernel_add G R.dual hNull hc kd)
    liveYProjection measurable_liveYProjection
    (actualEqualFellerBlockKernel_project_y F G R hNull hc hk hv hl hu)
    h hh hPosFin (fellerDoobEigenvalue rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_add rate) hEigen hKilled hAlive T

end Equal

end InterlacingDiffusions.Stochastic.ScalarStartLaw
