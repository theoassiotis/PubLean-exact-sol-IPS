module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerWeightedDoobIntertwining
public import InterlacingDiffusions.Kernel.WeightedFibreUpperSupport
public import InterlacingDiffusions.Kernel.RandomKilledDoobMarkovFunctions

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

set_option quotPrecheck false
local notation "kd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "w" => actualPhysicalDualSpeed I a b c k

section Unequal
variable {n : ℕ}

local notation "W" => {z : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) | unequalInterlaces z.1 z.2}
local notation "S" => interlacingLiveSet W I I
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1)) w
local notation "K" => actualUnequalFellerBlockKernel (n := n+1) F G R hNull hc hk
local notation "Khat" => actualFellerKMKernel (n := n+1) G R.dual hNull hc kd
local notation "X" => interiorStrictChamber I (n+2)

/-- Under the actual earlier-event law and normalized initial link, the
upper process under the random-start Doob measure is Markov up to
the selected horizon and has the upper kernel of (27). -/
theorem actualFellerUnequalUpperMarkov_of_killed_random_start
    {Ξ : Type*} {mΞ : MeasurableSpace Ξ}
    (P₀ : Measure Ξ) [IsProbabilityMeasure P₀] (ℱ₀ : Filtration ℝ≥0 mΞ)
    (s₀ : S) (x₀ : X) (ν : Measure X) [IsProbabilityMeasure ν]
    (Z : ℝ≥0 → Ξ → (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)) (τ : Ξ → WithTop ℝ≥0)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hAdapt : ∀ u : ℝ≥0, Measurable[ℱ₀ u] (liveCarrierPath s₀ Z u))
    (hv : v ∈ I) (hl : scalarFellerLowerSigma a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    (hKAdd : ∀ s t, K (s+t) = K t ∘ₖ K s)
    (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x, 0 < kernelNormalizer L (h ∘ liveYProjection) x ∧
      kernelNormalizer L (h ∘ liveYProjection) x < ∞)
    (hKilled : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ₀ s] A →
      nnrealKilledCarrierMeasure (P₀.restrict A) s₀ Z τ t =
        (nnrealKilledCarrierMeasure (P₀.restrict A) s₀ Z τ s).bind (K (t-s)))
    (hAlive : ∀ᵐ ω ∂P₀, 0 < τ ω)
    (hInitial :
      letI := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
      P₀.map (liveCarrierPath s₀ Z 0) = normalizedLink L (h ∘ liveYProjection) ∘ₘ ν)
    (T : ℝ≥0) :
    let H := kernelNormalizer L (h ∘ liveYProjection)
    let η := fellerDoobEigenvalue rate
    let μ := nnrealKilledRandomInitialDoobMeasure P₀ s₀ Z τ (h ∘ liveYProjection) η T
    let Xobs (t : ℝ≥0) (ω : Ξ) :=
      physicalUpperProjection x₀ (liveCarrierPath s₀ Z (min t T : ℝ≥0) ω)
    IsProbabilityMeasure μ ∧ μ.map (Xobs 0) = ν ∧
      ∃ (M : MarkovTransitionFamily X) (hX : ∀ t, StronglyMeasurable (Xobs t)),
        (∀ s t, M.kernel s t = actualFellerKMDoobKernel F R hNull hc hk (min t T-min s T)
          (η (min t T-min s T)) H) ∧ HasNaturalMarkovProperty μ Xobs hX M := by
  intro H η μ Xobs
  let _ := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1))
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  let Λ := normalizedLink L (h ∘ liveYProjection)
  let U (t : ℝ≥0) := actualFellerKMDoobKernel F R hNull hc hk t (η t) H
  let _ (t : ℝ≥0) : IsFiniteKernel (K t) :=
    actualUnequalFellerBlockKernel_isFinite F G R hNull hc hk hv hl hu t
  have hK₀ : K 0 = Kernel.id := by
    unfold actualUnequalFellerBlockKernel
    exact actualFellerBlockKernel_zero F G R hNull hc hk _ _ _
  have hUpper := actualFellerUnequalUpperNormalizer_semigroup F G R hNull hc hk hv hl hu rate h hh hEigen hH
  have hI (t : ℝ≥0) := actualFellerUnequalWeightedDoob_intertwining F G R hNull hc hk
    hv hl hu t rate h hh hPosFin (hEigen t) hH
  let _ : IsMarkovKernel Λ := (hI 0).1
  have hh' : Measurable (h ∘ (liveYProjection : S → _)) := hh.comp measurable_liveYProjection
  have heigen (t : ℝ≥0) (z : S) : ∫⁻ z', h (liveYProjection z') ∂K t z = η t * h (liveYProjection z) :=
    eigen_comp_projection measurable_liveYProjection (K t) (Khat t)
      (actualUnequalFellerBlockKernel_project_y F G R hNull hc hk hv hl hu t) hh (hEigen t) z
  have hsupport (x : X) : ∀ᵐ z ∂Λ x, physicalUpperProjection x₀ z = x :=
    ae_normalizedPhysicalWeightedFibreKernel_projection R.isOpen (isClosed_unequalInterlacing (n+1))
      (measurable_actualPhysicalDualSpeed R hc k)
      (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)) hh' x₀ x
  have hU0 : U 0 = Kernel.id := hUpper.2.1
  have hU (t : ℝ≥0) : IsMarkovKernel (U t) := hUpper.2.2.1 t
  have hUadd (s t : ℝ≥0) : U (s+t) = U t ∘ₖ U s := hUpper.2.2.2 s t
  have hInt (t : ℝ≥0) : Λ ∘ₖ U t = hTransform (K t) (η t) (h ∘ liveYProjection) ∘ₖ Λ :=
    (hI t).2.2.2
  obtain ⟨hProb,hInit,hX,hMarkov⟩ := markovFunctions_randomKilledDoob_at_horizon P₀ s₀ Z τ ℱ₀
    hτ hAdapt K hK₀ hKAdd (h ∘ liveYProjection) hh' (fun z => hPosFin (liveYProjection z))
    η (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_add rate) heigen hKilled hAlive U hU hU0 hUadd ν Λ
    (physicalUpperProjection x₀) (measurable_physicalUpperProjection R.isOpen x₀)
    hsupport hInt hInitial T
  exact ⟨hProb,hInit,MarkovTransitionFamily.ofStoppedSemigroup U hU hU0 hUadd T,hX,
    fun _ _ => rfl,hMarkov⟩

end Unequal

section Equal
variable {n : ℕ}

local notation "W" => {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | equalInterlaces z.1 z.2}
local notation "S" => interlacingLiveSet W I I
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing (n+1)) w
local notation "K" => actualEqualFellerBlockKernel (n := n+1) F G R hNull hc hk
local notation "Khat" => actualFellerKMKernel (n := n+1) G R.dual hNull hc kd
local notation "X" => interiorStrictChamber I (n+1)

/-- Under the actual earlier-event law and normalized initial link, the
upper process under the random-start Doob measure is Markov up to
the selected horizon and has the upper kernel of (27). -/
theorem actualFellerEqualUpperMarkov_of_killed_random_start
    {Ξ : Type*} {mΞ : MeasurableSpace Ξ}
    (P₀ : Measure Ξ) [IsProbabilityMeasure P₀] (ℱ₀ : Filtration ℝ≥0 mΞ)
    (s₀ : S) (x₀ : X) (ν : Measure X) [IsProbabilityMeasure ν]
    (Z : ℝ≥0 → Ξ → (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) (τ : Ξ → WithTop ℝ≥0)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hAdapt : ∀ u : ℝ≥0, Measurable[ℱ₀ u] (liveCarrierPath s₀ Z u))
    (hv : v ∈ I) (hl : scalarFellerLowerN a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    (hKAdd : ∀ s t, K (s+t) = K t ∘ₖ K s)
    (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x, 0 < kernelNormalizer L (h ∘ liveYProjection) x ∧
      kernelNormalizer L (h ∘ liveYProjection) x < ∞)
    (hKilled : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ₀ s] A →
      nnrealKilledCarrierMeasure (P₀.restrict A) s₀ Z τ t =
        (nnrealKilledCarrierMeasure (P₀.restrict A) s₀ Z τ s).bind (K (t-s)))
    (hAlive : ∀ᵐ ω ∂P₀, 0 < τ ω)
    (hInitial :
      letI := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_equalInterlacing (n+1))
        (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
      P₀.map (liveCarrierPath s₀ Z 0) = normalizedLink L (h ∘ liveYProjection) ∘ₘ ν)
    (T : ℝ≥0) :
    let H := kernelNormalizer L (h ∘ liveYProjection)
    let η := fellerDoobEigenvalue rate
    let μ := nnrealKilledRandomInitialDoobMeasure P₀ s₀ Z τ (h ∘ liveYProjection) η T
    let Xobs (t : ℝ≥0) (ω : Ξ) :=
      physicalUpperProjection x₀ (liveCarrierPath s₀ Z (min t T : ℝ≥0) ω)
    IsProbabilityMeasure μ ∧ μ.map (Xobs 0) = ν ∧
      ∃ (M : MarkovTransitionFamily X) (hX : ∀ t, StronglyMeasurable (Xobs t)),
        (∀ s t, M.kernel s t = actualFellerKMDoobKernel F R hNull hc hk (min t T-min s T)
          (η (min t T-min s T)) H) ∧ HasNaturalMarkovProperty μ Xobs hX M := by
  intro H η μ Xobs
  let _ := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_equalInterlacing (n+1))
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  let Λ := normalizedLink L (h ∘ liveYProjection)
  let U (t : ℝ≥0) := actualFellerKMDoobKernel F R hNull hc hk t (η t) H
  let _ (t : ℝ≥0) : IsFiniteKernel (K t) :=
    actualEqualFellerBlockKernel_isFinite F G R hNull hc hk hv hl hu t
  have hK₀ : K 0 = Kernel.id := by
    unfold actualEqualFellerBlockKernel
    exact actualFellerBlockKernel_zero F G R hNull hc hk _ _ _
  have hUpper := actualFellerEqualUpperNormalizer_semigroup F G R hNull hc hk hv hl hu rate h hh hEigen hH
  have hI (t : ℝ≥0) := actualFellerEqualWeightedDoob_intertwining F G R hNull hc hk
    hv hl hu t rate h hh hPosFin (hEigen t) hH
  let _ : IsMarkovKernel Λ := (hI 0).1
  have hh' : Measurable (h ∘ (liveYProjection : S → _)) := hh.comp measurable_liveYProjection
  have heigen (t : ℝ≥0) (z : S) : ∫⁻ z', h (liveYProjection z') ∂K t z = η t * h (liveYProjection z) :=
    eigen_comp_projection measurable_liveYProjection (K t) (Khat t)
      (actualEqualFellerBlockKernel_project_y F G R hNull hc hk hv hl hu t) hh (hEigen t) z
  have hsupport (x : X) : ∀ᵐ z ∂Λ x, physicalUpperProjection x₀ z = x :=
    ae_normalizedPhysicalWeightedFibreKernel_projection R.isOpen (isClosed_equalInterlacing (n+1))
      (measurable_actualPhysicalDualSpeed R hc k)
      (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)) hh' x₀ x
  have hU0 : U 0 = Kernel.id := hUpper.2.1
  have hU (t : ℝ≥0) : IsMarkovKernel (U t) := hUpper.2.2.1 t
  have hUadd (s t : ℝ≥0) : U (s+t) = U t ∘ₖ U s := hUpper.2.2.2 s t
  have hInt (t : ℝ≥0) : Λ ∘ₖ U t = hTransform (K t) (η t) (h ∘ liveYProjection) ∘ₖ Λ :=
    (hI t).2.2.2
  obtain ⟨hProb,hInit,hX,hMarkov⟩ := markovFunctions_randomKilledDoob_at_horizon P₀ s₀ Z τ ℱ₀
    hτ hAdapt K hK₀ hKAdd (h ∘ liveYProjection) hh' (fun z => hPosFin (liveYProjection z))
    η (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_add rate) heigen hKilled hAlive U hU hU0 hUadd ν Λ
    (physicalUpperProjection x₀) (measurable_physicalUpperProjection R.isOpen x₀)
    hsupport hInt hInitial T
  exact ⟨hProb,hInit,MarkovTransitionFamily.ofStoppedSemigroup U hU hU0 hUadd T,hX,
    fun _ _ => rfl,hMarkov⟩

end Equal

end InterlacingDiffusions.Stochastic.ScalarStartLaw
