module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerEqualKernelIntertwining
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob

/-! Equations (26) and (27) for the actual nonregular kernels and their
finite-positive weighted link. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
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

local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin n → ℝ) | unequalInterlaces z.1 z.2}
local notation "S" => interlacingLiveSet weak I I
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing n) w
local notation "Ψ" => liveYProjectionKernel weak I I
local notation "K" => actualFellerKMKernel (n := n+1) F R hNull hc hk
local notation "Khat" => actualFellerKMKernel (n := n) G R.dual hNull hc kd
local notation "Q" => actualUnequalFellerBlockKernel (n := n) F G R hNull hc hk

/-- Equation (26) for actual primal and dual nonregular unequal KM kernels. -/
theorem actualFellerUnequalWeightedY_intertwining
    (hv : v ∈ I) (hL : scalarFellerLowerSigma a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤) (t : ℝ≥0) :
    (Ψ ∘ₖ L) ∘ₖ K t = Khat t ∘ₖ (Ψ ∘ₖ L) := by
  have hLink : L ∘ₖ K t = Q t ∘ₖ L :=
    actualFellerUnequalWeightedKernel_intertwining (n := n) F G R hNull hc hk hv hL hU t
  have hProj : Ψ ∘ₖ Q t = Khat t ∘ₖ Ψ :=
    actualUnequalFellerBlockKernel_project_y F G R hNull hc hk hv hL hU t
  calc
    (Ψ ∘ₖ L) ∘ₖ K t = Ψ ∘ₖ (L ∘ₖ K t) := by rw [Kernel.comp_assoc]
    _ = (Ψ ∘ₖ Q t) ∘ₖ L := by rw [hLink,Kernel.comp_assoc]
    _ = Khat t ∘ₖ (Ψ ∘ₖ L) := by rw [hProj,Kernel.comp_assoc]

/-- Actual unequal normalized kernel intertwining (27). The actual
link normalizer is assumed strictly positive and finite everywhere. -/
theorem actualFellerUnequalWeightedDoob_intertwining
    (hv : v ∈ I) (hL : scalarFellerLowerSigma a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤) (t : ℝ≥0) (rate : ℝ)
    (h : interiorStrictChamber I n → ℝ≥0∞) (hh : Measurable h)
    (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x, 0 < kernelNormalizer L (h ∘ liveYProjection) x ∧
      kernelNormalizer L (h ∘ liveYProjection) x < ∞) :
    letI := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing n)
      (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
    let H := kernelNormalizer L (h ∘ liveYProjection)
    let Λ := normalizedLink L (h ∘ liveYProjection)
    let Pdoob := actualFellerKMDoobKernel F R hNull hc hk t (fellerDoobEigenvalue rate t) H
    let Qdoob := actualUnequalFellerYDoobKernel F G R hNull hc hk hv hL hU t
      (fellerDoobEigenvalue rate t) h
    IsMarkovKernel Λ ∧ IsMarkovKernel Pdoob ∧ IsMarkovKernel Qdoob ∧
      Λ ∘ₖ Pdoob = Qdoob ∘ₖ Λ := by
  intro H Λ Pdoob Qdoob
  let _ := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing n)
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  let _ := actualFellerKMKernel_isFinite (n := n+1) F R hNull hc hk t
  let _ := actualUnequalFellerBlockKernel_isFinite (n := n) F G R hNull hc hk hv hL hU t
  have hLink : L ∘ₖ K t = Q t ∘ₖ L :=
    actualFellerUnequalWeightedKernel_intertwining (n := n) F G R hNull hc hk hv hL hU t
  have hProj : Ψ ∘ₖ Q t = Khat t ∘ₖ Ψ :=
    actualUnequalFellerBlockKernel_project_y F G R hNull hc hk hv hL hU t
  exact normalizedLink_hTransform (K t) (Q t) L (hh.comp measurable_liveYProjection)
    (fun z => hhPosFin (liveYProjection z)) hH (fellerDoobEigenvalue_pos_finite rate t)
    (eigen_comp_projection measurable_liveYProjection (Q t) (Khat t) hProj hh hEigen) hLink


/-- The actual fibre normalizer is an eigenfunction for every time.
Its positive finite values give the upper Markov semigroup in (27). -/
theorem actualFellerUnequalUpperNormalizer_semigroup
    (hv : v ∈ I) (hL : scalarFellerLowerSigma a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤) (rate : ℝ)
    (h : interiorStrictChamber I (n) → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x, 0 < kernelNormalizer L (h ∘ liveYProjection) x ∧
      kernelNormalizer L (h ∘ liveYProjection) x < ∞) :
    let H := kernelNormalizer L (h ∘ liveYProjection)
    let P (t : ℝ≥0) := actualFellerKMDoobKernel F R hNull hc hk t (fellerDoobEigenvalue rate t) H
    (∀ t x, ∫⁻ x', H x' ∂K t x = fellerDoobEigenvalue rate t * H x) ∧
    P 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (P t)) ∧ ∀ s t, P (s+t) = P t ∘ₖ P s := by
  intro H P
  let _ := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n))
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  have hhL : Measurable (h ∘ (liveYProjection : S → _)) := hh.comp measurable_liveYProjection
  have hUpperEigen (t : ℝ≥0) (x : interiorStrictChamber I (n+1)) :
      ∫⁻ x', H x' ∂K t x = fellerDoobEigenvalue rate t * H x :=
    kernelNormalizer_eigen_of_intertwining (K t) (Q t) L hhL _
      (eigen_comp_projection measurable_liveYProjection (Q t) (Khat t)
        (actualUnequalFellerBlockKernel_project_y F G R hNull hc hk hv hL hU t) hh (hEigen t))
      (actualFellerUnequalWeightedKernel_intertwining F G R hNull hc hk hv hL hU t) x
  exact ⟨hUpperEigen,actualFellerKMDoobKernel_semigroup F R hNull hc hk (fellerDoobEigenvalue rate)
    H (measurable_kernelNormalizer L hhL) hH (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_add rate) hUpperEigen⟩

end Unequal

section Equal
variable {n : ℕ}

local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | equalInterlaces z.1 z.2}
local notation "S" => interlacingLiveSet weak I I
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing (n+1)) w
local notation "Ψ" => liveYProjectionKernel weak I I
local notation "K" => actualFellerKMKernel (n := n+1) F R hNull hc hk
local notation "Khat" => actualFellerKMKernel (n := n+1) G R.dual hNull hc kd
local notation "Q" => actualEqualFellerBlockKernel (n := n+1) F G R hNull hc hk

/-- Equation (26) for actual primal and dual nonregular equal KM kernels. -/
theorem actualFellerEqualWeightedY_intertwining
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤) (t : ℝ≥0) :
    (Ψ ∘ₖ L) ∘ₖ K t = Khat t ∘ₖ (Ψ ∘ₖ L) := by
  have hLink : L ∘ₖ K t = Q t ∘ₖ L :=
    actualFellerEqualWeightedKernel_intertwining (n := n) F G R hNull hc hk hv hL hU t
  have hProj : Ψ ∘ₖ Q t = Khat t ∘ₖ Ψ :=
    actualEqualFellerBlockKernel_project_y F G R hNull hc hk hv hL hU t
  calc
    (Ψ ∘ₖ L) ∘ₖ K t = Ψ ∘ₖ (L ∘ₖ K t) := by rw [Kernel.comp_assoc]
    _ = (Ψ ∘ₖ Q t) ∘ₖ L := by rw [hLink,Kernel.comp_assoc]
    _ = Khat t ∘ₖ (Ψ ∘ₖ L) := by rw [hProj,Kernel.comp_assoc]

/-- Actual equal normalized kernel intertwining (27), with the
finite-positive normalization on the physical initial fibre explicit. -/
theorem actualFellerEqualWeightedDoob_intertwining
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤) (t : ℝ≥0) (rate : ℝ)
    (h : interiorStrictChamber I (n+1) → ℝ≥0∞) (hh : Measurable h)
    (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x, 0 < kernelNormalizer L (h ∘ liveYProjection) x ∧
      kernelNormalizer L (h ∘ liveYProjection) x < ∞) :
    letI := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_equalInterlacing (n+1))
      (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
    let H := kernelNormalizer L (h ∘ liveYProjection)
    let Λ := normalizedLink L (h ∘ liveYProjection)
    let Pdoob := actualFellerKMDoobKernel F R hNull hc hk t (fellerDoobEigenvalue rate t) H
    let Qdoob := actualEqualFellerYDoobKernel F G R hNull hc hk hv hL hU t
      (fellerDoobEigenvalue rate t) h
    IsMarkovKernel Λ ∧ IsMarkovKernel Pdoob ∧ IsMarkovKernel Qdoob ∧
      Λ ∘ₖ Pdoob = Qdoob ∘ₖ Λ := by
  intro H Λ Pdoob Qdoob
  let _ := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_equalInterlacing (n+1))
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  let _ := actualFellerKMKernel_isFinite (n := n+1) F R hNull hc hk t
  let _ := actualEqualFellerBlockKernel_isFinite (n := n+1) F G R hNull hc hk hv hL hU t
  have hLink : L ∘ₖ K t = Q t ∘ₖ L :=
    actualFellerEqualWeightedKernel_intertwining (n := n) F G R hNull hc hk hv hL hU t
  have hProj : Ψ ∘ₖ Q t = Khat t ∘ₖ Ψ :=
    actualEqualFellerBlockKernel_project_y F G R hNull hc hk hv hL hU t
  exact normalizedLink_hTransform (K t) (Q t) L (hh.comp measurable_liveYProjection)
    (fun z => hhPosFin (liveYProjection z)) hH (fellerDoobEigenvalue_pos_finite rate t)
    (eigen_comp_projection measurable_liveYProjection (Q t) (Khat t) hProj hh hEigen) hLink


/-- The actual fibre normalizer is an eigenfunction for every time.
Its positive finite values give the upper Markov semigroup in (27). -/
theorem actualFellerEqualUpperNormalizer_semigroup
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤) (rate : ℝ)
    (h : interiorStrictChamber I (n+1) → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x, 0 < kernelNormalizer L (h ∘ liveYProjection) x ∧
      kernelNormalizer L (h ∘ liveYProjection) x < ∞) :
    let H := kernelNormalizer L (h ∘ liveYProjection)
    let P (t : ℝ≥0) := actualFellerKMDoobKernel F R hNull hc hk t (fellerDoobEigenvalue rate t) H
    (∀ t x, ∫⁻ x', H x' ∂K t x = fellerDoobEigenvalue rate t * H x) ∧
    P 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (P t)) ∧ ∀ s t, P (s+t) = P t ∘ₖ P s := by
  intro H P
  let _ := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_equalInterlacing (n+1))
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  have hhL : Measurable (h ∘ (liveYProjection : S → _)) := hh.comp measurable_liveYProjection
  have hUpperEigen (t : ℝ≥0) (x : interiorStrictChamber I (n+1)) :
      ∫⁻ x', H x' ∂K t x = fellerDoobEigenvalue rate t * H x :=
    kernelNormalizer_eigen_of_intertwining (K t) (Q t) L hhL _
      (eigen_comp_projection measurable_liveYProjection (Q t) (Khat t)
        (actualEqualFellerBlockKernel_project_y F G R hNull hc hk hv hL hU t) hh (hEigen t))
      (actualFellerEqualWeightedKernel_intertwining F G R hNull hc hk hv hL hU t) x
  exact ⟨hUpperEigen,actualFellerKMDoobKernel_semigroup F R hNull hc hk (fellerDoobEigenvalue rate)
    H (measurable_kernelNormalizer L hhL) hH (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_add rate) hUpperEigen⟩

end Equal

end InterlacingDiffusions.Stochastic.ScalarStartLaw
