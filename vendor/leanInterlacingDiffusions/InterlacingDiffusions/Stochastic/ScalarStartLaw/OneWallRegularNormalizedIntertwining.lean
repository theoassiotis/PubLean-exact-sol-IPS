module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedKernel

/-! The normalized upper and joint kernel relations in (27) on the
strict interior upper observation domain. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
    else scalarFellerLowerSigma a b I c k q₀ = ⊤)

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k

variable {n : ℕ}
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "weakₙ" => {z : Pair | unequalInterlaces z.1 z.2}
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Xw" => interiorStrictChamber (insert wall I) (n+2)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "S" => interlacingLiveSet weakₙ (insert wall I) I
local notation "Π" => liveYProjectionKernel weakₙ (insert wall I) I
local notation "w" => actualPhysicalDualSpeed I a b c k
local notation "hw" => isClosed_unequalInterlacing (n+1)
local notation "hJ" => R.isOpen.measurableSet.insert wall
local notation "Lw" => regularWeightedFibreKernel R.isOpen hJ hw w
local notation "Li" => actualOneWallUnequalInteriorWeightedFibreKernel
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "H" => actualOneWallUnequalNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Λ" => actualOneWallUnequalNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Qw" => OneWallRegularTwoLevelStage.actualOneWallUnequalSemigroupKernel (n := n)
  F G R D hNull hc hk L hb hρ hNoise u v
local notation "Khat" => actualFellerKMKernel (n := n+1) G R.dual hNull hc hkhat

local notation "Qh" => F.actualOneWallUnequalYDoobKernel (n := n) G R D hNull hc hk
  L hb hρ hNoise q₀ u v huv hSigma


theorem actualOneWallUnequalUpperKernel_supportsInterior
  (K : ℝ≥0 → Kernel Xw Xw)
  (hK₀ : K 0 = Kernel.id)
  (hUpper : ∀ t : ℝ≥0, 0 < t → ∀ x : Xw, Measure.map Subtype.val (K t x) =
    (volume.restrict (Xi : Set (Fin (n+2) → ℝ))).withDensity
      (fun z => ENNReal.ofReal (determinantKernel (p t u v) x.val z)))
    (t : ℝ≥0) (x : Xi) :
    ∀ᵐ y ∂K t (regularInteriorUpperInclusion x),
      y ∈ range (regularInteriorUpperInclusion (I := I) (wall := wall) (m := n+2)) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [hK₀,Kernel.id_apply]
    exact (ae_dirac_iff
      (measurableEmbedding_regularInteriorUpperInclusion (wall := wall) R.isOpen).measurableSet_range).mpr
      (mem_range_self x)
  · exact ae_regularInteriorUpperInclusion_of_density R.isOpen (K t) _ _ (hUpper t ht _)

include q₀ huv hSigma in
/-- The live-pair intertwining restricts the upper input to the strict interior normalization domain. The joint carrier stays half-closed. -/

theorem actualOneWallUnequalInteriorWeightedKernel_intertwining
  (K : ℝ≥0 → Kernel Xw Xw)
  (hK₀ : K 0 = Kernel.id)
  (hUpper : ∀ t : ℝ≥0, 0 < t → ∀ x : Xw, Measure.map Subtype.val (K t x) =
    (volume.restrict (Xi : Set (Fin (n+2) → ℝ))).withDensity
      (fun z => ENNReal.ofReal (determinantKernel (p t u v) x.val z)))
    (t : ℝ≥0) :
    Li ∘ₖ regularInteriorUpperKernel R.isOpen (K t) = Qw t ∘ₖ Li :=
  link_intertwining_kernelOnEmbeddedCarrier
    (measurableEmbedding_regularInteriorUpperInclusion (wall := wall) R.isOpen) Lw (K t) (Qw t)
    (F.actualOneWallUnequalUpperKernel_supportsInterior G R D hNull hc hk
      L hb hρ hNoise u v K hK₀ hUpper t)
    (F.actualOneWallUnequalWeightedKernel_intertwining G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hSigma K hK₀ hUpper t)

include q₀ huv hSigma in
/-- The actual integral of the lower eigenfunction over the weighted
fibre inherits the all-time killed upper eigenrelation. -/
theorem actualOneWallUnequalUpperNormalizer_eigen
  (K : ℝ≥0 → Kernel Xw Xw)
  (hK₀ : K 0 = Kernel.id)
  (hUpper : ∀ t : ℝ≥0, 0 < t → ∀ x : Xw, Measure.map Subtype.val (K t x) =
    (volume.restrict (Xi : Set (Fin (n+2) → ℝ))).withDensity
      (fun z => ENNReal.ofReal (determinantKernel (p t u v) x.val z)))
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (t : ℝ≥0) (x : Xi) :
    ∫⁻ x', H h x' ∂regularInteriorUpperKernel R.isOpen (K t) x = fellerDoobEigenvalue rate t * H h x := by
  have hProj : Π ∘ₖ Qw t = Khat t ∘ₖ Π :=
    F.actualOneWallUnequalSemigroupKernel_project_y (m := n) G R D hNull hc hk
      L hb hρ hNoise u v q₀ huv hSigma t
  exact kernelNormalizer_eigen_of_intertwining (regularInteriorUpperKernel R.isOpen (K t)) (Qw t) Li
    (hh.comp measurable_liveYProjection) _ (eigen_comp_projection
      measurable_liveYProjection (Qw t) (Khat t) hProj hh (hEigen t))
    (F.actualOneWallUnequalInteriorWeightedKernel_intertwining G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hSigma K hK₀ hUpper t) x

include q₀ huv hSigma in
/-- Equation (27) on the actual strict interior upper normalization domain.
The actual joint transform preserves the full half-closed live carrier. -/
theorem actualOneWallUnequalWeightedDoob_intertwining
  (K : ℝ≥0 → Kernel Xw Xw)
  (hK₀ : K 0 = Kernel.id)
  (hUpper : ∀ t : ℝ≥0, 0 < t → ∀ x : Xw, Measure.map Subtype.val (K t x) =
    (volume.restrict (Xi : Set (Fin (n+2) → ℝ))).withDensity
      (fun z => ENNReal.ofReal (determinantKernel (p t u v) x.val z)))
    (hKFin : ∀ t, IsFiniteKernel (K t))
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞) (t : ℝ≥0) :
    letI := hKFin t
    let Pdoob := actualOneWallUnequalInteriorUpperDoobKernel R.isOpen (K t)
      (fellerDoobEigenvalue rate t) (H h)
    let Qdoob := Qh t (fellerDoobEigenvalue rate t) h
    IsMarkovKernel (Λ h) ∧ IsMarkovKernel Pdoob ∧ IsMarkovKernel Qdoob ∧
      Λ h ∘ₖ Pdoob = Qdoob ∘ₖ Λ h := by
  let _ := hKFin t
  let _ := regularInteriorUpperKernel_isFinite R.isOpen (K t)
  let _ := F.actualOneWallUnequalSemigroupKernel_isFinite (n := n) G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma t
  have hProj : Π ∘ₖ Qw t = Khat t ∘ₖ Π :=
    F.actualOneWallUnequalSemigroupKernel_project_y (m := n) G R D hNull hc hk
      L hb hρ hNoise u v q₀ huv hSigma t
  exact normalizedLink_hTransform (regularInteriorUpperKernel R.isOpen (K t)) (Qw t) Li
    (hh.comp measurable_liveYProjection) (fun z => hhPosFin (liveYProjection z)) hH
    (fellerDoobEigenvalue_pos_finite rate t)
    (eigen_comp_projection measurable_liveYProjection (Qw t) (Khat t) hProj hh (hEigen t))
    (F.actualOneWallUnequalInteriorWeightedKernel_intertwining G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hSigma K hK₀ hUpper t)

include q₀ huv hSigma in
/-- The actual upper transform on the strict interior observation
carrier is a Markov semigroup. -/
theorem actualOneWallUnequalUpperDoobKernel_semigroup_of_rows
  (K : ℝ≥0 → Kernel Xw Xw)
  (hK₀ : K 0 = Kernel.id)
  (hUpper : ∀ t : ℝ≥0, 0 < t → ∀ x : Xw, Measure.map Subtype.val (K t x) =
    (volume.restrict (Xi : Set (Fin (n+2) → ℝ))).withDensity
      (fun z => ENNReal.ofReal (determinantKernel (p t u v) x.val z)))
    (hKFin : ∀ t, IsFiniteKernel (K t))
    (hKAdd : ∀ s t, K (s+t) = K t ∘ₖ K s)
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞) :
    let Pdoob (t : ℝ≥0) :=
      letI := hKFin t
      actualOneWallUnequalInteriorUpperDoobKernel R.isOpen (K t) (fellerDoobEigenvalue rate t) (H h)
    Pdoob 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Pdoob t)) ∧
      ∀ s t, Pdoob (s+t) = Pdoob t ∘ₖ Pdoob s := by
  let Ki (t : ℝ≥0) := regularInteriorUpperKernel R.isOpen (K t)
  let hi := measurableEmbedding_regularInteriorUpperInclusion (wall := wall) (m := n+2) R.isOpen
  have hSupp (t : ℝ≥0) := F.actualOneWallUnequalUpperKernel_supportsInterior G R D hNull hc hk
    L hb hρ hNoise u v K hK₀ hUpper t
  have hZero : Ki 0 = Kernel.id := by
    change kernelOnEmbeddedCarrier hi (K 0) = Kernel.id
    rw [hK₀]
    exact kernelOnEmbeddedCarrier_id hi
  have hAdd (s t : ℝ≥0) : Ki (s+t) = Ki t ∘ₖ Ki s := by
    change kernelOnEmbeddedCarrier hi (K (s+t)) =
      kernelOnEmbeddedCarrier hi (K t) ∘ₖ kernelOnEmbeddedCarrier hi (K s)
    rw [hKAdd s t]
    apply kernelOnEmbeddedCarrier_comp hi _ _ (hSupp s) (hSupp t)
    simpa only [← hKAdd s t] using hSupp (s+t)
  let _ (t : ℝ≥0) : IsFiniteKernel (Ki t) :=
    letI := hKFin t
    regularInteriorUpperKernel_isFinite R.isOpen (K t)
  exact hTransform_semigroup Ki (fellerDoobEigenvalue rate)
    (measurable_actualOneWallUnequalNormalizer R.isOpen h hh) hH
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_add rate) hZero hAdd
    (F.actualOneWallUnequalUpperNormalizer_eigen G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hSigma K hK₀ hUpper rate h hh hEigen)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
