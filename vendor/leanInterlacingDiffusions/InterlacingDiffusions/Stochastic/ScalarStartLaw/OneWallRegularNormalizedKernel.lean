module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularWeightedKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob
public import InterlacingDiffusions.Kernel.OneWallRegularNormalizedCarrier

/-! Normalized regular-wall intertwinings. The finite-positive upper
normalizer is required on strict interior initial states. The joint
Doob transform has the full live carrier with its reflecting wall. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

section Links

variable {I : Set ℝ} {wall : ℝ} {a b : ℝ → ℝ} {c k : ℝ} {n : ℕ}
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Xw" => interiorStrictChamber (insert wall I) (n+2)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "weakₙ" => {z : Pair | unequalInterlaces z.1 z.2}
local notation "S" => interlacingLiveSet weakₙ (insert wall I) I
local notation "w" => actualPhysicalDualSpeed I a b c k

/-- The literal speed-weighted link from strict interior upper starts into
the full one-wall live joint carrier. -/
def actualOneWallUnequalInteriorWeightedFibreKernel (hI : IsOpen I) : Kernel Xi S :=
  (regularWeightedFibreKernel hI (hI.measurableSet.insert wall)
    (isClosed_unequalInterlacing (n+1)) w).comap
    regularInteriorUpperInclusion measurable_regularInteriorUpperInclusion

local notation "Li" => actualOneWallUnequalInteriorWeightedFibreKernel
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n)

instance actualOneWallUnequalInteriorWeightedFibreKernel_isSFinite (hI : IsOpen I) :
    IsSFiniteKernel (Li hI) := by
  unfold actualOneWallUnequalInteriorWeightedFibreKernel
  let := regularWeightedFibreKernel_isSFinite hI (hI.measurableSet.insert wall)
    (isClosed_unequalInterlacing (n+1))
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  infer_instance

/-- The actual upper integral of the lifted lower eigenfunction. -/
def actualOneWallUnequalNormalizer (hI : IsOpen I) (h : Y → ℝ≥0∞) : Xi → ℝ≥0∞ :=
  kernelNormalizer (Li hI) (h ∘ liveYProjection)

local notation "H" => actualOneWallUnequalNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n)

/-- Normalize the actual source link by the actual upper integral. -/
def actualOneWallUnequalNormalizedLink (hI : IsOpen I) (h : Y → ℝ≥0∞) : Kernel Xi S :=
  normalizedLink (Li hI) (h ∘ liveYProjection)

local notation "Λ" => actualOneWallUnequalNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n)

theorem measurable_actualOneWallUnequalNormalizer (hI : IsOpen I) (h : Y → ℝ≥0∞)
    (hh : Measurable h) : Measurable (H hI h) :=
  measurable_kernelNormalizer _ (hh.comp measurable_liveYProjection)

theorem actualOneWallUnequalNormalizedLink_isMarkov (hI : IsOpen I) (h : Y → ℝ≥0∞)
    (hh : Measurable h) (hH : ∀ x, 0 < H hI h x ∧ H hI h x < ∞) :
    IsMarkovKernel (Λ hI h) :=
  isMarkovKernel_normalizedLink _ (hh.comp measurable_liveYProjection) hH

/-- The weighted initial law preserves its upper start exactly, after
embedding the joint observation in the ambient pair. -/
theorem ae_actualOneWallUnequalInteriorWeightedFibreKernel_upper
    (hI : IsOpen I) (hm : Measurable w) (x : Xi) :
    ∀ᵐ z ∂Li hI x, z.val.1 = x.val := by
  let W := regularWeightedFibreKernel hI (hI.measurableSet.insert wall)
    (isClosed_unequalInterlacing (n+1)) w
  let xx : Xw := regularInteriorUpperInclusion x
  have hMap : ∀ᵐ z ∂Measure.map (Subtype.val : S → Pair) (Li hI x), z.1 = x.val := by
    change ∀ᵐ z ∂Measure.map (Subtype.val : S → Pair) (W xx), z.1 = x.val
    rw [map_regularWeightedFibreKernel hI (hI.measurableSet.insert wall)
      (isClosed_unequalInterlacing (n+1)) hm
      (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)) xx]
    have hLift : Measurable (Prod.mk xx.val : (Fin (n+1) → ℝ) → Pair) :=
      measurable_const.prodMk measurable_id
    have hEvent : MeasurableSet {z : Pair | z.1 = x.val} :=
      measurableSet_eq_fun measurable_fst measurable_const
    exact (ae_map_iff hLift.aemeasurable (p := fun z => z.1 = x.val) hEvent).mpr
      (ae_of_all _ (fun _ => rfl))
  exact ae_of_ae_map (f := Subtype.val) measurable_subtype_coe.aemeasurable hMap

theorem ae_actualOneWallUnequalNormalizedLink_upper (hI : IsOpen I)
    (hm : Measurable w) (h : Y → ℝ≥0∞) (hh : Measurable h) (x : Xi) :
    ∀ᵐ z ∂Λ hI h x, z.val.1 = x.val := by
  unfold actualOneWallUnequalNormalizedLink
  rw [normalizedLink_apply _ (hh.comp measurable_liveYProjection)]
  exact (ae_actualOneWallUnequalInteriorWeightedFibreKernel_upper hI hm x).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

/-- Observe the strict upper chamber, with an arbitrary measurable
extension on weak faces and at the reflecting wall. -/
def regularInteriorUpperObservation (x₀ : Xi) (z : S) : Xi := by
  classical
  exact if h : z.val.1 ∈ (Xi : Set (Fin (n+2) → ℝ)) then ⟨z.val.1,h⟩ else x₀

theorem regularInteriorUpperObservation_eq_of_mem (x₀ : Xi) (z : S)
    (hz : z.val.1 ∈ (Xi : Set (Fin (n+2) → ℝ))) :
    (regularInteriorUpperObservation x₀ z).val = z.val.1 := by
  simp [regularInteriorUpperObservation,hz]

theorem measurable_regularInteriorUpperObservation (hI : IsOpen I) (x₀ : Xi) :
    Measurable (regularInteriorUpperObservation (wall := wall) x₀) := by
  classical
  have hx : Measurable (fun z : S => z.val.1) := measurable_fst.comp measurable_subtype_coe
  let A : Set S := (fun z : S => z.val.1) ⁻¹' (Xi : Set (Fin (n+2) → ℝ))
  have hs : MeasurableSet A := ((isOpen_interiorStrictChamber hI (n+2)).measurableSet).preimage hx
  have hPiece : Measurable (A.piecewise (fun z : S => z.val.1) (fun _ => x₀.val)) :=
    hx.piecewise hs measurable_const
  have hm : Measurable (fun z : S => (regularInteriorUpperObservation x₀ z).val) := by
    convert hPiece using 1
    funext z
    by_cases hz : z.val.1 ∈ (Xi : Set (Fin (n+2) → ℝ)) <;> simp [regularInteriorUpperObservation,A,hz]
  exact hm.subtype_mk

theorem ae_actualOneWallUnequalNormalizedLink_projection (hI : IsOpen I)
    (hm : Measurable w) (h : Y → ℝ≥0∞) (hh : Measurable h) (x₀ x : Xi) :
    ∀ᵐ z ∂Λ hI h x, regularInteriorUpperObservation x₀ z = x := by
  filter_upwards [ae_actualOneWallUnequalNormalizedLink_upper hI hm h hh x] with z hz
  apply Subtype.ext
  exact (regularInteriorUpperObservation_eq_of_mem x₀ z (hz ▸ x.property)).trans hz

/-- Upper transform on the strict interior observation carrier. -/
def actualOneWallUnequalInteriorUpperDoobKernel (hI : IsOpen I)
    (K : Kernel Xw Xw) [IsFiniteKernel K] (η : ℝ≥0∞) (normalizer : Xi → ℝ≥0∞) : Kernel Xi Xi :=
  letI := regularInteriorUpperKernel_isFinite hI K
  hTransform (regularInteriorUpperKernel hI K) η normalizer

end Links

end InterlacingDiffusions.Stochastic.ScalarStartLaw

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

include W R D hc in
/-- The normalizer in the source is literally the integral over the
initial interlacing box of the lower weight times the dual-speed product. -/
theorem actualOneWallUnequalNormalizer_eq_lintegral
    (h : Y → ℝ≥0∞) (hh : Measurable h) :
    ∃ hbar : (Fin (n+1) → ℝ) → ℝ≥0∞, Measurable hbar ∧
      (∀ y : Y, hbar y.val = h y) ∧
      ∀ x : Xi, H h x =
        ∫⁻ y in fibre x.val, (∏ i, w (y i)) * hbar y := by
  let e : MeasurableEmbedding (Subtype.val : Y → (Fin (n+1) → ℝ)) :=
    MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  obtain ⟨hbar,hbarM,hbarH⟩ := e.exists_measurable_extend hh (fun _ => ⟨0⟩)
  refine ⟨hbar,hbarM,fun y => congrFun hbarH y,?_⟩
  intro x
  let xx : Xw := regularInteriorUpperInclusion x
  let ν := (volume : Measure (Fin (n+1) → ℝ)).restrict (regularLiveYFibre (I := I)
    (weak := weakₙ) xx)
  let lift : (Fin (n+1) → ℝ) → Pair := Prod.mk xx.val
  have hLift : Measurable lift := measurable_const.prodMk measurable_id
  have hwM := measurable_actualPhysicalDualSpeed R hc k
  have hwY : Measurable (fun y : Fin (n+1) → ℝ => ∏ i, w (y i)) :=
    Finset.measurable_fun_prod _ (fun i _ => hwM.comp (measurable_pi_apply i))
  have hg (z : S) : h (liveYProjection z) = hbar z.val.2 := (congrFun hbarH (liveYProjection z)).symm
  calc
    H h x = ∫⁻ z : S, hbar z.val.2 ∂Lw xx := by
      unfold actualOneWallUnequalNormalizer kernelNormalizer
      change (∫⁻ z : S, h (liveYProjection z) ∂Lw xx) = _
      exact lintegral_congr hg
    _ = ∫⁻ z : Pair, hbar z.2 ∂Measure.map Subtype.val (Lw xx) :=
      (lintegral_map (hbarM.comp measurable_snd) measurable_subtype_coe).symm
    _ = ∫⁻ y, hbar y ∂ν.withDensity (fun y => ∏ i, w (y i)) := by
      rw [map_regularWeightedFibreKernel R.isOpen hJ hw hwM
        (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)) xx]
      change (∫⁻ z : Pair, hbar z.2 ∂Measure.map lift (ν.withDensity (fun y => ∏ i, w (y i)))) = _
      have hm : Measurable (fun z : Pair => hbar z.2) := hbarM.comp measurable_snd
      exact lintegral_map hm hLift
    _ = _ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hwY hbarM]
      have hf : ν = volume.restrict (fibre x.val) :=
        restrict_regularLiveYFibre_unequal_eq (W := W) R D xx
      rw [hf]
      rfl

include q₀ huv hSigma in
/-- Finite mass of the actual one-wall block follows from the actual
collision-killed lower projection. -/
theorem actualOneWallUnequalSemigroupKernel_isFinite (t : ℝ≥0) :
    IsFiniteKernel (Qw t) := by
  let _ := actualFellerKMKernel_isFinite (n := n+1) G R.dual hNull hc hkhat t
  have hP : Π ∘ₖ Qw t = Khat t ∘ₖ Π :=
    F.actualOneWallUnequalSemigroupKernel_project_y (m := n) G R D hNull hc hk
    L hb hρ hNoise u v q₀ huv hSigma t
  unfold liveYProjectionKernel at hP
  rw [Kernel.deterministic_comp_eq_map,Kernel.comp_deterministic_eq_comap] at hP
  refine ⟨⟨(Khat t).bound,(Khat t).bound_lt_top,?_⟩⟩
  intro z
  have hM : ((Qw t).map liveYProjection) z univ =
      ((Khat t).comap liveYProjection measurable_liveYProjection) z univ :=
    congrArg (fun κ : Kernel S Y => κ z univ) hP
  rw [Kernel.map_apply' _ measurable_liveYProjection _ MeasurableSet.univ,preimage_univ,
    Kernel.comap_apply] at hM
  exact hM.trans_le (Kernel.measure_le_bound _ _ _)

include q₀ huv hSigma in
/-- The Doob transform of the original one-wall block weights only the
lower coordinate, on the original half-closed joint carrier. -/
def actualOneWallUnequalYDoobKernel (t : ℝ≥0) (η : ℝ≥0∞) (h : Y → ℝ≥0∞) :
    Kernel S S :=
  letI := F.actualOneWallUnequalSemigroupKernel_isFinite (n := n) G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma t
  hTransform (Qw t) η (h ∘ liveYProjection)

local notation "Qh" => F.actualOneWallUnequalYDoobKernel (n := n) G R D hNull hc hk
  L hb hρ hNoise q₀ u v huv hSigma

include q₀ huv hSigma in
/-- The row of the actual transform has the literal source
factor exp(-λt) h(y') / h(y). -/
theorem actualOneWallUnequalYDoobKernel_apply (t : ℝ≥0) (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (z : S) :
    Qh t (fellerDoobEigenvalue rate t) h z =
      (Qw t z).withDensity (fun z' =>
        ENNReal.ofReal (Real.exp (-rate*(t:ℝ))) * h (liveYProjection z') / h (liveYProjection z)) := by
  let _ := F.actualOneWallUnequalSemigroupKernel_isFinite (n := n) G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma t
  simp only [actualOneWallUnequalYDoobKernel,hTransform,weightedKernel,fellerDoobEigenvalue_inv]
  exact Kernel.withDensity_apply (Qw t)
    (measurable_weight (hh.comp measurable_liveYProjection) (hh.comp measurable_liveYProjection) _) z

include q₀ huv hSigma in
/-- Strict interior upper observation persists at positive deterministic
times after the lower Doob transform. -/
theorem actualOneWallUnequalYDoobKernel_ae_upper_strictInterior {t : ℝ≥0} (ht : 0 < t)
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h) (z : S) :
    ∀ᵐ z' ∂Qh t (fellerDoobEigenvalue rate t) h z, z'.val.1 ∈ (Xi : Set (Fin (n+2) → ℝ)) := by
  rw [F.actualOneWallUnequalYDoobKernel_apply G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hSigma t rate h hh]
  exact (F.actualOneWallUnequalSemigroupKernel_ae_upper_strictInterior G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma ht z).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

include q₀ huv hSigma in
/-- The lower Doob semigroup and the actual joint Doob kernel intertwine
using the original lower observation. -/
theorem actualOneWallUnequalYDoobKernel_projection (t : ℝ≥0) (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y) :
    let Pdual := actualFellerKMDoobKernel G R.dual hNull hc hkhat t (fellerDoobEigenvalue rate t) h
    IsMarkovKernel (Qh t (fellerDoobEigenvalue rate t) h) ∧
      IsMarkovKernel Pdual ∧ Π ∘ₖ Qh t (fellerDoobEigenvalue rate t) h = Pdual ∘ₖ Π := by
  let _ := F.actualOneWallUnequalSemigroupKernel_isFinite (n := n) G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma t
  let _ := actualFellerKMKernel_isFinite (n := n+1) G R.dual hNull hc hkhat t
  exact projected_hTransform measurable_liveYProjection (Qw t) (Khat t)
    (F.actualOneWallUnequalSemigroupKernel_project_y (m := n) G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv hSigma t) hh hhPosFin (fellerDoobEigenvalue_pos_finite rate t) hEigen

include q₀ huv hSigma in
/-- The actual joint Doob transitions form a Markov semigroup on
the full half-closed joint carrier. -/
theorem actualOneWallUnequalYDoobKernel_semigroup (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y) :
    let T (t : ℝ≥0) := Qh t (fellerDoobEigenvalue rate t) h
    T 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (T t)) ∧ ∀ s t, T (s+t) = T t ∘ₖ T s := by
  let _ (t : ℝ≥0) := F.actualOneWallUnequalSemigroupKernel_isFinite (n := n) G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma t
  exact hTransform_semigroup Qw (fellerDoobEigenvalue rate) (hh.comp measurable_liveYProjection)
    (fun z => hhPosFin (liveYProjection z)) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_add rate)
    (OneWallRegularTwoLevelStage.actualOneWallUnequalSemigroupKernel_zero
      F G R D hNull hc hk L hb hρ hNoise u v)
    (OneWallRegularTwoLevelStage.actualOneWallUnequalSemigroupKernel_add
      F G R D hNull hc hk L hb hρ hNoise q₀ u v huv hSigma)
    (fun t => eigen_comp_projection measurable_liveYProjection (Qw t) (Khat t)
      (F.actualOneWallUnequalSemigroupKernel_project_y (m := n) G R D hNull hc hk
        L hb hρ hNoise u v q₀ huv hSigma t) hh (hEigen t))

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
