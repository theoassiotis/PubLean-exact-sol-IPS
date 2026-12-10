module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularNormalizedIntertwining
public import InterlacingDiffusions.Kernel.IndependentTilt

/-! The actual normalized two-wall fibre link and its upper observation. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1100000
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {a b : ℝ → ℝ} {l u c : ℝ} {n : ℕ}

local notation "Interior" => Ioo l u
local notation "J" => Icc l u
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "WeakI" => {z : Pair | unequalInterlaces z.1 z.2}
local notation "hw" => isClosed_unequalInterlacing (n+1)
local notation "hJ" => (show MeasurableSet (Icc l u) from isClosed_Icc.measurableSet)
local notation "Xi" => interiorStrictChamber Interior (n+2)
local notation "Xc" => interiorStrictChamber J (n+2)
local notation "Y" => interiorStrictChamber Interior (n+1)
local notation "RawLive" => interlacingLiveSet WeakI J Interior
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "w" => actualPhysicalDualSpeed Interior a b c 1
local notation "mhat" => scalarScaleDensity a b c 1
local notation "Lc" => regularWeightedFibreKernel isOpen_Ioo hJ hw w
local notation "Li" => actualTwoRegularInteriorWeightedFibreKernel a b l u c n
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n
local notation "incl" => twoRegularInteriorUpperInclusion (l := l) (u := u) (n := n)

/-- The literal upper normalizer is an actual measurable function. -/
theorem measurable_actualTwoRegularUnequalNormalizer (h : Y → ℝ≥0∞)
    (hh : Measurable h) : Measurable (H h) :=
  measurable_kernelNormalizer Li (hh.comp measurable_liveYProjection)

/-- The normalized true fibre is a probability law under the explicit
positive finite upper normalizer assumption. -/
theorem actualTwoRegularUnequalNormalizedLink_isMarkov (h : Y → ℝ≥0∞)
    (hh : Measurable h) (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞) : IsMarkovKernel (Λ h) :=
  isMarkovKernel_normalizedLink Li (hh.comp measurable_liveYProjection) hH

/-- The two-wall normalizer is the literal fibre integral of the lower
weight times the product of the physical dual speed densities. -/
theorem actualTwoRegularUnequalNormalizer_eq_lintegral
    (R : ScalarDiffusionRegularOn a b Interior) (hc : c ∈ Interior)
    (h : Y → ℝ≥0∞) (hh : Measurable h) :
    ∃ hbar : (Fin (n+1) → ℝ) → ℝ≥0∞, Measurable hbar ∧
      (∀ y : Y, hbar y.val = h y) ∧
      ∀ x : Xi, H h x = ∫⁻ y in fibre x.val, ENNReal.ofReal (∏ i, mhat (y i)) * hbar y := by
  let e : MeasurableEmbedding (Subtype.val : Y → (Fin (n+1) → ℝ)) :=
    MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  obtain ⟨hbar,hbarM,hbarH⟩ := e.exists_measurable_extend hh (fun _ => ⟨0⟩)
  refine ⟨hbar,hbarM,fun y => congrFun hbarH y,?_⟩
  intro x
  let xx : Xc := incl x
  let ν := (volume : Measure (Fin (n+1) → ℝ)).restrict (regularLiveYFibre (I := Interior)
    (weak := WeakI) xx)
  let lift : (Fin (n+1) → ℝ) → Pair := Prod.mk xx.val
  have hLift : Measurable lift := measurable_const.prodMk measurable_id
  have hwM := measurable_actualPhysicalDualSpeed R hc 1
  have hwY : Measurable (fun y : Fin (n+1) → ℝ => ∏ i, w (y i)) :=
    Finset.measurable_fun_prod _ (fun i _ => hwM.comp (measurable_pi_apply i))
  have hg (z : RawLive) : h (liveYProjection z) = hbar z.val.2 :=
    (congrFun hbarH (liveYProjection z)).symm
  calc
    H h x = ∫⁻ z : RawLive, hbar z.val.2 ∂Lc xx := by
      unfold actualTwoRegularUnequalNormalizer kernelNormalizer
      change (∫⁻ z : RawLive, h (liveYProjection z) ∂Lc xx) = _
      exact lintegral_congr hg
    _ = ∫⁻ z : Pair, hbar z.2 ∂Measure.map Subtype.val (Lc xx) :=
      (lintegral_map (hbarM.comp measurable_snd) measurable_subtype_coe).symm
    _ = ∫⁻ y, hbar y ∂ν.withDensity (fun y => ∏ i, w (y i)) := by
      rw [map_regularWeightedFibreKernel isOpen_Ioo hJ hw hwM
        (actualPhysicalDualSpeed_ne_top (I := Interior) (a := a) (b := b) (c := c) (k := 1)) xx]
      change (∫⁻ z : Pair, hbar z.2 ∂Measure.map lift (ν.withDensity (fun y => ∏ i, w (y i)))) = _
      exact lintegral_map (hbarM.comp measurable_snd) hLift
    _ = _ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hwY hbarM]
      have hf : ν = volume.restrict (fibre x.val) := restrict_twoRegularLiveYFibre_unequal_eq xx
      rw [hf]
      apply lintegral_congr_ae
      filter_upwards [ae_strictInterior_twoRegular_fibre x.val xx.property.2 x.property.1.monotone] with y hy
      change (∏ i, w (y i)) * hbar y = _
      rw [prod_actualPhysicalDualSpeed (show (0 : ℝ) < 1 from one_pos) _ hy.2]

/-- The normalized initial joint row is the fixed upper point paired
with the source lower density on its original physical fibre. -/
theorem map_actualTwoRegularUnequalNormalizedLink_eq_fibre
    (R : ScalarDiffusionRegularOn a b Interior) (hc : c ∈ Interior)
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hbar : (Fin (n+1) → ℝ) → ℝ≥0∞) (hbarM : Measurable hbar)
    (hbarH : ∀ y : Y, hbar y.val = h y) (x : Xi) :
    Measure.map (Subtype.val : Live → Pair) (Λ h x) =
      Measure.map (Prod.mk x.val) ((volume.restrict (fibre x.val)).withDensity
        (fun y => ENNReal.ofReal (∏ i, mhat (y i)) * hbar y / H h x)) := by
  let xx : Xc := incl x
  let d (z : Pair) := hbar z.2 / H h x
  have hd : Measurable d := (hbarM.comp measurable_snd).div_const _
  have hLift : Measurable (Prod.mk x.val : (Fin (n+1) → ℝ) → Pair) :=
    measurable_const.prodMk measurable_id
  have he : (fun z : RawLive => h (liveYProjection z) / H h x) =
      d ∘ (Subtype.val : RawLive → Pair) := by
    funext z
    change h (liveYProjection z) / H h x = hbar z.val.2 / H h x
    rw [← hbarH (liveYProjection z)]
    rfl
  have hm := measurable_actualPhysicalDualSpeed R hc 1
  have hFin := actualPhysicalDualSpeed_ne_top (I := Interior) (a := a) (b := b) (c := c) (k := 1)
  let ν : Measure (Fin (n+1) → ℝ) := volume.restrict (fibre x.val)
  let dw (y : Fin (n+1) → ℝ) := ∏ i, w (y i)
  have hdw : Measurable dw :=
    Finset.measurable_fun_prod _ (fun i _ => hm.comp (measurable_pi_apply i))
  unfold actualTwoRegularUnequalNormalizedLink
  rw [normalizedLink_apply Li (hh.comp measurable_liveYProjection)]
  change Measure.map (Subtype.val : RawLive → Pair)
    ((Lc xx).withDensity (fun z => h (liveYProjection z) / H h x)) = _
  rw [he,map_withDensity_observable _ _ _ measurable_subtype_coe hd,
    map_regularWeightedFibreKernel isOpen_Ioo hJ hw hm hFin xx,
    restrict_twoRegularLiveYFibre_unequal_eq xx]
  change (Measure.map (Prod.mk x.val) (ν.withDensity dw)).withDensity d =
    Measure.map (Prod.mk x.val) (ν.withDensity _)
  rw [← map_withDensity_observable _ _ _ hLift hd,← withDensity_mul _ hdw (hd.comp hLift)]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_strictInterior_twoRegular_fibre x.val xx.property.2 x.property.1.monotone] with y hy
  change dw y * (hbar y / H h x) = _
  rw [show dw y = ENNReal.ofReal (∏ i, mhat (y i)) from prod_actualPhysicalDualSpeed one_pos _ hy.2,
    mul_div_assoc]

/-- The lower marginal of the initial link has exactly the normalized
speed-weighted density on the true source fibre. -/
theorem map_actualTwoRegularUnequalNormalizedLink_lower_eq_fibre
    (R : ScalarDiffusionRegularOn a b Interior) (hc : c ∈ Interior)
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hbar : (Fin (n+1) → ℝ) → ℝ≥0∞) (hbarM : Measurable hbar)
    (hbarH : ∀ y : Y, hbar y.val = h y) (x : Xi) :
    Measure.map (fun z : Live => z.val.2) (Λ h x) =
      (volume.restrict (fibre x.val)).withDensity
        (fun y => ENNReal.ofReal (∏ i, mhat (y i)) * hbar y / H h x) := by
  have hJt := map_actualTwoRegularUnequalNormalizedLink_eq_fibre R hc h hh hbar hbarM hbarH x
  have hLift : Measurable (Prod.mk x.val : (Fin (n+1) → ℝ) → Pair) :=
    measurable_const.prodMk measurable_id
  change Measure.map (Prod.snd ∘ (Subtype.val : Live → Pair)) (Λ h x) = _
  rw [← Measure.map_map measurable_snd
      (show Measurable (Subtype.val : Live → Pair) from measurable_subtype_coe), hJt,
    Measure.map_map measurable_snd hLift]
  rw [show (Prod.snd : Pair → (Fin (n+1) → ℝ)) ∘ Prod.mk x.val = id from rfl, Measure.map_id]

/-- The original fibre link starts the upper process at the chosen point. -/
theorem ae_actualTwoRegularInteriorWeightedFibreKernel_upper
    (R : ScalarDiffusionRegularOn a b Interior) (hc : c ∈ Interior) (x : Xi) :
    ∀ᵐ z ∂Li x, z.val.1 = x.val := by
  let xx : Xc := incl x
  have hMap : ∀ᵐ z ∂Measure.map (Subtype.val : Live → Pair) (Li x), z.1 = x.val := by
    change ∀ᵐ z ∂Measure.map (Subtype.val : RawLive → Pair) (Lc xx), z.1 = x.val
    rw [map_regularWeightedFibreKernel isOpen_Ioo hJ hw (measurable_actualPhysicalDualSpeed R hc 1)
      (actualPhysicalDualSpeed_ne_top (I := Interior) (a := a) (b := b) (c := c) (k := 1)) xx]
    have hLift : Measurable (Prod.mk xx.val : (Fin (n+1) → ℝ) → Pair) :=
      measurable_const.prodMk measurable_id
    have hEvent : MeasurableSet {z : Pair | z.1 = x.val} :=
      measurableSet_eq_fun measurable_fst measurable_const
    exact (ae_map_iff hLift.aemeasurable (p := fun z => z.1 = x.val) hEvent).mpr
      (ae_of_all _ (fun _ => rfl))
  exact ae_of_ae_map (f := Subtype.val) measurable_subtype_coe.aemeasurable hMap

/-- The normalized initial link retains the deterministic upper start. -/
theorem ae_actualTwoRegularUnequalNormalizedLink_upper
    (R : ScalarDiffusionRegularOn a b Interior) (hc : c ∈ Interior)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (x : Xi) :
    ∀ᵐ z ∂Λ h x, z.val.1 = x.val := by
  unfold actualTwoRegularUnequalNormalizedLink
  rw [normalizedLink_apply Li (hh.comp measurable_liveYProjection)]
  exact (ae_actualTwoRegularInteriorWeightedFibreKernel_upper R hc x).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

/-- Total observation into the strict physical upper chamber. Its
extension uses a fixed point outside that observation domain. -/
def twoRegularInteriorUpperObservation (x₀ : Xi) (z : Live) : Xi := by
  classical
  exact if h : z.val.1 ∈ (Xi : Set (Fin (n+2) → ℝ)) then ⟨z.val.1,h⟩ else x₀

theorem twoRegularInteriorUpperObservation_eq_of_mem (x₀ : Xi) (z : Live)
    (hz : z.val.1 ∈ (Xi : Set (Fin (n+2) → ℝ))) :
    (twoRegularInteriorUpperObservation x₀ z).val = z.val.1 := by
  simp [twoRegularInteriorUpperObservation,hz]

theorem measurable_twoRegularInteriorUpperObservation (x₀ : Xi) :
    Measurable (twoRegularInteriorUpperObservation x₀) := by
  classical
  have hx : Measurable (fun z : Live => z.val.1) := measurable_fst.comp measurable_subtype_coe
  let A : Set Live := (fun z : Live => z.val.1) ⁻¹' (Xi : Set (Fin (n+2) → ℝ))
  have hs : MeasurableSet A := ((isOpen_interiorStrictChamber isOpen_Ioo (n+2)).measurableSet).preimage hx
  have hPiece : Measurable (A.piecewise (fun z : Live => z.val.1) (fun _ => x₀.val)) :=
    hx.piecewise hs measurable_const
  have hm : Measurable (fun z : Live => (twoRegularInteriorUpperObservation x₀ z).val) := by
    convert hPiece using 1
    funext z
    by_cases hz : z.val.1 ∈ (Xi : Set (Fin (n+2) → ℝ)) <;> simp [twoRegularInteriorUpperObservation,A,hz]
  exact hm.subtype_mk

/-- Applying the strict upper observation to the normalized initial link
recovers the prescribed upper start almost surely. -/
theorem ae_actualTwoRegularUnequalNormalizedLink_projection
    (R : ScalarDiffusionRegularOn a b Interior) (hc : c ∈ Interior)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (x₀ x : Xi) :
    ∀ᵐ z ∂Λ h x, twoRegularInteriorUpperObservation x₀ z = x := by
  filter_upwards [ae_actualTwoRegularUnequalNormalizedLink_upper R hc h hh x] with z hz
  apply Subtype.ext
  exact (twoRegularInteriorUpperObservation_eq_of_mem x₀ z (hz ▸ x.property)).trans hz

/-- The normalized link followed by the upper observation is the identity
kernel, with the true positive finite upper normalizer. -/
theorem deterministic_comp_actualTwoRegularUnequalNormalizedLink
    (R : ScalarDiffusionRegularOn a b Interior) (hc : c ∈ Interior)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    (x₀ : Xi) :
    Kernel.deterministic (twoRegularInteriorUpperObservation x₀)
      (measurable_twoRegularInteriorUpperObservation x₀) ∘ₖ Λ h = Kernel.id := by
  let _ := actualTwoRegularUnequalNormalizedLink_isMarkov h hh hH
  apply Kernel.ext_fun
  intro x f hf
  rw [Kernel.lintegral_comp _ _ _ hf, Kernel.id_apply, lintegral_dirac' _ hf]
  simp only [Kernel.lintegral_deterministic' (measurable_twoRegularInteriorUpperObservation x₀) hf]
  have hProj := ae_actualTwoRegularUnequalNormalizedLink_projection R hc h hh x₀ x
  rw [lintegral_congr_ae (hProj.mono (fun z hz => congrArg f hz)),lintegral_const,measure_univ,mul_one]

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
