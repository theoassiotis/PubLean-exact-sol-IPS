module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedKernel
public import InterlacingDiffusions.Kernel.IndependentTilt

/-! The normalized initial joint and lower rows are the literal source
fibre densities of (27) and Theorem 2.19. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators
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

include W R D hc hk in
/-- The initial joint law retains the chosen upper point exactly and
assigns the lower fibre the literal normalized density from (27). -/
theorem map_actualOneWallUnequalNormalizedLink_eq_fibre
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hbar : (Fin (n+1) → ℝ) → ℝ≥0∞) (hbarM : Measurable hbar)
    (hbarH : ∀ y : Y, hbar y.val = h y) (x : Xi) :
    Measure.map (Subtype.val : S → Pair) (Λ h x) =
      Measure.map (Prod.mk x.val) ((volume.restrict (fibre x.val)).withDensity
        (fun y => ENNReal.ofReal (∏ i, mhat (y i)) * hbar y / H h x)) := by
  let xx : Xw := regularInteriorUpperInclusion x
  let d (z : Pair) := hbar z.2 / H h x
  have hd : Measurable d := (hbarM.comp measurable_snd).div_const _
  have hLift : Measurable (Prod.mk x.val : (Fin (n+1) → ℝ) → Pair) :=
    measurable_const.prodMk measurable_id
  have he : (fun z : S => h (liveYProjection z) / H h x) =
      d ∘ (Subtype.val : S → Pair) := by
    funext z
    change h (liveYProjection z) / H h x = hbar z.val.2 / H h x
    rw [← hbarH (liveYProjection z)]
    rfl
  have hm := measurable_actualPhysicalDualSpeed R hc k
  have hFin := actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
  let ν : Measure (Fin (n+1) → ℝ) := volume.restrict (fibre x.val)
  let dw (y : Fin (n+1) → ℝ) := ∏ i, w (y i)
  have hdw : Measurable dw :=
    Finset.measurable_fun_prod _ (fun i _ => hm.comp (measurable_pi_apply i))
  unfold actualOneWallUnequalNormalizedLink
  rw [normalizedLink_apply (Li) (hh.comp measurable_liveYProjection)]
  change Measure.map (Subtype.val : S → Pair)
    ((Lw xx).withDensity (fun z => h (liveYProjection z) / H h x)) = _
  rw [he,map_withDensity_observable _ _ _ measurable_subtype_coe hd,
    map_regularWeightedFibreKernel R.isOpen hJ hw hm hFin xx,
    restrict_regularLiveYFibre_unequal_eq (W := W) R D xx]
  change (Measure.map (Prod.mk x.val) (ν.withDensity dw)).withDensity d =
    Measure.map (Prod.mk x.val) (ν.withDensity _)
  rw [← map_withDensity_observable _ _ _ hLift hd,← withDensity_mul _ hdw (hd.comp hLift)]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_strictInterior_oneWall_fibre (W := W) R D x.val xx.property.2 x.property.1.monotone]
    with y hy
  change dw y * (hbar y / H h x) = _
  rw [show dw y = ENNReal.ofReal (∏ i, mhat (y i)) from prod_actualPhysicalDualSpeed hk _ hy.2,
    mul_div_assoc]

include W R D hc hk in
/-- The actual lower marginal of the normalized initial joint link is
the speed-weighted lower eigenfunction on the true source fibre. -/
theorem map_actualOneWallUnequalNormalizedLink_lower_eq_fibre
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hbar : (Fin (n+1) → ℝ) → ℝ≥0∞) (hbarM : Measurable hbar)
    (hbarH : ∀ y : Y, hbar y.val = h y) (x : Xi) :
    Measure.map (fun z : S => z.val.2) (Λ h x) =
      (volume.restrict (fibre x.val)).withDensity
        (fun y => ENNReal.ofReal (∏ i, mhat (y i)) * hbar y / H h x) := by
  have hJt := map_actualOneWallUnequalNormalizedLink_eq_fibre (W := W) R D hc hk h hh hbar hbarM hbarH x
  have hMap := congrArg (Measure.map (Prod.snd : Pair → (Fin (n+1) → ℝ))) hJt
  have hLift : Measurable (Prod.mk x.val : (Fin (n+1) → ℝ) → Pair) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map measurable_snd measurable_subtype_coe,
    Measure.map_map measurable_snd hLift] at hMap
  simpa only [show (Prod.snd : Pair → (Fin (n+1) → ℝ)) ∘ Prod.mk x.val = id from rfl,
    Measure.map_id,Function.comp_def] using hMap

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
