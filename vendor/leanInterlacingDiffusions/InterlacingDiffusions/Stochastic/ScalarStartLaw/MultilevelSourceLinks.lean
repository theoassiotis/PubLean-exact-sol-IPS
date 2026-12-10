module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerUnequalKernelIntertwining
public import InterlacingDiffusions.Kernel.WeightedFibreUpperSupport
public import InterlacingDiffusions.Kernel.IndependentTilt

/-! The exact one-step measure in (33) and (35) on strict chambers. -/

@[expose] public section
noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {a b : ℝ → ℝ} {I : Set ℝ} {n : ℕ}
  (R : ScalarDiffusionRegularOn a b I) (c k : ℝ)

local notation "X" => interiorStrictChamber I (n+1)
local notation "Y" => interiorStrictChamber I n
local notation "Pair" => (Fin (n+1) → ℝ) × (Fin n → ℝ)
local notation "weakSet" => {z : Pair | unequalInterlaces z.1 z.2}
local notation "S" => interlacingLiveSet weakSet I I
local notation "hw" => isClosed_unequalInterlacing n
local notation "w" => actualPhysicalDualSpeed I a b c k
local notation "L" => physicalWeightedFibreKernel R.isOpen hw w

/-- The scalar lower weight integrated against the actual source fibre in
(33). The scale density of the upper generator is the speed of its dual. -/
def gtFibreNormalizer (g : Y → ℝ≥0∞) : X → ℝ≥0∞ :=
  kernelNormalizer L (g ∘ liveYProjection)

local notation "H" => gtFibreNormalizer (n := n) R c k

/-- The lower-row kernel in (35) and (36), from the actual normalized
two-level link on the strict starting carrier. -/
def gtLowerLink (g : Y → ℝ≥0∞) : Kernel X Y :=
  let _ := physicalWeightedFibreKernel_isSFinite R.isOpen hw
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  (normalizedLink L (g ∘ liveYProjection)).map liveYProjection

local notation "Λ" => gtLowerLink (n := n) R c k

theorem gtLowerLink_isMarkov (g : Y → ℝ≥0∞) (hg : Measurable g)
    (hH : ∀ x, 0 < H g x ∧ H g x < ∞) : IsMarkovKernel (Λ g) := by
  let _ := physicalWeightedFibreKernel_isSFinite R.isOpen hw
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  let _ := isMarkovKernel_normalizedLink L (hg.comp measurable_liveYProjection) hH
  exact Kernel.IsMarkovKernel.map _ measurable_liveYProjection

variable (hc : c ∈ I) (hk : 0 < k)

include hc hk in
/-- The full fibre in (33) and the lower marginal in (35) use exactly
the printed product of dual speeds and the same lower eigenfunction. -/
theorem gtFibreNormalizer_and_lowerLink_eq_density
    (g : Y → ℝ≥0∞) (hg : Measurable g) :
    ∃ gbar : (Fin n → ℝ) → ℝ≥0∞, Measurable gbar ∧
      (∀ y : Y, gbar y.val = g y) ∧
      (∀ x : X, H g x =
        ∫⁻ y in fibre x.val, ENNReal.ofReal (∏ i, scalarScaleDensity a b c k (y i)) * gbar y) ∧
      ∀ x : X, Measure.map Subtype.val (Λ g x) =
        (volume.restrict (fibre x.val)).withDensity
          (fun y => ENNReal.ofReal (∏ i, scalarScaleDensity a b c k (y i)) * gbar y / H g x) := by
  have hwm := measurable_actualPhysicalDualSpeed R hc k
  have hwf := actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
  let _ := physicalWeightedFibreKernel_isSFinite R.isOpen hw hwf
  obtain ⟨gbar,hm,ha,hInt⟩ := kernelNormalizer_physicalWeightedFibreKernel_Y R.isOpen hw hwm hwf hg
  refine ⟨gbar,hm,ha,?_,?_⟩
  · intro x
    change kernelNormalizer L (g ∘ liveYProjection) x = _
    rw [hInt x]
    rw [← restrict_physicalLiveYFibre_unequal_eq R x]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_physicalLiveYFibre R.isOpen hw x)] with y hy
    exact congrArg (· * gbar y) (prod_actualPhysicalDualSpeed hk y hy.2.2.2)
  · intro x
    let d (z : Pair) := gbar z.2 / H g x
    let lift : (Fin n → ℝ) → Pair := Prod.mk x.val
    have hLift : Measurable lift := measurable_const.prodMk measurable_id
    have hd : Measurable d := (hm.comp measurable_snd).div_const _
    have hwProd : Measurable (fun y : Fin n → ℝ => ∏ i, w (y i)) :=
      Finset.measurable_fun_prod _ (fun i _ => hwm.comp (measurable_pi_apply i))
    have hWeight : (fun z : S => g (liveYProjection z) / H g x) =
        d ∘ (Subtype.val : S → Pair) := by
      funext z
      change g (liveYProjection z) / H g x = gbar (liveYProjection z).val / H g x
      rw [ha]
    have hRead : (Subtype.val : Y → Fin n → ℝ) ∘ liveYProjection =
        Prod.snd ∘ (Subtype.val : S → Pair) := rfl
    unfold gtLowerLink
    dsimp only
    rw [Kernel.map_apply _ measurable_liveYProjection,
      Measure.map_map measurable_subtype_coe measurable_liveYProjection, hRead,
      ← Measure.map_map measurable_snd measurable_subtype_coe,
      normalizedLink_apply L (hg.comp measurable_liveYProjection)]
    change Measure.map Prod.snd (Measure.map Subtype.val
      ((L x).withDensity (fun z : S => g (liveYProjection z) / H g x))) = _
    rw [hWeight, map_withDensity_observable _ _ _ measurable_subtype_coe hd,
      map_physicalWeightedFibreKernel R.isOpen hw hwm hwf x,
      ← map_withDensity_observable _ _ _ hLift hd,
      Measure.map_map measurable_snd hLift]
    rw [show Prod.snd ∘ lift = id from rfl, Measure.map_id]
    rw [← withDensity_mul _ hwProd (hd.comp hLift), ← restrict_physicalLiveYFibre_unequal_eq R x]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_physicalLiveYFibre R.isOpen hw x)] with y hy
    change (∏ i, w (y i)) * (gbar y / H g x) = _
    rw [prod_actualPhysicalDualSpeed hk y hy.2.2.2, mul_div_assoc]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
