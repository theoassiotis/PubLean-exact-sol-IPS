module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceLinks
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularNormalizedFibreReadout

/-! The normalized initial link retains literal weak interlacing after
projecting from the actual live pair to the lower chamber. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InterlacingDiffusions

/-- A live-pair measure supported on a fixed upper fibre projects to
lower states weakly interlacing with that same upper point. The
upper and lower physical carriers may differ. -/
theorem ae_map_liveYProjection_weak_of_fixed_upper {nx ny : ℕ}
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} {I J : Set ℝ}
    (hw : MeasurableSet weak) {μ : Measure (interlacingLiveSet weak I J)}
    (x : Fin nx → ℝ) (hx : ∀ᵐ z ∂μ, z.val.1 = x) :
    ∀ᵐ y ∂Measure.map liveYProjection μ, (x,y.val) ∈ weak := by
  have hp : Measurable (fun y : interiorStrictChamber J ny => (x,y.val)) :=
    measurable_const.prodMk measurable_subtype_coe
  apply (ae_map_iff measurable_liveYProjection.aemeasurable
    (p := fun y : interiorStrictChamber J ny => (x,y.val) ∈ weak) (hw.preimage hp)).mpr
  filter_upwards [hx] with z hz
  change (x,z.val.2) ∈ weak
  rw [← hz]
  exact z.property.1

/-- The kernel version of the fixed-upper-fibre support argument. -/
theorem ae_kernel_map_liveYProjection_weak_of_fixed_upper {A : Type*} [MeasurableSpace A]
    {nx ny : ℕ} {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} {I J : Set ℝ}
    (hw : MeasurableSet weak) (Γ : Kernel A (interlacingLiveSet weak I J))
    (a : A) (x : Fin nx → ℝ) (hx : ∀ᵐ z ∂Γ a, z.val.1 = x) :
    ∀ᵐ y ∂(Γ.map liveYProjection) a, (x,y.val) ∈ weak := by
  rw [Kernel.map_apply _ measurable_liveYProjection]
  exact ae_map_liveYProjection_weak_of_fixed_upper hw x hx

namespace Stochastic.ScalarStartLaw

/-- The source link in (35) is supported on the literal weak unequal
fibre for every strict upper start. -/
theorem ae_gtLowerLink_weakInterlaces {a b : ℝ → ℝ} {I : Set ℝ} {n : ℕ}
    (R : ScalarDiffusionRegularOn a b I) {c k : ℝ} (hc : c ∈ I)
    {g : interiorStrictChamber I n → ℝ≥0∞} (hg : Measurable g) (x : interiorStrictChamber I (n+1)) :
    ∀ᵐ y ∂gtLowerLink R c k g x, unequalInterlaces x.val y.val := by
  let hw := isClosed_unequalInterlacing n
  let w := actualPhysicalDualSpeed I a b c k
  have hwf : ∀ u, w u ≠ ∞ :=
    actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
  let _ := physicalWeightedFibreKernel_isSFinite R.isOpen hw hwf
  let Γ := normalizedLink (physicalWeightedFibreKernel R.isOpen hw w) (g ∘ liveYProjection)
  have hΓ : ∀ᵐ z ∂Γ x, z.val.1 = x.val :=
    ae_normalizedPhysicalWeightedFibreKernel_upper R.isOpen hw
      (measurable_actualPhysicalDualSpeed R hc k) hwf (hg.comp measurable_liveYProjection) x
  change ∀ᵐ y ∂(Γ.map liveYProjection) x, unequalInterlaces x.val y.val
  exact ae_kernel_map_liveYProjection_weak_of_fixed_upper hw.measurableSet Γ x x.val hΓ

end Stochastic.ScalarStartLaw

namespace Stochastic.OneWallRegularTwoLevelStage

open ScalarStartLaw

/-- The physical one-wall initial law has the same weak support
after observing the lower row. -/
theorem ae_actualOneWallUnequalNormalizedLowerLink_weakInterlaces
    {a b : ℝ → ℝ} {I : Set ℝ} {wall c k : ℝ} {n : ℕ}
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    {h : interiorStrictChamber I (n+1) → ℝ≥0∞} (hh : Measurable h)
    (x : interiorStrictChamber I (n+2)) :
    ∀ᵐ y ∂((actualOneWallUnequalNormalizedLink (wall := wall) (a := a) (b := b)
      (c := c) (k := k) R.isOpen h).map liveYProjection) x, unequalInterlaces x.val y.val := by
  let Γ := actualOneWallUnequalNormalizedLink (wall := wall) (a := a) (b := b) (c := c) (k := k) R.isOpen h
  exact ae_kernel_map_liveYProjection_weak_of_fixed_upper
    (isClosed_unequalInterlacing (n+1)).measurableSet Γ x x.val
    (ae_actualOneWallUnequalNormalizedLink_upper R.isOpen (measurable_actualPhysicalDualSpeed R hc k) h hh x)

end Stochastic.OneWallRegularTwoLevelStage

namespace Stochastic.ScalarTwoRegularSiegmundFamily

open ScalarStartLaw

/-- The physical two-wall initial law has the same weak support
after observing the lower row. -/
theorem ae_actualTwoRegularUnequalNormalizedLowerLink_weakInterlaces
    {a b : ℝ → ℝ} {l u c : ℝ} {n : ℕ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hc : c ∈ Ioo l u)
    {h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞} (hh : Measurable h)
    (x : interiorStrictChamber (Ioo l u) (n+2)) :
    ∀ᵐ y ∂((actualTwoRegularUnequalNormalizedLink a b l u c n h).map liveYProjection) x,
      unequalInterlaces x.val y.val := by
  let Γ := actualTwoRegularUnequalNormalizedLink a b l u c n h
  exact ae_kernel_map_liveYProjection_weak_of_fixed_upper
    (isClosed_unequalInterlacing (n+1)).measurableSet Γ x x.val
    (ae_actualTwoRegularUnequalNormalizedLink_upper R hc h hh x)

end Stochastic.ScalarTwoRegularSiegmundFamily

end InterlacingDiffusions
