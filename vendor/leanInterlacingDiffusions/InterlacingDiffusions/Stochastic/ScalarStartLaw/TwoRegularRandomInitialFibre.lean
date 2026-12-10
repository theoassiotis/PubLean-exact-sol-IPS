module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularNormalizedFibreReadout
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalFibreProduct
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBorelBlockKernel

/-! The actual normalized regular-wall link as an initial probability
on a strict fibre, for launching the original independent drivers. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
open ScalarStartLaw ScalarTwoRegularSiegmundFamily
open InterlacingDiffusions.Analysis

variable {l u : ℝ} {a b : ℝ → ℝ} {c : ℝ} {n : ℕ}
local notation "Interior" => Ioo l u
local notation "Xi" => interiorStrictChamber Interior (n+2)
local notation "Y" => interiorStrictChamber Interior (n+1)
local notation "A" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n

/-- Insert the fixed upper row into the strict initial lower fibre on the
physical two-wall carrier. -/
def twoRegularStrictFibrePair (x : Xi) (y : StrictUnequalInitialFibre x) : Live :=
  ⟨(x.val,y.val),y.interlaces,y.strictMono,fun i => Ioo_subset_Icc_self (x.property.2 i),
    y.mem_interval ordConnected_Ioo⟩

theorem measurableEmbedding_twoRegularStrictFibrePair (x : Xi) :
    MeasurableEmbedding (twoRegularStrictFibrePair x) := by
  let e : StrictUnequalInitialFibre x → Live := twoRegularStrictFibrePair x
  have hCar : MeasurableSet (Live : Set A) :=
    measurableSet_twoRegularBlockLiveCarrier (unequalInitialWeak (n+1)) (isClosed_unequalInterlacing (n+1))
  let hEmb : MeasurableEmbedding (Subtype.val : Live → A) := MeasurableEmbedding.subtype_coe hCar
  have he : MeasurableEmbedding (Subtype.val ∘ e : StrictUnequalInitialFibre x → A) :=
    (MeasurableEmbedding.subtype_coe (measurableSet_strictFibre x.val)).prodMk_left x.val
  refine ⟨fun _ _ hz => he.injective (congrArg Subtype.val hz),
    hEmb.measurable_comp_iff.mp he.measurable,?_⟩
  intro U hU
  exact hEmb.measurableSet_image.mp (by rw [← image_comp]; exact he.measurableSet_image.mpr hU)

/-- Use the actual normalized source law on the strict sample fibre.
The map to the pair is literal, including the fixed upper coordinates. -/
def twoRegularInitialFibreMeasure (a₁ b₁ : ℝ → ℝ) (c₁ : ℝ) (x : Xi) (h : Y → ℝ≥0∞) :
    Measure (StrictUnequalInitialFibre x) :=
  Measure.comap (twoRegularStrictFibrePair x) (actualTwoRegularUnequalNormalizedLink a₁ b₁ l u c₁ n h x)

variable (x : interiorStrictChamber (Ioo l u) (n+2)) (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (hc : c ∈ Ioo l u) (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) (hh : Measurable h)

local notation "μ" => twoRegularInitialFibreMeasure a b c x h

include R hc hh in
theorem map_twoRegularInitialFibreMeasure :
    (μ).map (twoRegularStrictFibrePair x) = Λ h x := by
  unfold twoRegularInitialFibreMeasure
  rw [(measurableEmbedding_twoRegularStrictFibrePair x).map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  obtain ⟨hbar,hm,hAgree,_⟩ :=
    actualTwoRegularUnequalNormalizer_eq_lintegral R hc h hh
  have hLaw := map_actualTwoRegularUnequalNormalizedLink_eq_fibre R hc h hh hbar hm hAgree x
  have hGraph : ∀ᵐ z ∂(Λ h x).map (Subtype.val : Live → A),
      z.1 = x.val ∧ z.2 ∈ strictFibre x.val := by
    rw [hLaw]
    have hm : Measurable (Prod.mk x.val : (Fin (n+1) → ℝ) → A) :=
      measurable_const.prodMk measurable_id
    apply (ae_map_iff hm.aemeasurable ((measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurable_snd (measurableSet_strictFibre x.val)))).mpr
    have hNull := ae_mono (Measure.restrict_le_self (s := fibre x.val)) (strictFibre_ae_eq_fibre x.val)
    have hStrict : ∀ᵐ y ∂(volume.restrict (fibre x.val)), y ∈ strictFibre x.val := by
      filter_upwards [hNull,ae_restrict_mem (measurableSet_fibre x.val)] with y he hy
      exact he.mpr hy
    exact (hStrict.filter_mono (withDensity_absolutelyContinuous _ _).ae_le).mono
      fun _ hmem => ⟨rfl,hmem⟩
  filter_upwards [ae_of_ae_map (f := Subtype.val) measurable_subtype_coe.aemeasurable hGraph]
    with z hz
  exact ⟨⟨z.val.2,hz.2⟩,Subtype.ext (Prod.ext hz.1.symm rfl)⟩

include R hc hh in
theorem isProbabilityMeasure_twoRegularInitialFibreMeasure
    (hNorm : ∀ x' : Xi, 0 < H h x' ∧ H h x' < ∞) :
    IsProbabilityMeasure μ := by
  let _ : IsMarkovKernel (Λ h) := isMarkovKernel_normalizedLink _
    (hh.comp measurable_liveYProjection) hNorm
  have hMass := congrArg (fun ν : Measure Live => ν univ)
    (map_twoRegularInitialFibreMeasure x R hc h hh)
  rw [Measure.map_apply ((measurableEmbedding_twoRegularStrictFibrePair x).measurable) MeasurableSet.univ,preimage_univ] at hMass
  exact ⟨hMass.trans measure_univ⟩

include R hc hh in
theorem twoRegularFibreProduct_initialMap
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (z₀ : Live)
    (Z : ℝ≥0 → InitialProductSpace μ P → A) (hInit : ∀ p, Z 0 p = (x.val,p.1.val)) :
    ((μ).prod P).completion.map (liveCarrierPath z₀ Z 0) = Λ h x := by
  have hPath : liveCarrierPath z₀ Z 0 = fun (p : InitialProductSpace μ P) =>
      twoRegularStrictFibrePair x p.1 := by
    funext p
    apply Subtype.ext
    have hMem : Z (0 : ℝ).toNNReal p ∈ (Live : Set A) := by
      rw [Real.toNNReal_zero,hInit]
      exact (twoRegularStrictFibrePair x p.1).property
    rw [liveCarrierPath_coe_of_mem _ _ _ _ hMem,Real.toNNReal_zero,hInit]
    rfl
  rw [hPath]
  exact (HasLaw.fun_comp
    ⟨(measurableEmbedding_twoRegularStrictFibrePair x).measurable.aemeasurable,
      map_twoRegularInitialFibreMeasure x R hc h hh⟩
    (initialProductCompleteFiltration_initial_hasLaw μ P)).map_eq

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
