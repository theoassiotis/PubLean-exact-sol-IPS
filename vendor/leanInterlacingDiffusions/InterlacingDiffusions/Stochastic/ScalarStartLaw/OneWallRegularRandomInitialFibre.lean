module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedFibreLaw
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalFibreProduct
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomFibreLaw

/-! The actual normalized regular-wall link as an initial probability
on a strict fibre, for launching the original independent drivers. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw

variable {I : Set ℝ} {wall : ℝ} {a b : ℝ → ℝ} {c k : ℝ} {n : ℕ}
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "A" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Live" => interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I
local notation "Λ" => actualOneWallUnequalNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n)
local notation "H" => actualOneWallUnequalNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n)

theorem measurableEmbedding_regularStrictFibrePair (x : Xi) (hConn : OrdConnected I) (hI : IsOpen I) :
    MeasurableEmbedding (regularStrictFibrePair (wall := wall) x hConn) := by
  let e : StrictUnequalInitialFibre x → Live := regularStrictFibrePair (wall := wall) x hConn
  have hCar : MeasurableSet (Live : Set A) :=
    OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier (wall := wall)
      (unequalInitialWeak (n+1)) hI (isClosed_unequalInterlacing (n+1))
  let hEmb : MeasurableEmbedding (Subtype.val : Live → A) := MeasurableEmbedding.subtype_coe hCar
  have he : MeasurableEmbedding (Subtype.val ∘ e : StrictUnequalInitialFibre x → A) :=
    (MeasurableEmbedding.subtype_coe (measurableSet_strictFibre x.val)).prodMk_left x.val
  refine ⟨fun _ _ hz => he.injective (congrArg Subtype.val hz),
    hEmb.measurable_comp_iff.mp he.measurable,?_⟩
  intro U hU
  exact hEmb.measurableSet_image.mp (by rw [← image_comp]; exact he.measurableSet_image.mpr hU)

/-- Use the actual normalized source law on the strict sample fibre.
The map to the pair is literal, including the fixed upper coordinates. -/
def oneWallInitialFibreMeasure (x : Xi) (hConn : OrdConnected I) (hI : IsOpen I) (h : Y → ℝ≥0∞) :
    Measure (StrictUnequalInitialFibre x) :=
  Measure.comap (regularStrictFibrePair (wall := wall) x hConn) (Λ hI h x)

variable (x : interiorStrictChamber I (n+2)) {isLower : Bool} {W : ScalarOneWallExhaustion I isLower wall}
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hc : c ∈ I) (hk : 0 < k) (h : interiorStrictChamber I (n+1) → ℝ≥0∞) (hh : Measurable h)

local notation "μ" => oneWallInitialFibreMeasure
  (wall := wall) (a := a) (b := b) (c := c) (k := k) x R.ordConnected R.isOpen h

include W D hc hk hh in
theorem map_oneWallInitialFibreMeasure :
    (μ).map (regularStrictFibrePair (wall := wall) x R.ordConnected) = Λ R.isOpen h x := by
  unfold oneWallInitialFibreMeasure
  rw [(measurableEmbedding_regularStrictFibrePair (wall := wall) x R.ordConnected R.isOpen).map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  obtain ⟨hbar,hm,hAgree,_⟩ :=
    OneWallLifetimeKernelFamily.actualOneWallUnequalNormalizer_eq_lintegral
      (W := W) (k := k) R D hc h hh
  have hLaw := OneWallLifetimeKernelFamily.map_actualOneWallUnequalNormalizedLink_eq_fibre
    (W := W) R D hc hk h hh hbar hm hAgree x
  have hGraph : ∀ᵐ z ∂(Λ R.isOpen h x).map (Subtype.val : Live → A),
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

include W D hc hk hh in
theorem isProbabilityMeasure_oneWallInitialFibreMeasure
    (hNorm : ∀ x' : Xi, 0 < H R.isOpen h x' ∧ H R.isOpen h x' < ∞) :
    IsProbabilityMeasure μ := by
  let _ := actualOneWallUnequalNormalizedLink_isMarkov R.isOpen h hh hNorm
  have hMass := congrArg (fun ν : Measure Live => ν univ)
    (map_oneWallInitialFibreMeasure (W := W) x R D hc hk h hh)
  rw [Measure.map_apply ((measurableEmbedding_regularStrictFibrePair (wall := wall) x
      R.ordConnected R.isOpen).measurable) MeasurableSet.univ,preimage_univ] at hMass
  exact ⟨hMass.trans measure_univ⟩

include W D hc hk hh in
theorem oneWallFibreProduct_initialMap
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (z₀ : Live)
    (Z : ℝ≥0 → InitialProductSpace μ P → A) (hInit : ∀ p, Z 0 p = (x.val,p.1.val)) :
    ((μ).prod P).completion.map (liveCarrierPath z₀ Z 0) = Λ R.isOpen h x := by
  have hPath : liveCarrierPath z₀ Z 0 = fun (p : InitialProductSpace μ P) =>
      regularStrictFibrePair (wall := wall) x R.ordConnected p.1 := by
    funext p
    apply Subtype.ext
    have hMem : Z (0 : ℝ).toNNReal p ∈ (Live : Set A) := by
      rw [Real.toNNReal_zero,hInit]
      exact (regularStrictFibrePair (wall := wall) x R.ordConnected p.1).property
    rw [liveCarrierPath_coe_of_mem _ _ _ _ hMem,Real.toNNReal_zero,hInit]
    rfl
  rw [hPath]
  exact (HasLaw.fun_comp
    ⟨(measurableEmbedding_regularStrictFibrePair (wall := wall) x R.ordConnected R.isOpen).measurable.aemeasurable,
      map_oneWallInitialFibreMeasure (W := W) x R D hc hk h hh⟩
    (initialProductCompleteFiltration_initial_hasLaw μ P)).map_eq

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
