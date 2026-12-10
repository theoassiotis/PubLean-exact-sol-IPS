module

public import InterlacingDiffusions.Kernel.WeightedFibreUpperSupport
public import InterlacingDiffusions.BrownianSupport
public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices

/-! The actual normalized initial row of (24) as a probability measure on
a pointwise strict unequal interlacing fibre over fixed X. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory BigOperators
namespace InterlacingDiffusions.Stochastic

variable {I : Set ℝ} {n : ℕ}

abbrev unequalInitialWeak (n : ℕ) : Set ((Fin (n+1) → ℝ) × (Fin n → ℝ)) :=
  {z | unequalInterlaces z.1 z.2}

abbrev UnequalInitialLive (I : Set ℝ) (n : ℕ) :=
  ↥(interlacingLiveSet (unequalInitialWeak n) I I)

/-- The normalized source link assigns full mass to this literal strict
interlacing fibre. Working on it makes the initial inequalities pointwise. -/
abbrev StrictUnequalInitialFibre (x : interiorStrictChamber I (n+1)) := ↥(strictFibre x.val)

namespace StrictUnequalInitialFibre

/-- A fixed strict fibre point for total carrier observations. -/
def midpoint (x : interiorStrictChamber I (n+1)) : StrictUnequalInitialFibre x :=
  ⟨fun i => (x.val i.castSucc + x.val i.succ) / 2, by
    intro i
    have h : x.val i.castSucc < x.val i.succ := x.property.1 Fin.castSucc_lt_succ
    change x.val i.castSucc < _ ∧ _ < x.val i.succ
    constructor <;> linarith⟩

variable {x : interiorStrictChamber I (n+1)} (y : StrictUnequalInitialFibre x)

theorem interlaces : unequalInterlaces x.val y.val :=
  fun i => ⟨(y.property i).1.le, (y.property i).2.le⟩

theorem strictMono : StrictMono y.val :=
  strictMono_of_mem_strictFibre x.property.1.monotone y.property

theorem hull (i : Fin n) : y.val i ∈ Icc (x.val 0) (x.val (Fin.last n)) :=
  ⟨(x.property.1.monotone (Fin.zero_le i.castSucc)).trans (y.interlaces i).1,
    (y.interlaces i).2.trans (x.property.1.monotone (Fin.le_last i.succ))⟩

theorem mem_interval (hConn : OrdConnected I) (i : Fin n) : y.val i ∈ I :=
  hConn.out (x.property.2 0) (x.property.2 (Fin.last n)) (y.hull i)

theorem weak_incidence :
    (∀ i j, (InterlacingWallIndices.unequal n).lower i = some j → y.val j ≤ x.val i) ∧
    (∀ i j, (InterlacingWallIndices.unequal n).upper i = some j → x.val i ≤ y.val j) :=
  InterlacingWallIndices.unequal_weak_incidence y.interlaces

theorem strict_rank : StrictMono (Sum.elim x.val y.val ∘ unequalFlowRankEquiv n) :=
  strictMono_unequalFlowRankEquiv _ _ y.property

/-- Place the strict-fibre state into the production live pair carrier. -/
def pair (hConn : OrdConnected I) (z : StrictUnequalInitialFibre x) : UnequalInitialLive I n :=
  ⟨(x.val,z.val), z.interlaces, z.strictMono, x.property.2, z.mem_interval hConn⟩

variable (hI : IsOpen I) (hConn : OrdConnected I)

include hI in
theorem pair_embedding : MeasurableEmbedding (fun y : StrictUnequalInitialFibre x => pair hConn y) := by
  have hEmb : MeasurableEmbedding (Subtype.val : UnequalInitialLive I n → _) :=
    MeasurableEmbedding.subtype_coe
      (interlacingLiveSet_measurableSet (isClosed_unequalInterlacing n) hI.isLocallyClosed hI.isLocallyClosed)
  let e : StrictUnequalInitialFibre x → UnequalInitialLive I n := fun y => pair hConn y
  have he : MeasurableEmbedding (Subtype.val ∘ e : StrictUnequalInitialFibre x → _) :=
    (MeasurableEmbedding.subtype_coe (measurableSet_strictFibre x.val)).prodMk_left x.val
  refine ⟨fun _ _ h => he.injective (congrArg Subtype.val h),
    hEmb.measurable_comp_iff.mp he.measurable, ?_⟩
  intro A hA
  exact hEmb.measurableSet_image.mp (by rw [← image_comp]; exact he.measurableSet_image.mpr hA)

private theorem mem_range_pair {z : UnequalInitialLive I n} (hx : z.val.1 = x.val) (hy : z.val.2 ∈ strictFibre x.val) :
    z ∈ range (fun y : StrictUnequalInitialFibre x => pair hConn y) :=
  ⟨⟨z.val.2,hy⟩, Subtype.ext (Prod.ext hx.symm rfl)⟩

variable {w : ℝ → ℝ≥0∞} (hm : Measurable w) (hf : ∀ z, w z ≠ ⊤)
local notation "L" => physicalWeightedFibreKernel hI (isClosed_unequalInterlacing n) w

include hm hf in
private theorem ae_weighted_pair_range :
    ∀ᵐ z ∂L x, z ∈ range (fun y : StrictUnequalInitialFibre x => pair hConn y) := by
  let D := physicalLiveYFibre (weak := unequalInitialWeak n) x
  let μ := (volume : Measure (Fin n → ℝ)).restrict D
  have hCoincide : ∀ᵐ y ∂μ, strictFibre x.val y = fibre x.val y :=
    ae_mono Measure.restrict_le_self (strictFibre_ae_eq_fibre x.val)
  have hD : MeasurableSet D := measurableSet_physicalLiveYFibre hI (isClosed_unequalInterlacing n) x
  have hStrict : ∀ᵐ y ∂μ, y ∈ strictFibre x.val := by
    filter_upwards [ae_restrict_mem hD,hCoincide] with y hy he
    change (x.val,y) ∈ interlacingLiveSet (unequalInitialWeak n) I I at hy
    have he' : y ∈ fibre x.val := ⟨fun i => (hy.1 i).1, fun i => (hy.1 i).2⟩
    exact he.mpr he'
  have hMap : ∀ᵐ z ∂(L x).map Subtype.val, z.1 = x.val ∧ z.2 ∈ strictFibre x.val := by
    rw [map_physicalWeightedFibreKernel hI (isClosed_unequalInterlacing n) hm hf x]
    have hLift : Measurable (Prod.mk x.val : (Fin n → ℝ) → _) :=
      measurable_const.prodMk measurable_id
    have hSet : MeasurableSet {z : (Fin (n+1) → ℝ) × (Fin n → ℝ) |
        z.1 = x.val ∧ z.2 ∈ strictFibre x.val} :=
      (measurableSet_eq_fun measurable_fst measurable_const).inter
        (measurable_snd (measurableSet_strictFibre x.val))
    apply (ae_map_iff hLift.aemeasurable hSet).mpr
    change ∀ᵐ y ∂μ.withDensity (fun y => ∏ i, w (y i)), x.val = x.val ∧ y ∈ strictFibre x.val
    exact (hStrict.filter_mono (withDensity_absolutelyContinuous _ _).ae_le).mono fun _ h => ⟨rfl,h⟩
  exact (ae_of_ae_map (f := Subtype.val) measurable_subtype_coe.aemeasurable hMap).mono
    fun z hz => mem_range_pair hConn hz.1 hz.2

variable (h : UnequalInitialLive I n → ℝ≥0∞)

/-- The original normalized weighted link, transferred to the strict
fixed-X sample parameter. -/
def measure : Measure (StrictUnequalInitialFibre x) := by
  letI := physicalWeightedFibreKernel_isSFinite hI (isClosed_unequalInterlacing n) hf
  exact Measure.comap (fun y : StrictUnequalInitialFibre x => pair hConn y) (normalizedLink L h x)

include hm in
theorem map_measure :
    letI := physicalWeightedFibreKernel_isSFinite hI (isClosed_unequalInterlacing n) hf
    (measure (x := x) hI hConn hf h).map (fun y => pair hConn y) = normalizedLink L h x := by
  letI := physicalWeightedFibreKernel_isSFinite hI (isClosed_unequalInterlacing n) hf
  change (Measure.comap (fun y : StrictUnequalInitialFibre x => pair hConn y)
    (normalizedLink L h x)).map _ = _
  rw [(pair_embedding (x := x) hI hConn).map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  exact (ae_weighted_pair_range (x := x) hI hConn hm hf).filter_mono
    (normalizedLink_absolutelyContinuous L h x).ae_le

include hm in
/-- The probability normalization uses the true finite positive integral
at the given strict upper state. -/
theorem isProbabilityMeasure_measure (hh : Measurable h)
    (hH : 0 < kernelNormalizer L h x ∧ kernelNormalizer L h x < ⊤) :
    IsProbabilityMeasure (measure (x := x) hI hConn hf h) := by
  letI := physicalWeightedFibreKernel_isSFinite hI (isClosed_unequalInterlacing n) hf
  constructor
  have hTotal := congrArg (fun μ : Measure (UnequalInitialLive I n) => μ univ)
    (map_measure (x := x) hI hConn hm hf h)
  change ((measure (x := x) hI hConn hf h).map (pair hConn)) univ =
    normalizedLink L h x univ at hTotal
  rw [Measure.map_apply (pair_embedding (x := x) hI hConn).measurable MeasurableSet.univ,
    preimage_univ] at hTotal
  rw [hTotal, normalizedLink_apply_set L hh, setLIntegral_univ]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ hh]
  exact ENNReal.mul_inv_cancel hH.1.ne' hH.2.ne

end StrictUnequalInitialFibre
end InterlacingDiffusions.Stochastic
