module

public import InterlacingDiffusions.Kernel.WeightedFibreUpperSupport
public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices

/-! The equal-size normalized initial row of (24) carried by pointwise
strict physical interlacing over fixed X, including an unbounded first
lower coordinate. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory BigOperators
namespace InterlacingDiffusions.Stochastic

abbrev equalInitialWeak (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {z | equalInterlaces z.1 z.2}

abbrev EqualInitialLive (I : Set ℝ) (n : ℕ) :=
  ↥(interlacingLiveSet (equalInitialWeak n) I I)

variable {I : Set ℝ} {n : ℕ}

/-- Equal-size initial support with every X/Y contact removed. The first
Y coordinate is only constrained by its physical domain and the source
inequality below the first X coordinate. -/
def strictEqualInitialSupport (x : interiorStrictChamber I n) : Set (EqualInitialLive I n) :=
  {z | z.val.1 = x.val ∧ ∀ i j, z.val.2 i ≠ x.val j}

abbrev StrictEqualInitialFibre (x : interiorStrictChamber I n) :=
  ↥(strictEqualInitialSupport x)

namespace StrictEqualInitialFibre

variable {x : interiorStrictChamber I n}

theorem measurableSet_support : MeasurableSet (strictEqualInitialSupport x) := by
  have hX : Measurable (fun z : EqualInitialLive I n => z.val.1) :=
    measurable_fst.comp measurable_subtype_coe
  have hY (i : Fin n) : Measurable (fun z : EqualInitialLive I n => z.val.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_subtype_coe)
  have hSet : strictEqualInitialSupport x =
      {z | z.val.1 = x.val} ∩ ⋂ i : Fin n, ⋂ j : Fin n, {z | z.val.2 i ≠ x.val j} := by
    ext z
    simp only [strictEqualInitialSupport, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [hSet]
  exact (measurableSet_eq_fun hX measurable_const).inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => (measurableSet_eq_fun (hY i) measurable_const).compl)

/-- The actual live pair with the exact physical coordinates. -/
abbrev pair (z : StrictEqualInitialFibre x) : EqualInitialLive I n := z.val

def lowerState (z : StrictEqualInitialFibre x) : Fin n → ℝ := z.val.val.2

theorem pair_embedding : MeasurableEmbedding (pair : StrictEqualInitialFibre x → EqualInitialLive I n) :=
  MeasurableEmbedding.subtype_coe measurableSet_support

theorem lowerState_measurable : Measurable (lowerState : StrictEqualInitialFibre x → (Fin n → ℝ)) :=
  measurable_snd.comp (measurable_subtype_coe.comp measurable_subtype_coe)

theorem upper_eq (z : StrictEqualInitialFibre x) : z.pair.val.1 = x.val :=
  z.property.1

theorem interlaces (z : StrictEqualInitialFibre x) : equalInterlaces x.val z.lowerState :=
  z.upper_eq ▸ z.pair.property.1

theorem strictMono (z : StrictEqualInitialFibre x) : StrictMono z.lowerState :=
  z.pair.property.2.1

theorem lower_mem_interval (z : StrictEqualInitialFibre x) (i : Fin n) : z.lowerState i ∈ I :=
  z.pair.property.2.2.2 i

theorem weak_incidence (z : StrictEqualInitialFibre x) :
    (∀ i j, (InterlacingWallIndices.equal n).lower i = some j → z.lowerState j ≤ x.val i) ∧
    (∀ i j, (InterlacingWallIndices.equal n).upper i = some j → x.val i ≤ z.lowerState j) :=
  InterlacingWallIndices.equal_weak_incidence z.interlaces

theorem strict_rank (z : StrictEqualInitialFibre x) :
    StrictMono (Sum.elim x.val z.lowerState ∘ equalFlowRankEquiv n) :=
  strictMono_equalFlowRankEquiv _ _
    (fun i => lt_of_le_of_ne (z.interlaces.1 i) (z.property.2 i i))
    (fun i j hij => lt_of_le_of_ne (z.interlaces.2 i j hij) (z.property.2 j i).symm)

variable (hI : IsOpen I) {w : ℝ → ℝ≥0∞}
  (hm : Measurable w) (hf : ∀ z, w z ≠ ⊤)
local notation "L" => physicalWeightedFibreKernel hI (isClosed_equalInterlacing n) w

include hm hf in
private theorem ae_weighted_support : ∀ᵐ z ∂L x, z ∈ strictEqualInitialSupport x := by
  let D := physicalLiveYFibre (weak := equalInitialWeak n) x
  let μ := (volume : Measure (Fin n → ℝ)).restrict D
  have hNoTie : ∀ᵐ y ∂μ, ∀ i j, y i ≠ x.val j := by
    apply ae_restrict_of_ae
    rw [volume_pi]
    exact ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j =>
      Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i (x.val j))
  have hMap : ∀ᵐ z ∂(L x).map Subtype.val, z.1 = x.val ∧ ∀ i j, z.2 i ≠ x.val j := by
    rw [map_physicalWeightedFibreKernel hI (isClosed_equalInterlacing n) hm hf x]
    have hLift : Measurable (Prod.mk x.val : (Fin n → ℝ) → _) :=
      measurable_const.prodMk measurable_id
    have hE (i : Fin n) : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hSet : MeasurableSet {z : (Fin n → ℝ) × (Fin n → ℝ) |
        z.1 = x.val ∧ ∀ i j, z.2 i ≠ x.val j} := by
      simp only [ofPred_and,ofPred_forall]
      exact (measurableSet_eq_fun measurable_fst measurable_const).inter (MeasurableSet.iInter fun i =>
        MeasurableSet.iInter fun j => (measurableSet_eq_fun (hE i) measurable_const).compl)
    apply (ae_map_iff hLift.aemeasurable hSet).mpr
    change ∀ᵐ y ∂μ.withDensity (fun y => ∏ i, w (y i)), x.val = x.val ∧ ∀ i j, y i ≠ x.val j
    exact (hNoTie.filter_mono (withDensity_absolutelyContinuous _ _).ae_le).mono fun _ h => ⟨rfl,h⟩
  exact ae_of_ae_map (f := Subtype.val) measurable_subtype_coe.aemeasurable hMap

variable (h : EqualInitialLive I n → ℝ≥0∞)

/-- Exact normalized-link row sampled on the strict fixed-upper fibre. -/
def measure : Measure (StrictEqualInitialFibre x) := by
  letI := physicalWeightedFibreKernel_isSFinite hI (isClosed_equalInterlacing n) hf
  exact Measure.comap pair (normalizedLink L h x)

include hm in
theorem map_measure :
    letI := physicalWeightedFibreKernel_isSFinite hI (isClosed_equalInterlacing n) hf
    (measure (x := x) hI hf h).map pair = normalizedLink L h x := by
  let := physicalWeightedFibreKernel_isSFinite hI (isClosed_equalInterlacing n) hf
  change (Measure.comap pair (normalizedLink L h x)).map pair = _
  rw [pair_embedding.map_comap, show range (pair : StrictEqualInitialFibre x → _) =
      strictEqualInitialSupport x from Subtype.range_coe]
  apply Measure.restrict_eq_self_of_ae_mem
  exact (ae_weighted_support (x := x) hI hm hf).filter_mono
    (normalizedLink_absolutelyContinuous L h x).ae_le

include hm in
theorem isProbabilityMeasure_measure (hh : Measurable h)
    (hH : 0 < kernelNormalizer L h x ∧ kernelNormalizer L h x < ⊤) :
    IsProbabilityMeasure (measure (x := x) hI hf h) := by
  let := physicalWeightedFibreKernel_isSFinite hI (isClosed_equalInterlacing n) hf
  constructor
  have hTotal := congrArg (fun μ : Measure (EqualInitialLive I n) => μ univ)
    (map_measure (x := x) hI hm hf h)
  change ((measure (x := x) hI hf h).map pair) univ = normalizedLink L h x univ at hTotal
  rw [Measure.map_apply pair_embedding.measurable MeasurableSet.univ,preimage_univ] at hTotal
  rw [hTotal, normalizedLink_apply_set L hh, setLIntegral_univ]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ hh]
  exact ENNReal.mul_inv_cancel hH.1.ne' hH.2.ne

end StrictEqualInitialFibre
end InterlacingDiffusions.Stochastic
