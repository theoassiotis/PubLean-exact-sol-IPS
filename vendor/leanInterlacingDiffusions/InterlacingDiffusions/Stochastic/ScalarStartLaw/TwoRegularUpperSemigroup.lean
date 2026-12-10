module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperKernel
public import InterlacingDiffusions.Analysis.KarlinMcGregor

/-! The upper two-wall composition follows from the actual scalar
semigroup and ordered Andréief on the physical interior measure. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "κ" => F.ambientReflectedTimeKernel hlu hNull L hb
local notation "OpenInterval" => Ioo l u
local notation "J" => Icc l u
local notation "ScalarRef" => (volume : Measure ℝ).restrict OpenInterval

local notation "d" => F.twoRegularUpperScalarDensity hlu hNull L hb R

variable {n : ℕ}

local notation "Upper" => interiorStrictChamber J (n+1)
local notation "Interior" => interiorStrictChamber OpenInterval (n+1)
local notation "Ref" => (volume : Measure (Fin (n+1) → ℝ)).restrict Interior

local notation "K" => F.actualTwoRegularUpperKernel (m := n+1) hlu hNull L hb R
local notation "Kₐ" => F.actualTwoRegularUpperAmbientKernel (m := n+1) hlu hNull L hb R

private theorem twoRegularUpperInteriorVolume_eq {m : ℕ} :
    (volume : Measure (Fin m → ℝ)).restrict (interiorStrictChamber OpenInterval m) =
      (Measure.pi (fun _ : Fin m => ScalarRef)).restrict (strictChamber m) := by
  rw [← Measure.restrict_pi_pi, ← scalarInteriorProduct_eq_pi, ← volume_pi,
    Measure.restrict_restrict (measurableSet_strictChamber m), interiorStrictChamber]

/-- Actual scalar Chapman–Kolmogorov in a density version, with the
integrability needed for the determinant formula. -/
theorem ae_twoRegularUpperScalarDensity_comp {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    ∀ᵐ z ∂ScalarRef,
      Integrable (fun y => d s x y * d t y z) ScalarRef ∧
      (∫ y, d s x y * d t y z ∂ScalarRef) = d (s+t) x z := by
  let f (r : ℝ≥0) (y z : ℝ) := ENNReal.ofReal (d r y z)
  have hm (r : ℝ≥0) (hr : 0 < r) : Measurable (uncurry (d r)) :=
    F.measurable_twoRegularUpperScalarDensity hlu hNull L hb R hr
  have he (r : ℝ≥0) (hr : 0 < r) : Measurable (uncurry (f r)) := (hm r hr).ennreal_ofReal
  have hK (r : ℝ≥0) (hr : 0 < r) : densityKernel ScalarRef (f r) = κ r := by
    ext1 y
    rw [densityKernel_apply _ (he r hr)]
    exact (F.ambientReflectedTimeKernel_eq_withDensity_upperScalarDensity hlu hNull L hb R hr y).symm
  have hAdd : densityKernel ScalarRef (f t) ∘ₖ densityKernel ScalarRef (f s) = densityKernel ScalarRef (f (s+t)) := by
    rw [hK t ht,hK s hs,hK (s+t) (add_pos hs ht)]
    exact (F.ambientReflectedTimeKernel_add hlu hNull L hb s t).symm
  rw [densityKernel_comp ScalarRef ScalarRef (he s hs) (he t ht)] at hAdd
  have hh := congrArg (fun M : Kernel ℝ ℝ => M x) hAdd
  have hd := measurable_density_convolution ScalarRef (he s hs) (he t ht)
  rw [densityKernel_apply _ hd,densityKernel_apply _ (he (s+t) (add_pos hs ht))] at hh
  have hEq := (withDensity_eq_iff_of_sigmaFinite hd.of_uncurry_left.aemeasurable
    ((he (s+t) (add_pos hs ht)).of_uncurry_left.aemeasurable)).mp hh
  have hn (r : ℝ≥0) (hr : 0 < r) (y z : ℝ) : 0 ≤ d r y z :=
    F.twoRegularUpperScalarDensity_nonneg hlu hNull L hb R hr y z
  filter_upwards [hEq] with z hz
  have hZ : ∫⁻ y, ENNReal.ofReal (d s x y * d t y z) ∂ScalarRef = ENNReal.ofReal (d (s+t) x z) := by
    simp_rw [ENNReal.ofReal_mul (hn s hs _ _)]
    exact hz
  have hnn : 0 ≤ᵐ[ScalarRef] fun y => d s x y * d t y z := ae_of_all _ fun y =>
    mul_nonneg (hn s hs x y) (hn t ht y z)
  have hInt : Integrable (fun y => d s x y * d t y z) ScalarRef := by
    refine ⟨(((hm s hs).of_uncurry_left).mul ((hm t ht).of_uncurry_right)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn,hZ]
    exact ENNReal.ofReal_lt_top
  refine ⟨hInt,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn)
    (hn (s+t) (add_pos hs ht) x z)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hInt hnn,hZ]

theorem actualTwoRegularUpperAmbientKernel_add_apply {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t)
    (x : Upper) : Kₐ (s+t) x.val = (Kₐ t ∘ₖ Kₐ s) x.val := by
  let d' (r : ℝ≥0) := determinantKernel (n := n+1) (d r)
  let f (r : ℝ≥0) (y z : Fin (n+1) → ℝ) := ENNReal.ofReal (d' r y z)
  have hm (r : ℝ≥0) (hr : 0 < r) : Measurable (uncurry (d' r)) :=
    F.measurable_determinant_twoRegularUpperScalarDensity hlu hNull L hb R hr
  have hf (r : ℝ≥0) (hr : 0 < r) : Measurable (uncurry (f r)) := (hm r hr).ennreal_ofReal
  have hn (r : ℝ≥0) (hr : 0 < r) (y : Upper) : 0 ≤ᵐ[Ref] d' r y.val :=
    (F.actualTwoRegularUpperKernel_properties hlu hNull L hb R hr y).1
  have hReverse : ∀ᵐ z ∂Ref, ∀ᵐ y ∂Ref, 0 ≤ d' t y z := by
    apply (Measure.ae_ae_comm (μ := Ref) (ν := Ref)
      (p := fun y z => 0 ≤ d' t y z) (measurableSet_le measurable_const (hm t ht))).mp
    filter_upwards [ae_restrict_mem (isOpen_interiorStrictChamber (I := OpenInterval) isOpen_Ioo (n+1)).measurableSet] with y hy
    exact hn t ht ⟨y,hy.1,fun i => Ioo_subset_Icc_self (hy.2 i)⟩
  have hScalar (i j : Fin (n+1)) :
      ∀ᵐ z : Fin (n+1) → ℝ ∂Measure.pi (fun _ : Fin (n+1) => ScalarRef),
        Integrable (fun y => d s (x.val i) y * d t y (z j)) ScalarRef ∧
        (∫ y, d s (x.val i) y * d t y (z j) ∂ScalarRef) = d (s+t) (x.val i) (z j) := by
    have he : Tendsto (fun z : Fin (n+1) → ℝ => z j)
        (ae (Measure.pi (fun _ : Fin (n+1) => ScalarRef))) (ae ScalarRef) :=
      Measure.tendsto_eval_ae_ae
    exact he.eventually (F.ae_twoRegularUpperScalarDensity_comp hlu hNull L hb R hs ht (x.val i))
  have hPair : ∀ᵐ z ∂Ref, ∀ i j : Fin (n+1),
      Integrable (fun y => d s (x.val i) y * d t y (z j)) ScalarRef ∧
      (∫ y, d s (x.val i) y * d t y (z j) ∂ScalarRef) = d (s+t) (x.val i) (z j) := by
    rw [twoRegularUpperInteriorVolume_eq]
    exact ae_restrict_of_ae (ae_all_iff.mpr fun i => ae_all_iff.mpr (hScalar i))
  change densityKernel Ref (f (s+t)) x.val = (densityKernel Ref (f t) ∘ₖ densityKernel Ref (f s)) x.val
  rw [densityKernel_comp Ref Ref (hf s hs) (hf t ht),
    densityKernel_apply _ (hf (s+t) (add_pos hs ht)),
    densityKernel_apply _ (measurable_density_convolution Ref (hf s hs) (hf t ht))]
  apply withDensity_congr_ae
  filter_upwards [hReverse,hPair] with z hz hp
  have hi : Integrable (fun y => d' s x.val y * d' t y z) Ref := by
    rw [twoRegularUpperInteriorVolume_eq]
    exact integrableOn_determinantKernel_comp ScalarRef (d s) (d t) x.val z (fun i j => (hp i j).1)
  have hInt : (∫ y, d' s x.val y * d' t y z ∂Ref) = d' (s+t) x.val z := by
    rw [twoRegularUpperInteriorVolume_eq]
    exact integral_determinantKernel_comp ScalarRef (d s) (d t) (d (s+t)) x.val z
      (fun i j => (hp i j).1) (fun i j => (hp i j).2)
  change ENNReal.ofReal (d' (s+t) x.val z) =
    ∫⁻ y, ENNReal.ofReal (d' s x.val y) * ENNReal.ofReal (d' t y z) ∂Ref
  rw [← hInt,ofReal_integral_eq_lintegral_ofReal hi]
  · apply lintegral_congr_ae
    exact (hn s hs x).mono (fun y hy => ENNReal.ofReal_mul hy)
  · exact ((hn s hs x).and hz).mono (fun _ hh => mul_nonneg hh.1 hh.2)

/-- The actual collision-killed upper kernel composes at all
nonnegative times on the strict closed-boundary strict chamber. -/
theorem actualTwoRegularUpperKernel_add (s t : ℝ≥0) : K (s+t) = K t ∘ₖ K s := by
  rcases eq_zero_or_pos s with rfl | hs
  · rw [zero_add,F.actualTwoRegularUpperKernel_zero hlu hNull L hb R,Kernel.comp_id]
  rcases eq_zero_or_pos t with rfl | ht
  · rw [add_zero,F.actualTwoRegularUpperKernel_zero hlu hNull L hb R,Kernel.id_comp]
  let e : Upper → Fin (n+1) → ℝ := Subtype.val
  have he : MeasurableEmbedding e :=
    MeasurableEmbedding.subtype_coe (measurableSet_twoRegularUpperState)
  have hMap (r : ℝ≥0) (hr : 0 < r) (x : Upper) : (K r x).map e = Kₐ r x.val :=
    F.map_actualTwoRegularUpperKernel_eq_ambient hlu hNull L hb R hr x
  ext1 x
  apply he.map_injective
  rw [hMap (s+t) (add_pos hs ht),Kernel.comp_apply,
    Measure.map_bind (K t).measurable.aemeasurable he.measurable.aemeasurable,
    F.actualTwoRegularUpperAmbientKernel_add_apply hlu hNull L hb R hs ht x,
    Kernel.comp_apply,← hMap s hs x,
    Measure.bind_map he.measurable.aemeasurable (Kₐ t).measurable.aemeasurable]
  exact Measure.bind_congr_right (Eventually.of_forall (fun y => (hMap t ht y).symm))

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
