module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperKernel
public import InterlacingDiffusions.Analysis.KarlinMcGregor

/-! The upper one-wall composition follows from the actual scalar
semigroup and ordered Andréief on the physical interior measure. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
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
  (u v : I)

local notation "d" => F.upperScalarDensity G R D hNull hc hk L hb hρ hNoise u v
local notation "State" => insert wall I

variable {n : ℕ}

local notation "Upper" => interiorStrictChamber State (n+1)
local notation "Interior" => interiorStrictChamber I (n+1)
local notation "Ref" => (volume : Measure (Fin (n+1) → ℝ)).restrict Interior

local notation "K" => F.actualOneWallUpperKernel (m := n+1) G R D hNull hc hk L hb hρ hNoise u v
local notation "Kₐ" => F.actualOneWallUpperAmbientKernel (m := n+1) G R D hNull hc hk L hb hρ hNoise u v

variable (q₀ : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤))

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise
local notation "ScalarRef" => ((volume : Measure ℝ).restrict I)

include q₀ huv hEnd in
/-- Actual scalar Chapman–Kolmogorov in a density version, with the
integrability needed for the determinant formula. -/
theorem ae_upperScalarDensity_comp {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    ∀ᵐ z ∂ScalarRef,
      Integrable (fun y => d s x y * d t y z) ScalarRef ∧
      (∫ y, d s x y * d t y z ∂ScalarRef) = d (s+t) x z := by
  let f (r : ℝ≥0) (y z : ℝ) := ENNReal.ofReal (d r y z)
  have hm (r : ℝ≥0) (hr : 0 < r) : Measurable (uncurry (d r)) :=
    F.measurable_upperScalarDensity G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd hr
  have he (r : ℝ≥0) (hr : 0 < r) : Measurable (uncurry (f r)) := (hm r hr).ennreal_ofReal
  have hK (r : ℝ≥0) (hr : 0 < r) : densityKernel ScalarRef (f r) = κ r := by
    ext1 y
    rw [densityKernel_apply _ (he r hr)]
    exact (F.realTimeKernel_eq_withDensity_upperScalarDensity G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd hr y).symm
  have hAdd : densityKernel ScalarRef (f t) ∘ₖ densityKernel ScalarRef (f s) = densityKernel ScalarRef (f (s+t)) := by
    rw [hK t ht,hK s hs,hK (s+t) (add_pos hs ht)]
    exact (F.realTimeKernel_add hNull R D L hb hρ hNoise s t).symm
  rw [densityKernel_comp ScalarRef ScalarRef (he s hs) (he t ht)] at hAdd
  have hh := congrArg (fun M : Kernel ℝ ℝ => M x) hAdd
  have hd := measurable_density_convolution ScalarRef (he s hs) (he t ht)
  rw [densityKernel_apply _ hd,densityKernel_apply _ (he (s+t) (add_pos hs ht))] at hh
  have hEq := (withDensity_eq_iff_of_sigmaFinite hd.of_uncurry_left.aemeasurable
    ((he (s+t) (add_pos hs ht)).of_uncurry_left.aemeasurable)).mp hh
  have hn (r : ℝ≥0) (hr : 0 < r) (y z : ℝ) : 0 ≤ d r y z :=
    F.upperScalarDensity_nonneg G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd hr y z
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

include q₀ huv hEnd in
theorem actualOneWallUpperAmbientKernel_add_apply {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t)
    (x : Upper) : Kₐ (s+t) x.val = (Kₐ t ∘ₖ Kₐ s) x.val := by
  let d' (r : ℝ≥0) := determinantKernel (n := n+1) (d r)
  let f (r : ℝ≥0) (y z : Fin (n+1) → ℝ) := ENNReal.ofReal (d' r y z)
  have hm (r : ℝ≥0) (hr : 0 < r) : Measurable (uncurry (d' r)) :=
    F.measurable_determinant_upperScalarDensity G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd hr
  have hf (r : ℝ≥0) (hr : 0 < r) : Measurable (uncurry (f r)) := (hm r hr).ennreal_ofReal
  have hn (r : ℝ≥0) (hr : 0 < r) (y : Upper) : 0 ≤ᵐ[Ref] d' r y.val :=
    (F.actualOneWallUpperKernel_properties G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd hr y).1
  have hReverse : ∀ᵐ z ∂Ref, ∀ᵐ y ∂Ref, 0 ≤ d' t y z := by
    apply (Measure.ae_ae_comm (μ := Ref) (ν := Ref)
      (p := fun y z => 0 ≤ d' t y z) (measurableSet_le measurable_const (hm t ht))).mp
    filter_upwards [ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet] with y hy
    exact hn t ht ⟨y,hy.1,fun i => mem_insert_of_mem wall (hy.2 i)⟩
  have hScalar (i j : Fin (n+1)) :
      ∀ᵐ z : Fin (n+1) → ℝ ∂Measure.pi (fun _ : Fin (n+1) => ScalarRef),
        Integrable (fun y => d s (x.val i) y * d t y (z j)) ScalarRef ∧
        (∫ y, d s (x.val i) y * d t y (z j) ∂ScalarRef) = d (s+t) (x.val i) (z j) := by
    have he : Tendsto (fun z : Fin (n+1) → ℝ => z j)
        (ae (Measure.pi (fun _ : Fin (n+1) => ScalarRef))) (ae ScalarRef) :=
      Measure.tendsto_eval_ae_ae
    exact he.eventually (F.ae_upperScalarDensity_comp G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd hs ht (x.val i))
  have hPair : ∀ᵐ z ∂Ref, ∀ i j : Fin (n+1),
      Integrable (fun y => d s (x.val i) y * d t y (z j)) ScalarRef ∧
      (∫ y, d s (x.val i) y * d t y (z j) ∂ScalarRef) = d (s+t) (x.val i) (z j) := by
    rw [upperInteriorVolume_eq]
    exact ae_restrict_of_ae (ae_all_iff.mpr fun i => ae_all_iff.mpr (hScalar i))
  change densityKernel Ref (f (s+t)) x.val = (densityKernel Ref (f t) ∘ₖ densityKernel Ref (f s)) x.val
  rw [densityKernel_comp Ref Ref (hf s hs) (hf t ht),
    densityKernel_apply _ (hf (s+t) (add_pos hs ht)),
    densityKernel_apply _ (measurable_density_convolution Ref (hf s hs) (hf t ht))]
  apply withDensity_congr_ae
  filter_upwards [hReverse,hPair] with z hz hp
  have hi : Integrable (fun y => d' s x.val y * d' t y z) Ref := by
    rw [upperInteriorVolume_eq]
    exact integrableOn_determinantKernel_comp ScalarRef (d s) (d t) x.val z (fun i j => (hp i j).1)
  have hInt : (∫ y, d' s x.val y * d' t y z ∂Ref) = d' (s+t) x.val z := by
    rw [upperInteriorVolume_eq]
    exact integral_determinantKernel_comp ScalarRef (d s) (d t) (d (s+t)) x.val z
      (fun i j => (hp i j).1) (fun i j => (hp i j).2)
  change ENNReal.ofReal (d' (s+t) x.val z) =
    ∫⁻ y, ENNReal.ofReal (d' s x.val y) * ENNReal.ofReal (d' t y z) ∂Ref
  rw [← hInt,ofReal_integral_eq_lintegral_ofReal hi]
  · apply lintegral_congr_ae
    exact (hn s hs x).mono (fun y hy => ENNReal.ofReal_mul hy)
  · exact ((hn s hs x).and hz).mono (fun _ hh => mul_nonneg hh.1 hh.2)

include q₀ huv hEnd in
/-- The actual collision-killed upper kernel composes at all
nonnegative times on the strict half-closed chamber. -/
theorem actualOneWallUpperKernel_add (s t : ℝ≥0) : K (s+t) = K t ∘ₖ K s := by
  rcases eq_zero_or_pos s with rfl | hs
  · rw [zero_add,F.actualOneWallUpperKernel_zero G R D hNull hc hk L hb hρ hNoise u v,Kernel.comp_id]
  rcases eq_zero_or_pos t with rfl | ht
  · rw [add_zero,F.actualOneWallUpperKernel_zero G R D hNull hc hk L hb hρ hNoise u v,Kernel.id_comp]
  let e : Upper → Fin (n+1) → ℝ := Subtype.val
  have he : MeasurableEmbedding e :=
    MeasurableEmbedding.subtype_coe (measurableSet_oneWallUpperState R.isOpen.measurableSet)
  have hMap (r : ℝ≥0) (hr : 0 < r) (x : Upper) : (K r x).map e = Kₐ r x.val :=
    F.map_actualOneWallUpperKernel_eq_ambient G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd hr x
  ext1 x
  apply he.map_injective
  rw [hMap (s+t) (add_pos hs ht),Kernel.comp_apply,
    Measure.map_bind (K t).measurable.aemeasurable he.measurable.aemeasurable,
    F.actualOneWallUpperAmbientKernel_add_apply G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd hs ht x,
    Kernel.comp_apply,← hMap s hs x,
    Measure.bind_map he.measurable.aemeasurable (Kₐ t).measurable.aemeasurable]
  exact Measure.bind_congr_right (Eventually.of_forall (fun y => (hMap t ht y).symm))

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
