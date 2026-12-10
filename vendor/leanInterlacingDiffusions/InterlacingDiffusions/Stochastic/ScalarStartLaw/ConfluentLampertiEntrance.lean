module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactLampertiDoobComparison
public import InterlacingDiffusions.Analysis.ConfluentLampertiTubeScale
public import InterlacingDiffusions.Analysis.ScalarLampertiLipschitz
public import InterlacingDiffusions.Kernel.GaussianDysonLampertiConcentration
public import InterlacingDiffusions.Kernel.ConfluentDoobComparisonTolerance
public import InterlacingDiffusions.Kernel.ConfluentDoobLocalConcentration

/-! Normalization of the confluent determinant from a local Brownian
comparison on the actual regular diffusion source. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000

open Set Filter Function MeasureTheory ProbabilityTheory InterlacingDiffusions.Analysis
open scoped NNReal ENNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem le_add_of_scaled_tube {e : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1)
    {b m ν : ℝ≥0∞} (hm : m ≤ 1)
    (hDef : b ≤ m + (1-ENNReal.ofReal (1-e)))
    (hScaled : ENNReal.ofReal ((1-e)^3) * m ≤ ν) :
    b ≤ ν + ENNReal.ofReal (4*e) := by
  let w := ENNReal.ofReal ((1-e)^3)
  have hw₀ : 0 ≤ (1-e)^3 := pow_nonneg (by linarith) _
  have hw : w ≤ 1 := by
    change ENNReal.ofReal _ ≤ _
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by linarith) (by linarith))
  have hSplit : m ≤ ν + (1-w) := calc
    m = (w + (1-w)) * m := by rw [add_tsub_cancel_of_le hw,one_mul]
    _ = w*m + (1-w)*m := add_mul _ _ _
    _ ≤ ν + (1-w) := add_le_add hScaled ((mul_le_mul' le_rfl hm).trans_eq (mul_one _))
  have hw' : 1-w ≤ ENNReal.ofReal (3*e) := by
    unfold w
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 hw₀]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg (sq_nonneg e) (show 0 ≤ 3-e by linarith)]
  have he' : 1-ENNReal.ofReal (1-e) = ENNReal.ofReal e := by
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (sub_nonneg.mpr he₁)]
    congr 1
    ring
  calc
    b ≤ m + (1-ENNReal.ofReal (1-e)) := hDef
    _ ≤ ν + ENNReal.ofReal (3*e) + ENNReal.ofReal e := by
      rw [he']
      exact add_le_add (hSplit.trans (add_le_add le_rfl hw')) le_rfl
    _ = ν + ENNReal.ofReal (4*e) := by
      rw [add_assoc,← ENNReal.ofReal_add (by positivity) he]
      congr 2
      ring

variable
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {N : ℕ}

local notation "J" => interiorStrictChamber I (N+1)
local notation "μ" => (interiorChamberReferenceMeasure (n := N+1) (volume : Measure ℝ) I)

/-- On all measurable parts of a fixed local chart, strict Doob rows
dominate the pulled-back Gaussian reference up to any prescribed error,
uniformly at sufficiently short times and sufficiently close starts. -/
theorem eventually_strictDoob_dominates_gaussianLamperti
    {Cb Cd : ℝ≥0} (hb : LipschitzOnWith Cb b I) (hdual : LipschitzOnWith Cd (fun z => deriv a z - b z) I)
    {l u x : ℝ} (hx : x ∈ Ioo l u) (hseg : Icc l u ⊆ I)
    (d : ℝ≥0 → ℝ → ℝ → ℝ)
    (hdMeas : ∀ t > 0, ∀ z ∈ I, Measurable (d t z))
    (hdDom : ∀ t > 0, ∀ z : J, actualLifetimeRegularKMMeasure F R hNull hc hk t z.val ≤
      ambientStrictDeterminantMeasure (d t) z.val)
    (h : Fin (N+1) → ℝ → ℝ) (rate : ℝ)
    (hh : ∀ j, ContDiffAt ℝ ((N+1)-1 : ℕ) (h j) x)
    (hW : derivativeDeterminant h x ≠ 0)
    (hMeas : Measurable (fun z : J => evaluationDeterminant h z.val))
    (hPos : ∀ z : J, 0 < evaluationDeterminant h z.val)
    (v : ℕ → J) (hv : Tendsto (fun j => (v j).val) atTop (coalescingStarts (N+1) x))
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, ∀ᶠ j in atTop,
      ∀ S ⊆ confluentAnchorEvent (Ioo l u), MeasurableSet S →
        (μ).withDensity (fun y => gaussianDysonLampertiDensity a c t (v j).val y.val) S ≤
          (μ).withDensity (strictDoobDeterminantDensity d h rate t (v j)) S + δ := by
  let φ := scalarLampertiPrimitive a c
  let e := (min δ 1).toReal / 8
  have hMinTop : min δ 1 ≠ ∞ := ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top)
  have hMinPos : 0 < min δ 1 := lt_min hδ zero_lt_one
  have he : 0 < e := div_pos (ENNReal.toReal_pos hMinPos.ne' hMinTop) (by norm_num)
  have he₁ : e ≤ 1 := by
    have hm := (ENNReal.toReal_le_toReal hMinTop ENNReal.one_ne_top).mpr (min_le_right δ 1)
    rw [ENNReal.toReal_one] at hm
    dsimp [e]
    linarith
  have heδ : ENNReal.ofReal (4*e) ≤ δ := by
    calc
      _ ≤ ENNReal.ofReal (min δ 1).toReal := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [e]
        linarith [ENNReal.toReal_nonneg (a := min δ 1)]
      _ = min δ 1 := ENNReal.ofReal_toReal hMinTop
      _ ≤ _ := min_le_left _ _
  have hlu : l ≤ u := (hx.1.trans hx.2).le
  have hxI : x ∈ I := hseg (Ioo_subset_Icc_self hx)
  obtain ⟨β,L,M,hβ,hM,hβeq⟩ := R.exists_bounded_lipschitz_lamperti_drift hb hdual hc hlu hseg
  obtain ⟨d₀,hd₀,_,hRatio⟩ := R.exists_lampertiDeterminantWeight_ratio_near_source hc hxI hh hW he
  obtain ⟨r,hr,T₁,hT₁,hTube,hNear,hLike⟩ :=
    exists_lampertiTube_short_likelihood_near_one R hc hx hseg (N+1) L M hd₀ he
  let θ := ENNReal.ofReal (1-e)
  have hθ : θ < 1 := by
    change ENNReal.ofReal _ < _
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  obtain ⟨d₁,hd₁,T₂,hT₂,hRef⟩ := exists_canonicalBrownianDysonTubeTerminalMeasure_comparison N (φ x) hr hθ
  have hTpos : ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, 0 < t := self_mem_nhdsWithin
  have hTcap : ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, t < min 1 (min T₁ T₂) :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min zero_lt_one (lt_min hT₁ hT₂)))
  have hTimeWeight : ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, 1-e ≤ Real.exp (-rate * (t : ℝ)) := by
    have hf : Continuous (fun t : ℝ≥0 => Real.exp (-rate * (t : ℝ))) := by fun_prop
    have hf' : Tendsto (fun t : ℝ≥0 => Real.exp (-rate * (t : ℝ))) (𝓝[Ioi 0] 0) (𝓝 1) := by
      simpa using (hf.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact (hf'.eventually (lt_mem_nhds (by linarith : 1-e < (1 : ℝ)))).mono fun _ ht => ht.le
  have hv' : Tendsto (fun j => (v j).val) atTop (𝓝 (fun _ => x)) :=
    hv.mono_right nhdsWithin_le_nhds
  have hvChart : ∀ᶠ j in atTop, ∀ i, (v j).val i ∈ Ioo l u :=
    eventually_all.mpr fun i => (((continuous_apply i).tendsto _).comp hv').eventually (isOpen_Ioo.mem_nhds hx)
  have hvNear : ∀ᶠ j in atTop, ∀ i, dist ((v j).val i) x < d₀ :=
    eventually_all.mpr fun i => (((continuous_apply i).tendsto _).comp hv').eventually (Metric.ball_mem_nhds x hd₀)
  have hvChartNear : ∀ᶠ j in atTop, ∀ i, |(lampertiChamber R hc (v j)).val i - φ x| ≤ d₁ := by
    have hvφ := (tendsto_lampertiChamber_coalescingStarts R hc hxI v hv').mono_right
      (nhdsWithin_le_nhds : coalescingStarts (N+1) (φ x) ≤ 𝓝 (fun _ => φ x))
    apply eventually_all.mpr
    intro i
    refine ((((continuous_apply i).tendsto _).comp hvφ).eventually (Metric.ball_mem_nhds (φ x) hd₁)).mono ?_
    intro j hj
    simpa only [Real.dist_eq] using
      (show dist ((lampertiChamber R hc (v j)).val i) (φ x) < d₁ from hj).le
  filter_upwards [hTpos,hTcap,hTimeWeight] with t ht htCap htWeight
  filter_upwards [hvChart,hvNear,hvChartNear] with j hjChart hjNear hjChartNear
  intro S hSubset hS
  let W := lampertiCoordinates a c '' ((Subtype.val : J → Fin (N+1) → ℝ) '' S)
  let K := canonicalBrownianDysonTubeTerminalMeasure (lampertiChamber R hc (v j)) (φ x) r t
  let Q := (gaussianDyson (N+1) t (lampertiChamber R hc (v j))).map Subtype.val
  have hSChart : ∀ y ∈ S, ∀ i, (y : J).val i ∈ Ioo l u := fun y hy => hSubset hy
  have hWm : MeasurableSet W := measurableSet_lampertiCoordinates_image R hc
    ((MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber R.isOpen (N+1)).measurableSet).measurableSet_image.mpr hS)
    (Subtype.coe_image_subset _ _)
  have ht₁ : t ≤ T₁ := htCap.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht₂ : t ≤ T₂ := htCap.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hK : K W ≤ 1 := by
    refine (measure_mono (subset_univ W)).trans ?_
    rw [show K univ = _ from canonicalBrownianDysonTubeTerminalMeasure_univ _ _ _ _]
    let : IsProbabilityMeasure (canonicalBrownianDysonTerminalReference (lampertiChamber R hc (v j)) t) :=
      (canonicalBrownianDysonTerminalReference_properties _ _).1
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  have hDef : Q W ≤ K W + (1-θ) := (hRef _ hjChartNear t ht₂).2 W hWm
  have hResidual (y : J) (hy : y ∈ S) (hyTube : lampertiCoordinates a c y.val ∈ Metric.ball (fun _ => φ x) r) :
      (1-e)^2 ≤ Real.exp (-rate * t) *
        (lampertiDeterminantWeight h φ y.val / lampertiDeterminantWeight h φ (v j).val) := by
    have hY (i : Fin (N+1)) : dist (y.val i) x < d₀ := by
      apply hNear (y.val i) (hSChart _ hy i)
      have hi := (dist_pi_lt_iff hr).mp hyTube i
      change dist (φ (y.val i)) (φ x) < r at hi
      rw [Real.dist_eq,abs_lt] at hi
      exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
    have hRatio' := (hRatio (v j).val y.val (v j).property.1 y.property.1 hjNear hY).2.2.2.2
    have hRatioLow : 1-e ≤ lampertiDeterminantWeight h φ y.val /
        lampertiDeterminantWeight h φ (v j).val := by
      have := (abs_lt.mp hRatio').1
      linarith
    rw [pow_two]
    exact mul_le_mul htWeight hRatioLow (by linarith) (Real.exp_pos _).le
  have hTubeDom := compactLamperti_Doob_dominates_DysonTube F R hNull hc hk hlu hseg hβ hM hβeq
    (v j) hjChart ht (htCap.trans_le (min_le_left _ _)) d
      (fun i => hdMeas t ht _ ((v j).property.2 i)) (hdDom t ht (v j))
    h rate hMeas hPos hS hSChart hr (sq_nonneg (1-e)) hTube hResidual
  have hScaled : ENNReal.ofReal ((1-e)^3) * K W ≤
      (μ).withDensity (strictDoobDeterminantDensity d h rate t (v j)) S := by
    refine (mul_le_mul' ?_ (le_refl (K W))).trans hTubeDom
    rw [← ENNReal.ofReal_mul (sq_nonneg (1-e))]
    apply ENNReal.ofReal_le_ofReal
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (hLike t ht₁) (sq_nonneg _)
  rw [gaussianDysonLampertiDensity_apply_ambient R hc ⟨t,ht⟩ (v j) hS]
  exact (le_add_of_scaled_tube he.le he₁ hK hDef hScaled).trans (add_le_add le_rfl heδ)

/-- The Appendix 6.2 confluent determinant is a probability entrance at
every positive time. It concentrates weakly at the common interior start.
Only the local order-`n-1` source jets printed in the appendix are used. -/
theorem confluentDoob_entranceLaw_of_LampertiComparison
    {Cb Cd : ℝ≥0} (hb : LipschitzOnWith Cb b I) (hdual : LipschitzOnWith Cd (fun z => deriv a z - b z) I)
    {x : ℝ} (hx : x ∈ I)
    (d : ℝ≥0 → ℝ → ℝ → ℝ)
    (hdMeas : ∀ t > 0, ∀ z ∈ I, Measurable (d t z))
    (hdDom : ∀ t > 0, ∀ z : J, actualLifetimeRegularKMMeasure F R hNull hc hk t z.val ≤
      ambientStrictDeterminantMeasure (d t) z.val)
    (h : Fin (N+1) → ℝ → ℝ) (rate : ℝ)
    (hh : ∀ j, ContDiffAt ℝ ((N+1)-1 : ℕ) (h j) x)
    (hW : derivativeDeterminant h x ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((N+1)-1 : ℕ) (fun z => d t z y) x)
    (hMeas : Measurable (fun z : J => evaluationDeterminant h z.val))
    (hPos : ∀ z : J, 0 < evaluationDeterminant h z.val)
    (hg : ∀ t, Measurable (uncurry (strictDoobDeterminantDensity (I := I) d h rate t))) :
    letI : SigmaFinite μ := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
    let G := fun t => densityKernel μ (strictDoobDeterminantDensity (I := I) d h rate t)
    let ν := confluentDoobDeterminantMeasure μ d h rate x
    (∀ t > 0, IsMarkovKernel (G t)) →
    (∀ s t, 0 < s → 0 < t → G t ∘ₖ G s = G (s+t)) →
    ∃ hν : ∀ t > 0, IsProbabilityMeasure (ν t), IsKernelEntranceLaw G ν ∧
      Tendsto (ambientConfluentEntranceProbability ν x hν) (𝓝[Ioi 0] 0)
        (𝓝 (diracProba (fun _ => x))) := by
  intro G ν hMarkov hCK
  let : SigmaFinite μ := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
  obtain ⟨hSub,_⟩ := confluentDoobDeterminant_subconsistent μ d h rate x R.isOpen hx
    hh hW hJet hg hMarkov hCK
  obtain ⟨z,hz⟩ := exists_interior_coalescing_sequence (N+1) R.isOpen hx
  let ref (j : ℕ) (t : ℝ≥0) (y : J) := gaussianDysonLampertiDensity a c t (z j).val y.val
  let entrance (t : ℝ≥0) (y : J) := gaussianEntranceLampertiDensity a c x t y.val
  have hRefM (j : ℕ) (t : ℝ≥0) : Measurable (ref j t) :=
    measurable_gaussianDysonLampertiDensity R hc t (z j)
  have hLim (t : ℝ≥0) (ht : 0 < t) (y : J) :
      Tendsto (fun j => ref j t y) atTop (𝓝 (entrance t y)) ∧ entrance t y ≠ ∞ :=
    ⟨tendsto_gaussianDysonLampertiDensity_coalescence R hc hx z
      (hz.mono_right nhdsWithin_le_nhds) ht y, gaussianEntranceLampertiDensity_ne_top a c x t y.val⟩
  have hLocal (l u : ℝ) (hxChart : x ∈ Ioo l u) (hseg : Icc l u ⊆ I) :
      Tendsto (fun t => ν t (confluentAnchorEvent (Ioo l u))) (𝓝[Ioi 0] 0) (𝓝 1) := by
    let A : Set J := confluentAnchorEvent (Ioo l u)
    have hA : MeasurableSet A := measurableSet_confluentAnchorEvent measurableSet_Ioo
    have hRef : Tendsto (fun t : ℝ≥0 => (μ).withDensity (entrance t) A) (𝓝[Ioi 0] 0) (𝓝 1) :=
      tendsto_gaussianEntranceLampertiDensity_event_mass R hc hA hxChart.1 hxChart.2 hseg
        (fun _ hy => hy)
    have hPosT : ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, 0 < t := self_mem_nhdsWithin
    exact tendsto_confluentDoobDeterminant_event_mass_of_comparison_tolerance μ d h rate x
      hh hW hJet hg hMarkov hSub z hz hA ref entrance hRefM
      (hPosT.mono fun t ht => ae_of_all _ (hLim t ht))
      (eventually_strictDoob_dominates_gaussianLamperti F R hNull hc hk hb hdual hxChart hseg
        d hdMeas hdDom h rate hh hW hMeas hPos z hz) hRef
  have hProd (U : Set ℝ) (hU : IsOpen U) (hxU : x ∈ U) (hUI : U ⊆ I) :
      Tendsto (fun t => ν t (confluentAnchorEvent U)) (𝓝[Ioi 0] 0) (𝓝 1) := by
    obtain ⟨l,u,hlx,hxu,hseg⟩ := scalar_open_interval_margin hU hxU
    have hSubEvent : (confluentAnchorEvent (Ioo l u) : Set J) ⊆ confluentAnchorEvent U :=
      fun y hy i => hseg (Ioo_subset_Icc_self (hy i))
    have hPosT : ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, 0 < t := self_mem_nhdsWithin
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hLocal l u ⟨hlx,hxu⟩ (hseg.trans hUI))
      tendsto_const_nhds (Eventually.of_forall fun _ => measure_mono hSubEvent)
      (hPosT.mono fun t ht => (measure_mono (subset_univ _)).trans (hSub t ht))
  have hMass : Tendsto (fun t => ν t univ) (𝓝[Ioi 0] 0) (𝓝 1) := by
    have he : (confluentAnchorEvent I : Set J) = univ :=
      eq_univ_of_forall fun y => y.property.2
    simpa only [he] using hProd I R.isOpen hx subset_rfl
  obtain ⟨hν,hCons⟩ := confluentDoobDeterminant_entranceLaw_of_mass_at_zero μ d h rate x
    R.isOpen hx hh hW hJet hg hMarkov hCK hMass
  exact ⟨hν,hCons,tendsto_ambientConfluentEntranceProbability_of_anchor_mass ν x hν
    (tendsto_ambient_confluent_anchor_mass_of_product_neighborhoods R.isOpen hx ν hSub hProd)⟩

/-- Every positive rank of the actual interior-lifetime source admits the
literal normalized confluent determinant under the printed local source
jets and the strict Doob transition assumptions. -/
theorem lifetimeConfluentDoob_entranceLaw_all_ranks
    {Cb Cd : ℝ≥0} (hb : LipschitzOnWith Cb b I) (hdual : LipschitzOnWith Cd (fun z => deriv a z - b z) I)
    {x : ℝ} (hx : x ∈ I) (h : Fin (N+1) → ℝ → ℝ) (rate : ℝ)
    (hh : ∀ j, ContDiffAt ℝ ((N+1)-1 : ℕ) (h j) x)
    (hW : derivativeDeterminant h x ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((N+1)-1 : ℕ)
      (fun z => actualLifetimeRegularDensity F R hNull hc hk t z y) x)
    (hMeas : Measurable (fun z : J => evaluationDeterminant h z.val))
    (hPos : ∀ z : J, 0 < evaluationDeterminant h z.val)
    (hg : ∀ t, Measurable (uncurry (strictDoobDeterminantDensity (I := I)
      (actualLifetimeRegularDensity F R hNull hc hk) h rate t))) :
    let d := actualLifetimeRegularDensity F R hNull hc hk
    letI : SigmaFinite μ := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
    let G := fun t => densityKernel μ (strictDoobDeterminantDensity (I := I) d h rate t)
    let ν := confluentDoobDeterminantMeasure μ d h rate x
    (∀ t > 0, IsMarkovKernel (G t)) →
    (∀ s t, 0 < s → 0 < t → G t ∘ₖ G s = G (s+t)) →
    ∃ hν : ∀ t > 0, IsProbabilityMeasure (ν t), IsKernelEntranceLaw G ν ∧
      Tendsto (ambientConfluentEntranceProbability ν x hν) (𝓝[Ioi 0] 0)
        (𝓝 (diracProba (fun _ => x))) := by
  let d := actualLifetimeRegularDensity F R hNull hc hk
  have hd (t : ℝ≥0) (ht : 0 < t) (z : ℝ) (hz : z ∈ I) : Measurable (d t z) := by
    let zI : I := ⟨z,hz⟩
    let τ : ScalarPositiveTime := ⟨t,ht⟩
    exact (actualLifetimeRegularDensity_measurable F R hNull hc hk).comp
      (measurable_const.prodMk measurable_id : Measurable (fun y : ℝ => ((zI,τ),y)))
  exact confluentDoob_entranceLaw_of_LampertiComparison F R hNull hc hk hb hdual hx d hd
    (fun _ _ _ => le_rfl) h rate hh hW hJet hMeas hPos hg

end InterlacingDiffusions.Stochastic.ScalarStartLaw
