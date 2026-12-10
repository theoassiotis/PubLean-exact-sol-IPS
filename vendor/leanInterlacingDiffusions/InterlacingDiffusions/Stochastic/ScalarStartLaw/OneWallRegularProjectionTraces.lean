module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularTerminalTraces
public import InterlacingDiffusions.Stochastic.FellerOneWallNonarrival

/-! Endpoint inputs for the one-regular-wall terminal projections. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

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
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (q₀ : I)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
    else scalarFellerLowerSigma a b I c k q₀ = ⊤)

local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat

include R D hc hk q₀ hSigma in
/-- With the opposite endpoint inaccessible, the positive-time primal law
lies between the endpoints almost surely, including for a start at the
reflecting wall. This combines nonarrival and fixed-time atomlessness. -/
theorem absorbedLaw_ae_between_endpoints_of_oppositeSigma
    (x : ↑(insert wall I : Set ℝ)) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ z ∂((F.actual x).absorbedLaw t),
      z ∈ Ioo (scalarAbsorbingLower I) (scalarAbsorbingUpper I) := by
  let X := F.actual x
  let μ := X.absorbedLaw t
  have hm : Measurable (X.absorbedPath t) :=
    X.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  have hActual : ∀ᵐ ω ∂P, X.absorbedPath t ω = (wall : EReal) ∨
      X.absorbedPath t ω ∈ Ioo (scalarAbsorbingLower I) (scalarAbsorbingUpper I) := by
    filter_upwards [X.lifetime_eq_top_ae_of_opposite_fellerSigma_eq_top R D hc hk
      q₀.property hSigma,X.path_mem_before_lifetime] with ω hLife hState
    have ht' : (t : WithTop ℝ≥0) < X.lifetime ω := hLife ▸ WithTop.coe_lt_top _
    rw [ScalarOneWallFamily.absorbedPath,ite_eq_left ht']
    rcases mem_insert_iff.mp (hState t ht') with h | h
    · exact Or.inl (congrArg (fun u : ℝ => (u : EReal)) h)
    · exact Or.inr ⟨scalarAbsorbingLower_lt_coe R.isOpen h,coe_lt_scalarAbsorbingUpper R.isOpen h⟩
  have hPhys : ∀ᵐ z ∂μ, z ∈ ({(wall : EReal)} : Set EReal) ∪
      Ioo (scalarAbsorbingLower I) (scalarAbsorbingUpper I) :=
    (ae_map_iff hm.aemeasurable ((measurableSet_singleton _).union measurableSet_Ioo)).2 hActual
  have hw : ∀ᵐ z ∂μ, z ∉ ({(wall : EReal)} : Set EReal) := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using
      X.absorbedLaw_singleton_of_mem R D ht (mem_insert wall I)
  filter_upwards [hPhys,hw] with z hz hn
  exact hz.resolve_left hn

include R D hc hk q₀ hSigma in
/-- The literal full primal CDF has the terminal cutoff values required
by the unequal-size fibre calculation in either wall orientation. -/
theorem absorbedRealCDF_both_cutoffs_tendsto_of_oppositeSigma
    (x : ↑(insert wall I : Set ℝ)) {t : ℝ≥0} (ht : 0 < t)
    {d : ℝ} (J : ScalarInteriorExhaustion I d) :
    Tendsto (fun n => F.absorbedRealCDF t x.val (J.lower n)) atTop (𝓝 0) ∧
    Tendsto (fun n => F.absorbedRealCDF t x.val (J.upper n)) atTop (𝓝 1) := by
  let X := F.actual x
  let μ := X.absorbedLaw t
  have hm : Measurable (X.absorbedPath t) :=
    X.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hPhys := F.absorbedLaw_ae_between_endpoints_of_oppositeSigma R D hc hk q₀ hSigma x ht
  have hLo : μ (Iic (scalarAbsorbingLower I)) = 0 := by
    have h : ∀ᵐ z ∂μ, z ∉ Iic (scalarAbsorbingLower I) :=
      hPhys.mono (fun _ hz h => (not_le_of_gt hz.1) h)
    simpa only [not_not, ofPred_mem_eq] using ae_iff.mp h
  have hHi : μ (Ici (scalarAbsorbingUpper I)) = 0 := by
    have h : ∀ᵐ z ∂μ, z ∉ Ici (scalarAbsorbingUpper I) :=
      hPhys.mono (fun _ hz h => (not_lt_of_ge h) hz.2)
    simpa only [not_not, ofPred_mem_eq] using ae_iff.mp h
  have hL0 : μ.real (Iic (scalarAbsorbingLower I)) = 0 := by
    rw [measureReal_def,hLo,ENNReal.toReal_zero]
  have hU1 : μ.real (Iio (scalarAbsorbingUpper I)) = 1 := by
    rw [← compl_Ici,measureReal_compl measurableSet_Ici,probReal_univ,measureReal_def,hHi,
      ENNReal.toReal_zero,sub_zero]
  have hL := cdfMeasureReal_lower_cutoff_tendsto J μ
  have hU := cdfMeasureReal_upper_cutoff_tendsto J R.isOpen μ
  rw [hL0] at hL
  rw [hU1] at hU
  exact ⟨hL.congr (fun n => (F.absorbedRealCDF_apply x.property t (J.lower n)).symm),
    hU.congr (fun n => (F.absorbedRealCDF_apply x.property t (J.upper n)).symm)⟩

include W D q₀ hSigma in
/-- At both terminal cutoffs the actual killed dual density tends to zero.
The regular side uses dual absorption. The opposite side uses the primal
Feller nonarrival condition and the exchange of Feller tests under duality. -/
theorem actualDualDensity_both_cutoffs_tendsto_of_oppositeSigma
    (y : I) {t : ℝ≥0} (ht : 0 < t) {d : ℝ} (J : ScalarInteriorExhaustion I d) :
    Tendsto (fun n => phat t (J.lower n) y.val) atTop (𝓝 0) ∧
    Tendsto (fun n => phat t (J.upper n) y.val) atTop (𝓝 0) := by
  have hRegular := actualDualDensity_wall_cutoff_tendsto_zero (W := W) G R D hNull hc hk q₀ y ht J
  cases isLower
  · exact ⟨G.actualDualDensity_lowerExhaustion_tendsto_zero_of_primalSigma R hNull hc hk
      q₀ y hSigma ht J,hRegular⟩
  · exact ⟨hRegular,G.actualDualDensity_upperExhaustion_tendsto_zero_of_primalSigma R hNull hc hk
      q₀ y hSigma ht J⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
