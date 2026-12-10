module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgePolynomialAction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CumulativeBackwardJets
public import InterlacingDiffusions.Analysis.C12Integral

/-! The classical backward equation for polynomial terminal actions follows
from their weak time-average equation as soon as the two spatial jets are
jointly continuous. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem continuousOn_spaceTimeAverage
    {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (uncurry u) (Ioi (0 : ℝ) ×ˢ I))
    {s t : ℝ} (hs : 0 < s) :
    ContinuousOn (fun x => ∫ r in Ioc s t, u r x) I := by
  let K := Icc s t
  let J := Ioc s t
  let μ := (volume.restrict J).comap (Subtype.val : K → ℝ)
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let : IsFiniteMeasure μ := by
    constructor
    rw [Measure.comap_apply _ Subtype.coe_injective
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_coe_subtype]
    exact (measure_mono (subset_univ _)).trans_lt (by
      rw [Measure.restrict_apply_univ]
      exact measure_Ioc_lt_top)
  have hCont : ContinuousOn (fun p : ℝ × K => u p.2 p.1) (I ×ˢ univ) :=
    hu.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst).continuousOn
      (fun p hp => ⟨hs.trans_le p.2.prop.1,hp.1⟩)
  have hInt (x : ℝ) : (∫ r : K, u r x ∂μ) = ∫ r in J, u r x := by
    rw [integral_subtype_comap measurableSet_Icc (fun r => u r x),
      Measure.restrict_restrict measurableSet_Icc, inter_eq_right.mpr Ioc_subset_Icc_self]
  simpa only [hInt] using Analysis.CompactParametricIntegral.continuousOn_integral
    (f := fun x (r : K) => u r x) μ hCont

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I)
    {A B₀ : ℝ} (hA : 0 ≤ A) (hB₀ : 0 ≤ B₀)
    (ha : ∀ z ∈ I, a z ≤ A*(1+z^2)) (hb : ∀ z ∈ I, |b z| ≤ B₀*(1+|z|))

include hA hB₀ ha hb in
set_option maxHeartbeats 800000 in
theorem LifetimeScalarKernelFamily.exists_edgeScalarAction_backward_jets
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    {g : ℝ → ℝ} (hg : Measurable g) (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ z, ‖g z‖ ≤ C * edgeEvenMomentTest d z)
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : ContinuousOn (uncurry u₁) (Ioi (0 : ℝ) ×ˢ I))
    (hu₂ : ContinuousOn (uncurry u₂) (Ioi (0 : ℝ) ×ˢ I))
    (hd₁ : ∀ t > 0, ∀ x ∈ I, HasDerivAt (F.edgeScalarAction R g t) (u₁ t x) x)
    (hd₂ : ∀ t > 0, ∀ x ∈ I, HasDerivAt (u₁ t) (u₂ t x) x) :
    let u := F.edgeScalarAction R g
    ∃ J : Analysis.C12JetsOn (Ioi (0 : ℝ) ×ˢ I) u, ∀ t > 0, ∀ x ∈ I,
      J.space t x 1 = u₁ t x ∧ J.hessian t x 1 1 = u₂ t x ∧
      J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1 := by
  let u := F.edgeScalarAction R g
  have hu : ContinuousOn (uncurry u) (Ioi (0 : ℝ) ×ˢ I) :=
    F.continuousOn_edgeScalarAction R hA hB₀ ha hb hNull hg d hC hG
  have hAvg (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) (hst : s ≤ t) :
      EqOn (scalarDiffusionGenerator a b (fun x => ∫ r in s..t, u r x))
        (fun x => u t x-u s x) I := by
    have hSlice {r : ℝ} (hr : 0 < r) : ContinuousOn (u r) I := by
      let e (x : ℝ) := (r,x)
      have hMap : Continuous e := continuous_const.prodMk continuous_id
      have hMaps : MapsTo e I (Ioi (0 : ℝ) ×ˢ I) := fun _ hx => ⟨hr,hx⟩
      have hh := hu.comp hMap.continuousOn hMaps
      change ContinuousOn (u r) I at hh
      exact hh
    let v (x : ℝ) := ∫ r in Ioc s t, u r x
    let μ := scalarSpeedMeasure a b I c k
    have hv : ContinuousOn v I := continuousOn_spaceTimeAverage (u := u) (t := t) hu hs
    have hw : ContinuousOn (fun x => u t x-u s x) I := (hSlice ht).sub (hSlice hs)
    have hWeak (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I) :
        (∫ x, v x * scalarDiffusionGenerator a b f x ∂μ) = ∫ x, (u t x-u s x) * f x ∂μ := by
      have h := F.weak_generator_edgeScalarAction_timeAverage R hA hB₀ ha hb hNull hc hk
        hg d hC hG (Real.toNNReal_mono hst) f hf hK hKI
      simpa only [u,v,μ,Real.coe_toNNReal s hs.le,Real.coe_toNNReal t ht.le,mul_comm] using h
    have hPoisson := (contDiffOn_of_weak_scalarGenerator R hc hk hv hw hWeak).2
    simpa only [v,intervalIntegral.integral_of_le hst] using hPoisson
  obtain ⟨J,hJ⟩ := exists_cumulative_backward_jets_of_spatial_derivatives R isOpen_Ioi
    (ordConnected_Ioi (a := (0 : ℝ))) (phat := fun t x => -u₁ t x)
    (dphat := fun t x => -u₂ t x) hu hu₁.neg hu₂.neg
    (fun t ht x hx => by simpa only [neg_neg] using hd₁ t ht x hx)
    (fun t ht x hx => (hd₂ t ht x hx).neg) hAvg
  exact ⟨J,fun t ht x hx => by simpa only [neg_neg] using hJ t ht x hx⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
