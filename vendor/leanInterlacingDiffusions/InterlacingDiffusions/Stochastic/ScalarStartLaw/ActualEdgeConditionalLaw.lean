module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeConditionalTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeTransitionKernel
public import InterlacingDiffusions.Kernel.SmoothProductBoxIdentification
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Determinant transition measures on each event of the earlier filtration. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators ContDiff
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open Analysis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B₀ : ℝ≥0 → Ω → ℝ} {hB₀ : IsBrownianReal B₀ P}
  {ℱ : Filtration ℝ≥0 mΩ} {hB₀a : StronglyAdapted ℱ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B₀ t sample - B₀ s sample) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  (d : Fin (n+1) → ℝ → ℝ)
  (families : ∀ i, LifetimeScalarKernelFamily a (d i) E hB₀ ℱ hB₀a hind₀)
  (dual : ∀ i : Fin n,
    LifetimeScalarKernelFamily a (fun z => deriv a z - d i.succ z) E hB₀ ℱ hB₀a hind₀)
  (regular : ∀ i, ScalarDiffusionRegularOn a (d i) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)
  (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
  (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
  (hb : ∀ i, ∀ z ∈ I, d i z = b₁ i*z+b₀ i)
  (hAdj : ∀ i : Fin n, d i.castSucc = fun z => deriv a z + d i.succ z)
  (v : I)
  (hL : ∀ i : Fin n, scalarFellerLowerSigma a (d i.succ) I anchor scale v.val = ⊤)
  (hU : ∀ i : Fin n, scalarFellerUpperSigma a (d i.succ) I anchor scale v.val = ⊤)

local notation "p" => actualEdgeRankDensity d families regular hNull hanchor hscale
local notation "E₁" => fun upper (i : Fin (n+1)) => edgeScalarEntryBySide upper I (p i)

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
set_option maxHeartbeats 1200000 in
/-- The literal determinant gives the law on every earlier-filtration event.
The fixed-time positive and mass-one rows are supplied for weak initial states. -/
theorem actualEdgeDeterminant_earlier_event_of_prefix_of_compactStart (side : Bool)
    (B : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun sample => B i t sample-B i s sample) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun sample => B i t sample - B i s sample) (fun sample => B j t sample - B j s sample) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun sample =>
        (B i t sample - B i s sample,B j t sample - B j s sample)) inferInstance) (ℱ s) P)
    {lower upper : Fin (n+1) → Ω → C(ℝ≥0, ℝ)}
    (T : ℝ≥0)
    (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun x => Real.sqrt (2*a x)) (d i) (lower i) (upper i) (fun _ => T))
    (startSet : Set ℝ) (hCompact : IsCompact startSet) (hInside : startSet ⊆ I)
    (hStart : ∀ᵐ sample ∂P, ∀ i, (S i).path 0 sample ∈ startSet)
    (hLive : ∀ᵐ sample ∂P, ∀ r ≤ T, ∀ i, (S i).path r sample ∈ I)
    (hcontact : ∀ᵐ sample ∂P, ∀ r ≤ T, ∀ i,
      (S i).path r sample = lower i sample r ∨ (S i).path r sample = upper i sample r →
      ∃ j : Fin n, i = j.succ ∧ (S i).path r sample = (S j.castSucc).path r sample)
    (bound : Ω → ℝ) (hbound : Integrable bound P)
    (hMoment : ∀ᵐ sample ∂P, ∀ r ≤ T,
      (∏ i, edgeEvenMomentTest n ((S i).path r sample)) ≤ bound sample)
    (s : ℝ≥0) (hs : s < T) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀)
    (hEarlier : ∀ᵐ sample ∂P, (fun i => (S i).path s sample) ∈ edgeWeakInterior side I)
    (hObs : ∀ᵐ sample ∂P, (fun i => (S i).path T sample) ∈ edgeStrictInterior side I)
    (hNonneg : ∀ w ∈ edgeWeakInterior side I, ∀ y ∈ edgeStrictInterior side I,
      0 ≤ edgeDeterminant (E₁ side) ((T : ℝ) - s) w y)
    (hMass : ∀ w ∈ edgeWeakInterior side I,
      actualEdgeTransitionKernel d families regular hNull hanchor hscale side ((T : ℝ) - s) w univ = 1) :
    let G := actualEdgeTransitionKernel d families regular hNull hanchor hscale side ((T : ℝ) - s)
    let X (r : ℝ≥0) (sample : Ω) (i : Fin (n+1)) := (S i).path r sample
    (P.restrict A₀).map (X T) = G ∘ₘ (P.restrict A₀).map (X s) := by
  classical
  let U := edgeStrictInterior (n := n+1) side I
  let z := (T : ℝ) - s
  have hz : 0 < z := sub_pos.mpr (NNReal.coe_lt_coe.mpr hs)
  let G := actualEdgeTransitionKernel d families regular hNull hanchor hscale side z
  let X (r : ℝ≥0) (sample : Ω) (i : Fin (n+1)) := (S i).path r sample
  have hXm (r : ℝ≥0) : Measurable (X r) :=
    Measurable.of_eval fun i => ((S i).adapted r).measurable.mono (ℱ.le r) le_rfl
  let μ := (P.restrict A₀).map (X T)
  let ν := (P.restrict A₀).map (X s)
  letI : IsFiniteKernel G := ⟨⟨1,ENNReal.one_lt_top,fun w => by
    by_cases hw : w ∈ edgeWeakInterior side I
    · exact (hMass w hw).le
    · rw [show G w = 0 from actualEdgeTransitionKernel_apply_outside d families dual regular hNull
        hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side hz w hw]
      simp⟩⟩
  have hUopen : IsOpen U := isOpen_edgeStrictInterior side (regular 0).isOpen
  have hμ : ∀ᵐ y ∂μ, y ∈ U := (ae_map_iff (hXm T).aemeasurable hUopen.measurableSet).2 (ae_restrict_of_ae hObs)
  have hν : ∀ᵐ y ∂(G ∘ₘ ν), y ∈ U := by
    apply Measure.ae_comp_of_ae_ae hUopen.measurableSet
    apply Eventually.of_forall
    intro w
    by_cases hw : w ∈ edgeWeakInterior side I
    · rw [show G w = _ from actualEdgeTransitionKernel_apply d families dual regular hNull hanchor
        hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side hz w hw]
      exact (ae_restrict_mem hUopen.measurableSet).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    · rw [show G w = 0 from actualEdgeTransitionKernel_apply_outside d families dual regular hNull hanchor
        hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side hz w hw]
      simp
  apply measure_eq_of_smooth_products_inside_open_infty μ (G ∘ₘ ν) hUopen hμ hν
  intro l u hlu hBox f hf hSupp
  obtain ⟨l',u',hl',hu',hBox'⟩ :=
    exists_padded_closedBox_subset_open hUopen (fun j => (hlu j).le) hBox
  have hle (j : Fin (n+1)) : l' j ≤ u' j := ((hl' j).trans ((hlu j).trans (hu' j))).le
  have hSupp' (j : Fin (n+1)) : tsupport (f j) ⊆ Ioo (l' j) (u' j) :=
    (hSupp j).trans fun _ hy => ⟨(hl' j).trans_le hy.1,hy.2.trans_lt (hu' j)⟩
  have hCoord (j : Fin (n+1)) : Icc (l' j) (u' j) ⊆ I := by
    intro r hr
    let y := Function.update l' j r
    have hy : y ∈ Icc l' u' := by
      refine ⟨fun i => ?_,fun i => ?_⟩
      · by_cases he : i = j
        · subst i; simpa [y] using hr.1
        · simp [y,Function.update_of_ne he]
      · by_cases he : i = j
        · subst i; simpa [y] using hr.2
        · simpa [y,Function.update_of_ne he] using hle i
    simpa [y] using (hBox' hy).1 j
  have hSet : (univ.pi (fun j => Icc (l' j) (u' j)) : Set (Fin (n+1) → ℝ)) = Icc l' u' :=
    Set.pi_univ_Icc _ _
  have hTrace : ∀ᵐ sample ∂P,
      Tendsto (fun ε : ℝ≥0 => ∫ y in univ.pi (fun j => Icc (l' j) (u' j)),
        (∏ j, f j (y j)) * edgeDeterminant (E₁ side) ε (X T sample) y)
        (𝓝[Ioi 0] 0) (𝓝 (∏ j, f j (X T sample j))) := by
    filter_upwards [hObs] with sample hw
    rw [hSet]
    exact tendsto_actualEdgeDeterminant_productTest_trace d families regular hNull hanchor hscale
      a₂ a₁ a₀ b₁ b₀ ha hb side (X T sample) hw l' u' hle hBox' f (fun j => (hf j).continuous)
      (fun j => (hSupp' j).trans Ioo_subset_Icc_self)
  obtain ⟨_,hId⟩ := actualEdgeDeterminant_productTest_setIntegral_transition_of_compactStart d families dual regular
    hNull hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side B hB hBa hind hcross hjoint T S startSet
    hCompact hInside hStart hLive hcontact bound hbound hMoment s hs A₀ hA₀ l' u' hle hCoord f hf hSupp' hTrace
  let w (y : Fin (n+1) → ℝ) := ∏ j, f j (y j)
  have hw : Continuous w := continuous_finsetProd _ fun j _ => (hf j).continuous.comp (continuous_apply j)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc l' u') hw.continuousOn
  have hInt : Integrable w (G ∘ₘ ν) := by
    apply Integrable.of_bound hw.aestronglyMeasurable (max 0 M)
    apply Eventually.of_forall
    intro y
    by_cases hy : y ∈ Icc l' u'
    · exact (hM y hy).trans (le_max_right _ _)
    · rw [show w y = 0 from edgeProductTest_eq_zero_off_box l' u' f
          (fun j => (hSupp' j).trans Ioo_subset_Icc_self) hy,norm_zero]
      exact le_max_left _ _
  have hComp : (∫ y, w y ∂(G ∘ₘ ν)) = ∫ u, ∫ y, w y ∂G u ∂ν := by
    rw [Measure.comp_eq_comp_const_apply] at hInt ⊢
    simpa only [Kernel.const_apply] using Kernel.integral_comp hInt
  have hRow (r : Fin (n+1) → ℝ) (hr : r ∈ edgeWeakInterior side I) :
      (∫ y, w y ∂G r) = ∫ y in Icc l' u', w y * edgeDeterminant (E₁ side) z r y :=
    integral_actualEdgeTransitionKernel_productTest d families dual regular hNull hanchor hscale
      a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side hz r hr (hNonneg r hr) l' u' hBox' f
      (fun j => (hSupp' j).trans Ioo_subset_Icc_self)
  change (∫ y, w y ∂μ) = ∫ y, w y ∂(G ∘ₘ ν)
  rw [integral_map (hXm T).aemeasurable hw.aestronglyMeasurable,hComp,
    integral_map (hXm s).aemeasurable (hw.stronglyMeasurable.integral_kernel (κ := G)).aestronglyMeasurable]
  rw [hSet] at hId
  refine hId.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (s := A₀) hEarlier] with sample hr
  exact (hRow (X s sample) hr).symm

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
set_option maxHeartbeats 1200000 in
/-- The deterministic-start instance of the compact-start result. -/
theorem actualEdgeDeterminant_earlier_event_of_prefix (side : Bool)
    (B : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun sample => B i t sample-B i s sample) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun sample => B i t sample - B i s sample) (fun sample => B j t sample - B j s sample) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun sample =>
        (B i t sample - B i s sample,B j t sample - B j s sample)) inferInstance) (ℱ s) P)
    {lower upper : Fin (n+1) → Ω → C(ℝ≥0, ℝ)}
    (T : ℝ≥0)
    (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun x => Real.sqrt (2*a x)) (d i) (lower i) (upper i) (fun _ => T))
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ I)
    (hStart : ∀ᵐ sample ∂P, ∀ i, (S i).path 0 sample = x i)
    (hLive : ∀ᵐ sample ∂P, ∀ r ≤ T, ∀ i, (S i).path r sample ∈ I)
    (hcontact : ∀ᵐ sample ∂P, ∀ r ≤ T, ∀ i,
      (S i).path r sample = lower i sample r ∨ (S i).path r sample = upper i sample r →
      ∃ j : Fin n, i = j.succ ∧ (S i).path r sample = (S j.castSucc).path r sample)
    (bound : Ω → ℝ) (hbound : Integrable bound P)
    (hMoment : ∀ᵐ sample ∂P, ∀ r ≤ T,
      (∏ i, edgeEvenMomentTest n ((S i).path r sample)) ≤ bound sample)
    (s : ℝ≥0) (hs : s < T) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀)
    (hEarlier : ∀ᵐ sample ∂P, (fun i => (S i).path s sample) ∈ edgeWeakInterior side I)
    (hObs : ∀ᵐ sample ∂P, (fun i => (S i).path T sample) ∈ edgeStrictInterior side I)
    (hNonneg : ∀ w ∈ edgeWeakInterior side I, ∀ y ∈ edgeStrictInterior side I,
      0 ≤ edgeDeterminant (E₁ side) ((T : ℝ) - s) w y)
    (hMass : ∀ w ∈ edgeWeakInterior side I,
      actualEdgeTransitionKernel d families regular hNull hanchor hscale side ((T : ℝ) - s) w univ = 1) :
    let G := actualEdgeTransitionKernel d families regular hNull hanchor hscale side ((T : ℝ) - s)
    let X (r : ℝ≥0) (sample : Ω) (i : Fin (n+1)) := (S i).path r sample
    (P.restrict A₀).map (X T) = G ∘ₘ (P.restrict A₀).map (X s) := by
  exact actualEdgeDeterminant_earlier_event_of_prefix_of_compactStart d families dual regular hNull hanchor hscale
    a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side B hB hBa hind hcross hjoint T S
    (range x) (finite_range x).isCompact (range_subset_iff.mpr hx)
    (hStart.mono fun _ h i => ⟨i,(h i).symm⟩)
    hLive hcontact bound hbound hMoment s hs A₀ hA₀ hEarlier hObs hNonneg hMass

end InterlacingDiffusions.Stochastic.ScalarStartLaw
