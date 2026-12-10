module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeProductTrace

/-! The measure identified by the two actual Section 4 determinants for a
supplied reflected edge prefix satisfying the stated observation and moments. -/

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
set_option maxHeartbeats 1300000 in
/-- Both literal edge determinants give the positive-time law of a genuine
reflected edge prefix with an interior trajectory, strict observation,
and an integrable bound for the stated finite-horizon power. -/
theorem actualEdgeDeterminant_transition_measure_of_prefix (side : Bool)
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
    (hT : 0 < T)
    (hObs : ∀ᵐ sample ∂P, (fun i => (S i).path T sample) ∈ edgeStrictInterior side I) :
    let U := edgeStrictInterior (n := n+1) side I
    let q := fun y => edgeDeterminant (E₁ side) T x y
    (∀ y ∈ U, 0 ≤ q y) ∧
      Measure.map (fun sample i => (S i).path T sample) P =
        (volume.restrict U).withDensity fun y => ENNReal.ofReal (q y) := by
  classical
  let U := edgeStrictInterior (n := n+1) side I
  let X (sample : Ω) (i : Fin (n+1)) := (S i).path T sample
  let ν := Measure.map X P
  let q (y : Fin (n+1) → ℝ) := edgeDeterminant (E₁ side) T x y
  have hXm : Measurable X := Measurable.of_eval (fun i => ((S i).adapted T).measurable.mono (ℱ.le T) le_rfl)
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).mpr inferInstance
  have hUopen := isOpen_edgeStrictInterior side (regular 0).isOpen (n := n+1)
  have hObs' : ∀ᵐ y ∂ν, y ∈ U :=
    (ae_map_iff hXm.aemeasurable hUopen.measurableSet).mpr hObs
  have hq : ContinuousOn q U := by
    obtain ⟨J,_⟩ := exists_actualEdgeRank_backward_parametricJets d families dual regular hNull
      hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side
    let m (i j : Fin (n+1)) : ℤ := (i.val : ℤ) - j.val
    let H (z : Fin (n+1) → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
      Matrix.of (fun i j => E₁ side i (m i j) T (x i) (z j))
    have hH : ContinuousOn H U := by
      apply continuousOn_pi.mpr
      intro i
      apply continuousOn_pi.mpr
      intro j
      apply continuousOn_iff_continuous_domRestrict.mpr
      let e (z : U) : (ℝ × ℝ) × I := (((T:ℝ),x i),⟨z.val j,z.prop.1 j⟩)
      have he : Continuous e := continuous_const.prodMk
        (((continuous_apply j).comp continuous_subtype_val).subtype_mk (fun z => z.prop.1 j))
      have hMaps : MapsTo e univ ((Ioi (0 : ℝ) ×ˢ I) ×ˢ (univ : Set I)) :=
        fun _ _ => ⟨⟨NNReal.coe_pos.mpr hT,hx i⟩,mem_univ _⟩
      exact continuousOn_univ.mp ((J i j).continuous_value.comp he.continuousOn hMaps)
    exact continuous_id.matrix_det.comp_continuousOn hH
  apply measure_eq_withDensity_of_smooth_products_inside_open_infty ν volume hUopen hObs' q hq
  intro l u hlu hBox f hf hSupp
  obtain ⟨l',u',hl',hu',hBox'⟩ :=
    exists_padded_closedBox_subset_open hUopen (fun j => (hlu j).le) hBox
  have hle (j : Fin (n+1)) : l' j ≤ u' j := ((hl' j).trans ((hlu j).trans (hu' j))).le
  have hSupp' (j : Fin (n+1)) : tsupport (f j) ⊆ Ioo (l' j) (u' j) :=
    (hSupp j).trans fun _ hz => ⟨(hl' j).trans_le hz.1,hz.2.trans_lt (hu' j)⟩
  have hInc : Icc l u ⊆ Icc l' u' := Icc_subset_Icc (fun j => (hl' j).le) (fun j => (hu' j).le)
  have hCoord (j : Fin (n+1)) : Icc (l' j) (u' j) ⊆ I := by
    intro z hz
    let y := Function.update l' j z
    have hy : y ∈ Icc l' u' := by
      refine ⟨fun i => ?_,fun i => ?_⟩
      · by_cases he : i = j
        · subst i; simpa [y] using hz.1
        · simp [y,Function.update_of_ne he]
      · by_cases he : i = j
        · subst i; simpa [y] using hz.2
        · simpa [y,Function.update_of_ne he] using hle i
    simpa [y] using (hBox' hy).1 j
  have hSet : (univ.pi (fun j => Icc (l' j) (u' j)) : Set (Fin (n+1) → ℝ)) = Icc l' u' :=
    Set.pi_univ_Icc _ _
  have hTrace : ∀ᵐ sample ∂P,
      Tendsto (fun ε : ℝ≥0 => ∫ y in univ.pi (fun j => Icc (l' j) (u' j)),
        (∏ j, f j (y j)) * edgeDeterminant (E₁ side) ε (X sample) y)
        (𝓝[Ioi 0] 0) (𝓝 (∏ j, f j (X sample j))) := by
    filter_upwards [hObs] with sample hs
    rw [hSet]
    exact tendsto_actualEdgeDeterminant_productTest_trace d families regular hNull hanchor hscale
      a₂ a₁ a₀ b₁ b₀ ha hb side (X sample) hs l' u' hle hBox' f (fun j => (hf j).continuous)
      (fun j => (hSupp' j).trans Ioo_subset_Icc_self)
  have hId := actualEdgeDeterminant_productTest_transition_of_initial_trace d families dual regular
    hNull hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side B hB hBa hind hcross hjoint T S x
    hx hStart hLive hcontact bound hbound hMoment hT l' u' hle hCoord f hf hSupp' hTrace
  have hf' : Continuous (fun y : Fin (n+1) → ℝ => ∏ j, f j (y j)) :=
    continuous_finsetProd _ fun j _ => (hf j).continuous.comp (continuous_apply j)
  change (∫ y, ∏ j, f j (y j) ∂ν) = _
  rw [integral_map hXm.aemeasurable hf'.aestronglyMeasurable, hId, hSet]
  have hEq : EqOn (fun y => (∏ j, f j (y j)) * q y)
      ((Icc l u).indicator (fun y => (∏ j, f j (y j)) * q y)) (Icc l' u') := by
    intro y _
    by_cases hy : y ∈ Icc l u
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      change (∏ j, f j (y j)) * q y = 0
      rw [edgeProductTest_eq_zero_off_box l u f hSupp hy,zero_mul]
  rw [setIntegral_congr_fun measurableSet_Icc hEq,integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hInc]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
