module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerDensityExhaustionTrace

/-! The two signed scalar cumulative identities used to cancel the
reflection terms in §4 of *Interlacing Diffusions*. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (K : LifetimeScalarKernelFamily a (fun z => deriv a z + b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)

local notation "p" => actualLifetimeRegularDensity F R hNull hanchor hscale
local notation "q" => actualLifetimeRegularDensity K R.edgeShift hNull hanchor hscale
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hanchor
  (one_div_pos.mpr (mul_pos (R.positive anchor hanchor) hscale))

variable {v : ℝ} (hv : v ∈ I)
  (hL : scalarFellerLowerSigma a b I anchor scale v = ⊤)
  (hU : scalarFellerUpperSigma a b I anchor scale v = ⊤)

private theorem absorbedLaw_Iic_eq_killedLaw_of_conservative
    (x : I) (t : ℝ≥0)
    (hLife : ∀ᵐ ω ∂P, (F.interior x).lifetime ω = ⊤) (z : ℝ) :
    ((F.interior x).absorbedLaw t).real (Iic (z : EReal)) =
      ((F.interior x).killedLaw t).real (Iic z) := by
  let U := F.interior x
  have hm := ((U.path_adapted t).mono (ℱ.le t)).measurable
  have hAlive : ∀ᵐ ω ∂P, ω ∈ {ω | (t : WithTop ℝ≥0) < (F.interior x).lifetime ω} :=
    hLife.mono fun _ h => by
      simp only [mem_ofPred_eq, h]
      exact WithTop.coe_lt_top t
  have ha : U.absorbedPath t =ᵐ[P] fun ω => (U.path t ω : EReal) :=
    hAlive.mono fun _ h => ite_eq_left (show (t : WithTop ℝ≥0) < U.lifetime _ from h)
  have he : Measurable (fun ω => (U.path t ω : EReal)) :=
    continuous_coe_real_ereal.measurable.comp hm
  unfold ScalarInteriorFamily.absorbedLaw ScalarInteriorFamily.killedLaw
  rw [Measure.map_congr ha, Measure.restrict_eq_self_of_ae_mem hAlive,
    measureReal_def, measureReal_def, Measure.map_apply he measurableSet_Iic,
    Measure.map_apply hm measurableSet_Iic]
  congr 2
  ext ω
  exact EReal.coe_le_coe_iff

include hv hL hU in
/-- The full absorbed CDF is exactly the density integral for the
conservative primal law. No dual conservativity is used. -/
theorem absorbedRealCDF_eq_integral_Iic_edge
    {t : ℝ≥0} (ht : 0 < t) (x : I) (z : ℝ) :
    F.absorbedRealCDF t x.val z = ∫ y in I ∩ Iic z, p t x.val y := by
  have hLife := (F.interior x).lifetime_eq_top_ae_of_both_fellerSigma_eq_top
    R hanchor hscale hv hL hU
  have hP := actualLifetimeRegularDensity_properties F R hNull hanchor hscale ht
  have hp0 : ∀ y ∉ I, p t x.val y = 0 := by
    intro y hy
    simp [actualLifetimeRegularDensity,lifetimeHalfTimeLebesgueDensity,
      scalarSpeedWeight,indicator_of_notMem hy]
  rw [F.absorbedRealCDF_apply x.prop,
    F.absorbedLaw_Iic_eq_killedLaw_of_conservative x t hLife z, ← F.kernel_apply R x t,
    (hP.1 x).2, measureReal_def, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (hP.1 x).1.integrableOn
      (Eventually.of_forall (hP.2.1 x)), ENNReal.toReal_ofReal
      (integral_nonneg (hP.2.1 x))]
  rw [← integral_indicator (R.isOpen.measurableSet.inter measurableSet_Iic),
    ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases hy : y ∈ I
    · by_cases hz : y ∈ Iic z <;> simp [hy,hz]
    · by_cases hz : y ∈ Iic z <;> simp [hy,hz,hp0 y hy]

include hv hL hU in
/-- The upper tail is the complement of the actual conservative CDF.
The included endpoint is immaterial because the integrating measure
is Lebesgue. -/
theorem integral_Ici_edge_eq_one_sub_absorbedRealCDF
    {t : ℝ≥0} (ht : 0 < t) (x : I) (z : ℝ) :
    (∫ y in I ∩ Ici z, p t x.val y) = 1 - F.absorbedRealCDF t x.val z := by
  have hLife := (F.interior x).lifetime_eq_top_ae_of_both_fellerSigma_eq_top
    R hanchor hscale hv hL hU
  have hP := actualLifetimeRegularDensity_properties F R hNull hanchor hscale ht
  have hp0 : ∀ y ∉ I, p t x.val y = 0 := by
    intro y hy
    simp [actualLifetimeRegularDensity,lifetimeHalfTimeLebesgueDensity,
      scalarSpeedWeight,indicator_of_notMem hy]
  have hMass : ∫ y, p t x.val y = 1 := by
    have hK : F.kernel R (x,t) univ = 1 := by
      rw [F.kernel_apply R, ScalarInteriorFamily.killedLaw, Measure.map_apply
        (((F.interior x).path_adapted t).mono (ℱ.le t)).measurable MeasurableSet.univ,
        preimage_univ, Measure.restrict_eq_self_of_ae_mem
          (show ∀ᵐ ω ∂P, ω ∈ {ω | (t : WithTop ℝ≥0) < (F.interior x).lifetime ω} from
            hLife.mono fun _ h => by
              simp only [mem_ofPred_eq,h]
              exact WithTop.coe_lt_top t), IsProbabilityMeasure.measure_univ]
    rw [(hP.1 x).2,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hP.1 x).1 (Eventually.of_forall (hP.2.1 x))] at hK
    exact ENNReal.ofReal_eq_one.mp hK
  have hEq (s : Set ℝ) (hs : MeasurableSet s) :
      (∫ y in I ∩ s, p t x.val y) = ∫ y in s, p t x.val y := by
    rw [← integral_indicator (R.isOpen.measurableSet.inter hs),← integral_indicator hs]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      by_cases hy : y ∈ I
      · by_cases hz : y ∈ s <;> simp [hy,hz]
      · by_cases hz : y ∈ s <;> simp [hy,hz,hp0 y hy]
  rw [F.absorbedRealCDF_eq_integral_Iic_edge R hNull hanchor hscale hv hL hU ht x,
    hEq _ measurableSet_Iic, hEq _ measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have he := integral_add_compl (s := Iic z) measurableSet_Iic (hP.1 x).1
  rw [compl_Iic,hMass] at he
  linarith only [he]

include G hv hL hU in
/-- The derivative of the genuine lower density primitive, with the
discount and lower sign of corrected equation (54). -/
theorem hasDerivAt_edgeLowerCumulative
    (hb : ContDiffOn ℝ 1 b I) {c : ℝ} (hc : ∀ z ∈ I, deriv b z = c)
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    HasDerivAt (fun r => ∫ z in I ∩ Iic y.val, p t r z)
      (-Real.exp (c * (t : ℝ)) * q t x.val y.val) x.val := by
  have he := K.actualLifetimeRegularDensity_edge_conjugacy G R hNull hanchor hb hscale hc x y ht
  have he' : phat t y.val x.val = Real.exp (c * (t : ℝ)) * q t x.val y.val := by
    rw [he, ← mul_assoc, ← Real.exp_add]
    simp [neg_mul]
  have d := actual_absorbedCDF_start_deriv_of_nonregular F G R hNull hanchor hscale hv
    (Or.inl hL) (Or.inl hU) ht x y
  rw [he'] at d
  rw [neg_mul]
  apply d.congr_of_eventuallyEq
  filter_upwards [R.isOpen.mem_nhds x.prop] with r hr
  exact (F.absorbedRealCDF_eq_integral_Iic_edge R hNull hanchor hscale hv hL hU ht ⟨r,hr⟩ y.val).symm

include G hv hL hU in
/-- The derivative of the genuine upper density tail, with the
opposite sign of corrected Proposition 4.2. The signed left edge
entry takes the negative of this upper primitive. -/
theorem hasDerivAt_edgeUpperCumulative
    (hb : ContDiffOn ℝ 1 b I) {c : ℝ} (hc : ∀ z ∈ I, deriv b z = c)
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    HasDerivAt (fun r => ∫ z in I ∩ Ici y.val, p t r z)
      (Real.exp (c * (t : ℝ)) * q t x.val y.val) x.val := by
  have he := K.actualLifetimeRegularDensity_edge_conjugacy G R hNull hanchor hb hscale hc x y ht
  have he' : phat t y.val x.val = Real.exp (c * (t : ℝ)) * q t x.val y.val := by
    rw [he, ← mul_assoc, ← Real.exp_add]
    simp [neg_mul]
  have d := (hasDerivAt_const x.val (1 : ℝ)).sub
    (actual_absorbedCDF_start_deriv_of_nonregular F G R hNull hanchor hscale hv
      (Or.inl hL) (Or.inl hU) ht x y)
  rw [he',zero_sub,neg_neg] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [R.isOpen.mem_nhds x.prop] with r hr
  exact F.integral_Ici_edge_eq_one_sub_absorbedRealCDF
    R hNull hanchor hscale hv hL hU ht ⟨r,hr⟩ y.val

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
