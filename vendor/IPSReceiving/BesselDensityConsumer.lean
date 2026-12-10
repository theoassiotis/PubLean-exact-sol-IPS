import BesselLaplaceConsumer
import ExactSolIPS.BesselGammaSeries
import ExactSolIPS.LaplaceUniqueness
import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarDensity
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeFaces
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Filter MeasureTheory ProbabilityTheory Set
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

section PositiveDensity

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}

/-- The actual positive-dimensional BESQ kernel is the probability measure
given by the explicit gamma series in the normalization of (19). -/
theorem canonicalBessel_kernel_eq_series {δ c : ℝ} (hδ : 2 ≤ δ)
    {E : ScalarInteriorExhaustion positiveHalfLine.carrier c}
    (H : LifetimeScalarKernelFamily (bessel δ).a (bessel δ).b E hB F hBa hind)
    (x : positiveHalfLine.carrier) (t : ℝ≥0) (ht : 0 < t) :
    let R := scalarRegularOfPositive positiveHalfLine (bessel δ) (bessel_standing δ hδ 1).1
    H.kernel R (x,t) = ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun y => ENNReal.ofReal (besselDensitySeries (δ / 2 - 1) t x.val y)) := by
  intro R
  let u := H.kernel R (x,t)
  let ν := δ / 2 - 1
  let ρ := (volume : Measure ℝ).restrict (Ioi 0)
  let d := besselDensitySeries ν t x.val
  have hν : -1 < ν := by dsimp [ν]; linarith
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have hx : 0 < x.val := positiveHalfLine_mem_iff.mp x.property
  have hU := canonicalBessel_kernel_laplace hδ H x t (rate := 0) le_rfl
  have : IsProbabilityMeasure u := hU.1
  have : IsProbabilityMeasure (ρ.withDensity (fun y => ENNReal.ofReal (d y))) :=
    besselDensitySeries_probability hν htR hx.le
  have hsρ : ∀ᵐ y ∂ρ, 0 < y := ae_restrict_mem measurableSet_Ioi
  apply eq_of_laplace_nat_of_nonnegative (μ := u) hU.2.1
    ((withDensity_absolutelyContinuous ρ _).ae_le (hsρ.mono fun _ hy => hy.le))
  intro n
  have hRate : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hl := (canonicalBessel_kernel_laplace hδ H x t hRate).2.2
  have hm := besselDensitySeries_laplace hν htR hx.le hRate
  have hD : AEMeasurable (fun y => ENNReal.ofReal (d y)) ρ :=
    (besselDensitySeries_integral_one hν htR hx.le).1.aemeasurable.ennreal_ofReal
  rw [hl, integral_withDensity_eq_integral_toReal_smul₀ hD (Eventually.of_forall fun _ =>
    ENNReal.ofReal_lt_top)]
  have he : (∫ y, (ENNReal.ofReal (d y)).toReal • Real.exp (-(n : ℝ)*y) ∂ρ) =
      ∫ y in Ioi 0, Real.exp (-(n : ℝ)*y) * d y := by
    apply integral_congr_ae
    filter_upwards [hsρ] with y hy
    have hPos : 0 ≤ d y := besselDensitySeries_nonnegative hν htR hx.le hy
    rw [ENNReal.toReal_ofReal hPos, smul_eq_mul, mul_comm]
  have hdim : 2 * (ν + 1) = δ := by unfold ν; ring
  exact (hm.2.trans (congrArg (fun b => besselLaplace b n t x.val) hdim)).symm.trans he.symm

set_option maxHeartbeats 950000 in
/-- The smooth positive-time density version of the actual BESQ kernel
agrees pointwise with the series on `(0,∞)`. -/
theorem canonicalBessel_density_eq_series {δ c : ℝ} (hδ : 2 ≤ δ)
    {E : ScalarInteriorExhaustion positiveHalfLine.carrier c}
    (H : LifetimeScalarKernelFamily (bessel δ).a (bessel δ).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ positiveHalfLine.carrier) {k : ℝ} (hk : 0 < k)
    (x : positiveHalfLine.carrier) (t : ℝ≥0) (ht : 0 < t) :
    let R := scalarRegularOfPositive positiveHalfLine (bessel δ) (bessel_standing δ hδ 1).1
    EqOn (actualLifetimeRegularDensity H R hNull hc hk t x.val)
      (besselDensitySeries (δ / 2 - 1) t x.val) (Ioi 0) := by
  intro R
  let μ₀ := (volume : Measure ℝ).restrict (Ioi 0)
  let p := actualLifetimeRegularDensity H R hNull hc hk t x.val
  let q := besselDensitySeries (δ / 2 - 1) t x.val
  have hp := actualLifetimeRegularDensity_properties H R hNull hc hk ht
  have hEq := congrArg (fun m : Measure ℝ => m.restrict (Ioi 0)) (canonicalBessel_kernel_eq_series hδ H x t ht)
  rw [(hp.1 x).2, restrict_withDensity measurableSet_Ioi, restrict_withDensity measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_self] at hEq
  have hpC : ContinuousOn p (Ioi 0) := by
    rw [← positiveHalfLine_carrier]
    exact actualLifetimeRegularDensity_continuousOn_terminal H R hNull hc hk ht x
  have hqC : ContinuousOn q (Ioi 0) := by
    unfold q besselDensitySeries
    apply (continuousOn_id.rpow_const (fun y hy => Or.inl (show 0 < y from hy).ne')).mul
    exact fun y _ => (besselDensityAnalyticFactor_analytic _ _ _ y).continuousAt.continuousWithinAt
  have hpM : AEMeasurable (fun y => ENNReal.ofReal (p y)) μ₀ :=
    (hpC.aemeasurable measurableSet_Ioi).ennreal_ofReal
  have hqM : AEMeasurable (fun y => ENNReal.ofReal (q y)) μ₀ :=
    (hqC.aemeasurable measurableSet_Ioi).ennreal_ofReal
  have hAE := (withDensity_eq_iff_of_sigmaFinite (μ := μ₀) hpM hqM).mp hEq
  have hr : p =ᵐ[μ₀] q := by
    filter_upwards [hAE, ae_restrict_mem (μ := volume) measurableSet_Ioi] with y he hy
    have h0 : -1 < δ / 2 - 1 := by linarith
    have ht₀ : 0 < (t : ℝ) := by exact_mod_cast ht
    have hx := positiveHalfLine_mem_iff.mp x.property
    have hp0 : 0 ≤ p y := hp.2.1 x y
    have hq0 : 0 ≤ q y := besselDensitySeries_nonnegative h0 ht₀ hx.le hy
    simpa only [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hq0] using congrArg ENNReal.toReal he
  exact Measure.eqOn_open_of_ae_eq hr isOpen_Ioi hpC hqC

private theorem canonicalBessel_density_eq_series_of_drift {δ c : ℝ} (hδ : 2 ≤ δ)
    {E : ScalarInteriorExhaustion positiveHalfLine.carrier c} {b : ℝ → ℝ}
    (he : b = (bessel δ).b)
    (H : LifetimeScalarKernelFamily (bessel δ).a b E hB F hBa hind)
    (R : ScalarDiffusionRegularOn (bessel δ).a b positiveHalfLine.carrier)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ positiveHalfLine.carrier) {k : ℝ} (hk : 0 < k)
    (x : positiveHalfLine.carrier) (t : ℝ≥0) (ht : 0 < t) :
    EqOn (actualLifetimeRegularDensity H R hNull hc hk t x.val)
      (besselDensitySeries (δ / 2 - 1) t x.val) (Ioi 0) := by
  subst b
  exact canonicalBessel_density_eq_series hδ H hNull hc hk x t ht

private theorem deriv_bessel_diffusion (δ z : ℝ) : deriv (bessel δ).a z = 2 := by
  have ha : (bessel δ).a = fun z => 2*z := funext (bessel_a δ)
  rw [ha, deriv_const_mul_id]

/-- Equation (68) on the actual killed family. Use the scalar
conjugacy with constant middle drift `δ-2` and derivative zero. The
positive-dimensional density on the right has dimension `4-δ`. -/
theorem actualKilledBessel_density_eq_transposedSeries {δ c : ℝ} (hδ : δ ≤ 2)
    {E : ScalarInteriorExhaustion positiveHalfLine.carrier c}
    (R : ScalarDiffusionRegularOn (bessel (δ-2)).a (bessel (δ-2)).b positiveHalfLine.carrier)
    (K : LifetimeScalarKernelFamily (bessel (δ-2)).a
      (fun z => deriv (bessel (δ-2)).a z + (bessel (δ-2)).b z) E hB F hBa hind)
    (G : LifetimeScalarKernelFamily (bessel (δ-2)).a
      (fun z => deriv (bessel (δ-2)).a z - (bessel (δ-2)).b z) E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ positiveHalfLine.carrier) {k : ℝ} (hk : 0 < k)
    (x y : positiveHalfLine.carrier) (t : ℝ≥0) (ht : 0 < t) :
    actualLifetimeRegularDensity K R.edgeShift hNull hc hk t x.val y.val =
      besselDensitySeries ((4-δ)/2-1) t y.val x.val := by
  have hb : ContDiffOn ℝ 1 (bessel (δ-2)).b positiveHalfLine.carrier := by
    simp only [show (bessel (δ-2)).b = fun _ => δ-2 from funext (bessel_b _)]
    exact contDiffOn_const
  have hd (z : ℝ) (_hz : z ∈ positiveHalfLine.carrier) : deriv (bessel (δ-2)).b z = 0 := by
    rw [show (bessel (δ-2)).b = fun _ => δ-2 from funext (bessel_b _), deriv_const]
  have hConj := K.actualLifetimeRegularDensity_edge_conjugacy G R hNull hc hb hk hd x y ht
  rw [neg_zero, zero_mul, Real.exp_zero, one_mul] at hConj
  rw [hConj]
  have he : (fun z => deriv (bessel (δ-2)).a z - (bessel (δ-2)).b z) = (bessel (4-δ)).b := by
    funext z
    rw [deriv_bessel_diffusion, bessel_b, bessel_b]
    ring
  exact canonicalBessel_density_eq_series_of_drift (by linarith : 2 ≤ 4-δ) he G R.dual
    hNull hc (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) y t ht
      (positiveHalfLine_mem_iff.mp x.property)

set_option maxHeartbeats 950000 in
/-- Equality of the receiving killed coordinate measure on the open half-line
identifies its smooth version pointwise with the transposed series of (68).
The absorbed atom at zero is excluded on both sides. -/
theorem killedBesselDensity_eq_transposedSeries_of_coordinateLaw {δ c : ℝ} (hδ : δ ≤ 2)
    (q : KilledBesselTransitions δ)
    {E : ScalarInteriorExhaustion positiveHalfLine.carrier c}
    (R : ScalarDiffusionRegularOn (bessel (δ-2)).a (bessel (δ-2)).b positiveHalfLine.carrier)
    (K : LifetimeScalarKernelFamily (bessel (δ-2)).a
      (fun z => deriv (bessel (δ-2)).a z + (bessel (δ-2)).b z) E hB F hBa hind)
    (G : LifetimeScalarKernelFamily (bessel (δ-2)).a
      (fun z => deriv (bessel (δ-2)).a z - (bessel (δ-2)).b z) E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ positiveHalfLine.carrier) {k : ℝ} (hk : 0 < k)
    (t : ℝ≥0) (ht : 0 < t) (x : positiveHalfLine.carrier)
    (hLaw : (Measure.map (fun sample => (q.law x.val).path t sample 0) (q.law x.val).law).restrict
      (Ioi 0) = (K.kernel R.edgeShift (x,t)).restrict (Ioi 0)) :
    EqOn (q.density t x.val) (fun y => besselDensitySeries ((4-δ)/2-1) t y x.val) (Ioi 0) := by
  let ρ := (volume : Measure ℝ).restrict (Ioi 0)
  let d := actualLifetimeRegularDensity K R.edgeShift hNull hc hk t x.val
  have hot : 0 < (t : ℝ) := by exact_mod_cast ht
  have hx := positiveHalfLine_mem_iff.mp x.property
  have hProp := actualLifetimeRegularDensity_properties K R.edgeShift hNull hc hk ht
  rw [q.densityFormula t ht x.val hx, (hProp.1 x).2, restrict_withDensity measurableSet_Ioi] at hLaw
  have hQ : ContinuousOn (q.density t x.val) (Ioi 0) :=
    (q.smooth t hot).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨hx,hy⟩)
  have hD : ContinuousOn d (Ioi 0) := by
    rw [← positiveHalfLine_carrier]
    exact actualLifetimeRegularDensity_continuousOn_terminal K R.edgeShift hNull hc hk ht x
  have hQm : AEMeasurable (fun y => ENNReal.ofReal (q.density t x.val y)) ρ :=
    (hQ.aemeasurable measurableSet_Ioi).ennreal_ofReal
  have hDm : AEMeasurable (fun y => ENNReal.ofReal (d y)) ρ :=
    (hD.aemeasurable measurableSet_Ioi).ennreal_ofReal
  have hAE := (withDensity_eq_iff_of_sigmaFinite (μ := ρ) hQm hDm).mp hLaw
  have he : q.density t x.val =ᵐ[ρ] d := by
    filter_upwards [hAE, ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy hy0
    have hQ0 := q.nonnegative t hot x.val hx y hy0
    have hD0 : 0 ≤ d y := hProp.2.1 x y
    simpa only [ENNReal.toReal_ofReal hQ0, ENNReal.toReal_ofReal hD0] using congrArg ENNReal.toReal hy
  intro y hy
  exact (Measure.eqOn_open_of_ae_eq he isOpen_Ioi hQ hD hy).trans
    (actualKilledBessel_density_eq_transposedSeries hδ R K G hNull hc hk x
      ⟨y,positiveHalfLine_mem_iff.mpr hy⟩ t ht)

end PositiveDensity

/-- At a fixed positive terminal threshold the lower BESQ cumulative goes
to zero as the starting coordinate goes to infinity. The unit Laplace test
gives a quantitative upper bound. -/
theorem tendsto_besselSeries_lowerCDF_atTop {δ t : ℝ} (hδ : 2 ≤ δ) (ht : 0 < t) (y : ℝ) :
    Tendsto (fun x => ∫ z in Ioi (0 : ℝ) ∩ Iic y, besselDensitySeries (δ/2-1) t x z)
      atTop (𝓝 0) := by
  let ν := δ/2-1
  have hν : -1 < ν := by unfold ν; linarith
  let S := Ioi (0 : ℝ) ∩ Iic y
  have hS : MeasurableSet S := measurableSet_Ioi.inter measurableSet_Iic
  have hLaplace : Tendsto (fun x => Real.exp y * besselLaplace δ 1 t x) atTop (𝓝 0) := by
    let k := -(1 / (1 + 2*t*1))
    have hk : k < 0 := neg_lt_zero.mpr (div_pos one_pos (by positivity))
    have h := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hk).mpr tendsto_id)
    have hh := h.const_mul (Real.exp y * (1+2*t*1)^(-δ/2))
    simpa only [besselLaplace, k, Function.comp_apply, id_eq, mul_zero, mul_assoc] using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLaplace
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact integral_nonneg_of_ae ((ae_restrict_mem hS).mono fun z hz =>
      besselDensitySeries_nonnegative hν ht hx hz.1)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hI := besselDensitySeries_integral_one hν ht hx
    have hM := besselDensitySeries_laplace hν ht hx (rate := 1) zero_le_one
    have hdim : 2*(ν+1) = δ := by unfold ν; ring
    have hMul : IntegrableOn (fun z => Real.exp y *
        (Real.exp (-(1 : ℝ)*z) * besselDensitySeries ν t x z)) (Ioi 0) :=
      hM.1.const_mul _
    have he₁ : ∫ z in S, besselDensitySeries ν t x z ≤
        ∫ z in S, Real.exp y * (Real.exp (-(1 : ℝ)*z) * besselDensitySeries ν t x z) := by
      apply integral_mono_ae (hI.1.mono_set inter_subset_left) (hMul.mono_set inter_subset_left)
      filter_upwards [ae_restrict_mem hS] with z hz
      have hOne : 1 ≤ Real.exp y * Real.exp (-(1 : ℝ)*z) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        have hz₂ := hz.2
        change z ≤ y at hz₂
        linarith
      calc
        besselDensitySeries ν t x z = 1 * besselDensitySeries ν t x z := (one_mul _).symm
        _ ≤ (Real.exp y * Real.exp (-(1 : ℝ)*z)) * besselDensitySeries ν t x z :=
          mul_le_mul_of_nonneg_right hOne (besselDensitySeries_nonnegative hν ht hx hz.1)
        _ = _ := mul_assoc _ _ _
    refine he₁.trans ?_
    simp only [integral_const_mul]
    rw [← hdim, ← hM.2]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    exact setIntegral_mono_set hM.1 ((ae_restrict_mem measurableSet_Ioi).mono fun z hz =>
      mul_nonneg (Real.exp_nonneg _) (besselDensitySeries_nonnegative hν ht hx hz))
      inter_subset_left.eventuallySubset

section Cumulative

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}

set_option maxHeartbeats 950000 in
/-- Equation (42) at adjacent BESQ dimensions, with its exact normalization
as a starting derivative of the lower cumulative density. -/
theorem besselSeries_lowerCDF_hasDerivAt_of_families {δ : ℝ} (hδ : 2 ≤ δ)
    {E : ScalarInteriorExhaustion positiveHalfLine.carrier 1}
    (H : LifetimeScalarKernelFamily (bessel δ).a (bessel δ).b E hB F hBa hind)
    (K : LifetimeScalarKernelFamily (bessel δ).a
      (fun z => deriv (bessel δ).a z + (bessel δ).b z) E hB F hBa hind)
    (G : LifetimeScalarKernelFamily (bessel δ).a
      (fun z => deriv (bessel δ).a z - (bessel δ).b z) E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    {t : ℝ≥0} (ht : 0 < t) (x y : positiveHalfLine.carrier) :
    HasDerivAt (fun u => ∫ z in Ioi (0 : ℝ) ∩ Iic y.val,
      besselDensitySeries (δ/2-1) t u z)
      (-besselDensitySeries ((δ+2)/2-1) t x.val y.val) x.val := by
  let R := scalarRegularOfPositive positiveHalfLine (bessel δ) (bessel_standing δ hδ 1).1
  have hc : (1 : ℝ) ∈ positiveHalfLine.carrier := positiveHalfLine_mem_iff.mpr zero_lt_one
  have hL := (lowerSigma_eq_paper positiveHalfLine (bessel δ) (bessel_standing δ hδ 1).1 hc).trans
    (bessel_fellerSigma_lower_eq_top δ hδ)
  have hU := (upperSigma_eq_paper positiveHalfLine (bessel δ) (bessel_standing δ hδ 1).1 hc).trans
    (bessel_fellerSigma_upper_eq_top δ hδ)
  have hb : ContDiffOn ℝ 1 (bessel δ).b positiveHalfLine.carrier := by
    rw [show (bessel δ).b = fun _ => δ from funext (bessel_b _)]
    exact contDiffOn_const
  have hd (z : ℝ) (_hz : z ∈ positiveHalfLine.carrier) : deriv (bessel δ).b z = 0 := by
    rw [show (bessel δ).b = fun _ => δ from funext (bessel_b _), deriv_const]
  have he : (fun z => deriv (bessel δ).a z + (bessel δ).b z) = (bessel (δ+2)).b := by
    funext z
    rw [deriv_bessel_diffusion, bessel_b, bessel_b]
    ring
  have hPoint := canonicalBessel_density_eq_series_of_drift (by linarith : 2 ≤ δ+2) he K R.edgeShift
    hNull hc one_pos x t ht (positiveHalfLine_mem_iff.mp y.property)
  have h := (actualEdgeRank_pairCumulative rfl H K G R R.edgeShift hNull hc one_pos hc
    hL hU hb hd ht x y).1
  simp only [zero_mul, Real.exp_zero, neg_one_mul] at h
  rw [hPoint] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [positiveHalfLine.isOpen_carrier.mem_nhds x.property] with u hu
  rw [← positiveHalfLine_carrier]
  apply setIntegral_congr_fun (positiveHalfLine.measurableSet_carrier.inter measurableSet_Iic)
  intro z hz
  exact (canonicalBessel_density_eq_series hδ H hNull hc one_pos ⟨u,hu⟩ t ht
    (positiveHalfLine_mem_iff.mp hz.1)).symm

end Cumulative

attribute [local instance] constructedBrownianDriverMeasure_probability

set_option maxHeartbeats 1000000 in
/-- Equation (69) for the explicit positive BESQ versions. The tail is
obtained by the improper FTC with a nonpositive starting derivative. -/
theorem besselSeries_lowerCDF_eq_upperTail {δ : ℝ} (hδ : 2 ≤ δ)
    {t : ℝ≥0} (ht : 0 < t) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∫ z in Ioi (0 : ℝ) ∩ Iic y, besselDensitySeries (δ/2-1) t x z) =
      ∫ u in Ioi x, besselDensitySeries ((δ+2)/2-1) t u y := by
  let I := positiveHalfLine.carrier
  let R := scalarRegularOfPositive positiveHalfLine (bessel δ) (bessel_standing δ hδ 1).1
  have hAnchor : (1 : ℝ) ∈ I := positiveHalfLine_mem_iff.mpr zero_lt_one
  let E := Classical.choice (exists_scalarInteriorExhaustion R.isOpen R.ordConnected hAnchor)
  let D := constructedBrownianDrivers_contract Unit
  let ℱ := constructedBrownianDriverFiltration Unit
  let μ := constructedBrownianDriverMeasure Unit
  have hNull (U : Set (ConstructedBrownianDriverSpace Unit)) (hU : μ U = 0) :
      MeasurableSet[ℱ 0] U := D.2.2.2.2.2 U hU
  let H := Classical.choice (exists_lifetimeScalarKernelFamily_of_regular
    (D.1 ()) ℱ (D.2.1 ()) (D.2.2.1 ()) (fun U _ hU => hNull U hU) R hAnchor E)
  let K := Classical.choice (exists_lifetimeScalarKernelFamily_of_regular
    (D.1 ()) ℱ (D.2.1 ()) (D.2.2.1 ()) (fun U _ hU => hNull U hU) R.edgeShift hAnchor E)
  let G := Classical.choice (exists_lifetimeScalarKernelFamily_of_regular
    (D.1 ()) ℱ (D.2.1 ()) (D.2.2.1 ()) (fun U _ hU => hNull U hU) R.dual hAnchor E)
  have hDeriv (z : ℝ) (hz : z ∈ Ici x) : HasDerivAt
      (fun u => ∫ v in Ioi (0 : ℝ) ∩ Iic y, besselDensitySeries (δ/2-1) t u v)
      (-besselDensitySeries ((δ+2)/2-1) t z y) z :=
    besselSeries_lowerCDF_hasDerivAt_of_families hδ H K G hNull ht
      ⟨z,positiveHalfLine_mem_iff.mpr (hx.trans_le hz)⟩ ⟨y,positiveHalfLine_mem_iff.mpr hy⟩
  have hPos (z : ℝ) (hz : z ∈ Ioi x) : -besselDensitySeries ((δ+2)/2-1) t z y ≤ 0 :=
    neg_nonpos.mpr (besselDensitySeries_nonnegative (by linarith) (by exact_mod_cast ht) (hx.le.trans hz.le) hy)
  have h := integral_Ioi_of_hasDerivAt_of_nonpos' hDeriv hPos
    (tendsto_besselSeries_lowerCDF_atTop hδ (by exact_mod_cast ht) y)
  rw [integral_neg, zero_sub] at h
  exact (neg_injective h).symm

#print axioms canonicalBessel_kernel_eq_series
#print axioms canonicalBessel_density_eq_series
#print axioms actualKilledBessel_density_eq_transposedSeries
#print axioms killedBesselDensity_eq_transposedSeries_of_coordinateLaw
#print axioms tendsto_besselSeries_lowerCDF_atTop
#print axioms besselSeries_lowerCDF_eq_upperTail
