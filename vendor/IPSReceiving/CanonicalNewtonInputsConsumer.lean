import CanonicalPolynomialDensityConsumer
import ActualDensityCompositionConsumer
import ExactSolIPS.ScalarDensityComposition
import ExactSolIPS.Statements
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularKMMeasure

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}

set_option maxHeartbeats 750000 in
/-- Agreement of the actual coordinate transition measures implies pointwise
agreement of the positive-time density versions on the physical interval. -/
theorem scalarDensity_eq_canonical_of_coordinateLaw
    (p : ScalarTransitions I C) (H : LifetimeScalarKernelFamily C.a C.b E hB F hBa hind)
    (R : ScalarDiffusionRegularOn C.a C.b I.carrier)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (hLaw : ∀ (t : ℝ≥0), 0 < t → ∀ x : I.carrier, p.coordinateKernel t x.val = H.kernel R (x,t))
    (t : ℝ≥0) (ht : 0 < t) (x y : ℝ) (hx : x ∈ I.carrier) (hy : y ∈ I.carrier) :
    p.density t x y = actualLifetimeRegularDensity H R hNull hc hk t x y := by
  let q := actualLifetimeRegularDensity H R hNull hc hk t x
  let ν := (volume : Measure ℝ).restrict I.carrier
  have hprop := actualLifetimeRegularDensity_properties H R hNull hc hk ht
  have he := congrArg (fun m : Measure ℝ => m.restrict I.carrier) (hLaw t ht ⟨x,hx⟩)
  rw [p.coordinateKernel_density t ht x hx, (hprop.1 ⟨x,hx⟩).2,
    restrict_withDensity I.measurableSet_carrier, restrict_withDensity I.measurableSet_carrier,
    Measure.restrict_restrict I.measurableSet_carrier, inter_self] at he
  have hpC : ContinuousOn (p.density t x) I.carrier :=
    (p.smooth t (by exact_mod_cast ht)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨hx,hz⟩)
  have hqC : ContinuousOn q I.carrier := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let T : {s : ℝ≥0 // 0 < s} := ⟨t,ht⟩
    let X : I.carrier := ⟨x,hx⟩
    let A (z : I.carrier) : (I.carrier × {s : ℝ≥0 // 0 < s}) × I.carrier := ((X,T),z)
    have hA : Continuous A := continuous_const.prodMk continuous_id
    let G (w : (I.carrier × {s : ℝ≥0 // 0 < s}) × I.carrier) :=
      actualLifetimeRegularDensity H R hNull hc hk w.1.2.val w.1.1.val w.2.val
    have hG : Continuous G := actualLifetimeRegularDensity_continuous H R hNull hc hk
    change Continuous (G ∘ A)
    exact hG.comp hA
  have hpM : AEMeasurable (fun u => ENNReal.ofReal (p.density t x u)) ν :=
    (hpC.aemeasurable I.measurableSet_carrier).ennreal_ofReal
  have hqM : AEMeasurable (fun u => ENNReal.ofReal (q u)) ν :=
    (hqC.aemeasurable I.measurableSet_carrier).ennreal_ofReal
  have hae := (withDensity_eq_iff_of_sigmaFinite hpM hqM).mp he
  have haeR : p.density t x =ᵐ[ν] q := by
    filter_upwards [hae, ae_restrict_mem (μ := volume) I.measurableSet_carrier] with u h hU
    have hqnon : 0 ≤ q u := hprop.2.1 ⟨x,hx⟩ u
    simpa only [ENNReal.toReal_ofReal (p.nonnegative t (by exact_mod_cast ht) x hx u hU),
      ENNReal.toReal_ofReal hqnon] using congrArg ENNReal.toReal h
  exact Measure.eqOn_open_of_ae_eq haeR I.isOpen_carrier hpC hqC hy

/-- The exact a.e. nonnegativity needed by the Newton proof follows from
the constructed canonical Karlin–McGregor producer for all strict inputs. -/
theorem canonicalScalar_determinant_nonnegative
    (H : LifetimeScalarKernelFamily C.a C.b E hB F hBa hind)
    (R : ScalarDiffusionRegularOn C.a C.b I.carrier)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    {N : ℕ} (t : ℝ≥0) (ht : 0 < t) (x : Fin N → ℝ) (hx : ExactSolIPS.strictChamber I x) :
    0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant
      (fun s => actualLifetimeRegularDensity H R hNull hc hk s.toNNReal) t x := by
  let T : ScalarPositiveTime := ⟨t,ht⟩
  let q : interiorStrictChamber I.carrier N × ScalarPositiveTime := ⟨⟨x,hx.2,hx.1⟩,T⟩
  let d (z : I.carrier × ScalarPositiveTime) (y : ℝ) :=
    actualLifetimeRegularDensity H R hNull hc hk z.2.val z.1.val y
  have hm : Measurable (Function.uncurry d) := actualLifetimeRegularDensity_measurable H R hNull hc hk
  have hnonneg (z : I.carrier × ScalarPositiveTime) y : 0 ≤ d z y :=
    (actualLifetimeRegularDensity_properties H R hNull hc hk z.2.property).2.1 z.1 y
  have hrow (z : I.carrier × ScalarPositiveTime) : H.kernel R (z.1,z.2.val) =
      volume.withDensity (fun y => ENNReal.ofReal (d z y)) :=
    ((actualLifetimeRegularDensity_properties H R hNull hc hk z.2.property).1 z.1).2
  have hd := (lifetimeKMPositiveKernel_properties_of_regular d H R hc
    (fun U _ hU => hNull U hU) hm hnonneg hrow q).1
  let U := scalarInteriorProduct I.carrier N
  have hU : MeasurableSet U := measurableSet_scalarInteriorProduct I.measurableSet_carrier N
  have hM : chamberLebesgue I N =
      ((Measure.pi fun _ : Fin N => (volume : Measure ℝ)).restrict (InterlacingDiffusions.strictChamber N)).restrict U := by
    rw [Measure.restrict_restrict hU]
    rfl
  rw [hM]
  filter_upwards [ae_restrict_of_ae hd] with y hy
  convert hy using 1
  unfold scalarTransitionDeterminant determinantKernel
  congr 1
  ext i j
  simp only [Matrix.of_apply, d, q, T, Real.toNNReal_coe, realStartDensity, hx.1, dite_true]

/-- At each level, the three scalar inputs of the real Newton correlation
proof come from the same actual canonical law. The receiving transition
comparison is the only extra version-identification hypothesis. -/
theorem canonicalScalar_newtonInputs_of_coordinateLaw {L N : ℕ} (h : Standing I C L) (j : Fin L)
    (p : ScalarTransitions I (C.atLevel L (j.val + 1)))
    (H : LifetimeScalarKernelFamily (C.atLevel L (j.val + 1)).a
      (C.atLevel L (j.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (hLaw : ∀ (t : ℝ≥0), 0 < t → ∀ x : I.carrier, p.coordinateKernel t x.val =
      H.kernel (scalarRegularOfPositive I (C.atLevel L (j.val + 1)) h.1) (x,t)) :
    (∀ (t : ℝ), 0 < t → ∀ x : Fin N → ℝ, ExactSolIPS.strictChamber I x →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t x) ∧
    PolynomialDensityAgreement I (C.atLevel L (j.val + 1)) p ∧
    ScalarDensityChapmanKolmogorov I p.density := by
  let D := C.atLevel L (j.val + 1)
  let R := scalarRegularOfPositive I D h.1
  let q : ScalarDensity := fun t => actualLifetimeRegularDensity H R hNull hc hk t.toNNReal
  have hEq (t : ℝ) (ht : 0 < t) (x y : ℝ) (hx : x ∈ I.carrier) (hy : y ∈ I.carrier) :
      p.density t x y = q t x y := by
    have he := scalarDensity_eq_canonical_of_coordinateLaw p H R hNull hc hk hLaw t.toNNReal
      (Real.toNNReal_pos.mpr ht) x y hx hy
    simpa only [q, Real.coe_toNNReal t ht.le] using he
  refine ⟨?_,?_,?_⟩
  · intro t ht x hx
    have ha := canonicalScalar_determinant_nonnegative H R hNull hc hk t.toNNReal
      (Real.toNNReal_pos.mpr ht) x hx
    have ht' : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
    rw [ht'] at ha
    filter_upwards [ha, ae_restrict_mem (μ := Measure.pi fun _ : Fin N => (volume : Measure ℝ))
      (measurableSet_strictChamber I N)] with y hY hy
    have he : scalarTransitionDeterminant p.density t x y = scalarTransitionDeterminant q t x y := by
      unfold scalarTransitionDeterminant
      congr 1
      ext i l
      exact hEq t ht (x i) (y l) (hx.1 i) (hy.1 l)
    exact he.symm ▸ hY
  · intro f t ht x hx
    have Hmom := canonicalPolynomialDensityMoment_of_standing h j H hNull hc hk
      (Real.toNNReal_pos.mpr ht) ⟨x,hx⟩ f
    have he : (fun y => (p.density t x y : ℂ) * f.eval (y : ℂ)) =ᵐ[volume.restrict I.carrier]
        (fun y => (q t x y : ℂ) * f.eval (y : ℂ)) := by
      filter_upwards [ae_restrict_mem I.measurableSet_carrier] with y hy
      rw [hEq t ht x y hx hy]
    exact ⟨Hmom.1.congr he.symm,
      (by simpa only [q, D, R, Real.coe_toNNReal t ht.le, Complex.ofReal_natCast]
        using Hmom.2.trans (integral_congr_ae he.symm))⟩
  · intro s hs t ht x hx y hy
    have Hck := actualDensity_satisfies_IPS_convolution H R hNull hc hk s hs t ht x hx y hy
    have he : (fun z => p.density s x z * p.density t z y) =ᵐ[volume.restrict I.carrier]
        (fun z => q s x z * q t z y) := by
      filter_upwards [ae_restrict_mem I.measurableSet_carrier] with z hz
      rw [hEq s hs x z hx hz, hEq t ht z y hz hy]
    exact ⟨Hck.1.congr he.symm,
      (integral_congr_ae he).trans (Hck.2.trans (hEq (s+t) (by positivity) x y hx hy).symm)⟩

#print axioms scalarDensity_eq_canonical_of_coordinateLaw
#print axioms canonicalScalar_determinant_nonnegative
#print axioms canonicalScalar_newtonInputs_of_coordinateLaw
