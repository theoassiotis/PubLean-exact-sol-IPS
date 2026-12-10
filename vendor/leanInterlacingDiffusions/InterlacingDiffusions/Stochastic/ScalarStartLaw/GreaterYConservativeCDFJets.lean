module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYConservativeCDF
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ConservativeLifetimeTailFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerCDFBackwardJets

/-! The full scalar cumulative row has genuine joint backward jets for
opposite unequal sizes. Both primal endpoints may absorb. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped Topology Interval NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

set_option maxHeartbeats 1600000 in
/-- The full source cumulative, including possible endpoint absorption,
satisfies the genuine primal backward equation by flux of the actual
conservative dual. -/
theorem exists_actualCDF_backward_jets_of_both_primalN
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
    {q : ℝ} (hq : q ∈ I) (z : I)
    (hLower : scalarFellerLowerN a b I c k q = ⊤)
    (hUpper : scalarFellerUpperN a b I c k q = ⊤) :
    let U (t x : ℝ) := F.absorbedRealCDF t.toNNReal x z.val
    let hkHat : 0 < 1 / (a c*k) := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
    let phat := actualLifetimeRegularDensityReal G R.dual hNull hc hkHat
    ∃ J : C12JetsOn (Ioi (0 : ℝ) ×ˢ I) U, ∀ t > 0, ∀ x ∈ I,
      J.space t x 1 = -phat t z.val x ∧
      J.hessian t x 1 1 = -deriv (phat t z.val) x ∧
      J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1 := by
  let U (t x : ℝ) := F.absorbedRealCDF t.toNNReal x z.val
  let hkHat : 0 < 1 / (a c*k) := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  let phat := actualLifetimeRegularDensityReal G R.dual hNull hc hkHat
  let p (t x : ℝ) := phat t z.val x
  let dp (t x : ℝ) := deriv (phat t z.val) x
  have hDensity (t : ℝ) (ht : 0 < t) :
      G.kernel R.dual (z,t.toNNReal) = volume.withDensity (fun x => ENNReal.ofReal (p t x)) :=
    ((actualLifetimeRegularDensity_properties G R.dual hNull hc hkHat
      (Real.toNNReal_pos.mpr ht)).1 z).2
  have hNonneg (t : ℝ) (ht : 0 < t) (x : ℝ) (_hx : x ∈ I) : 0 ≤ p t x :=
    (actualLifetimeRegularDensity_properties G R.dual hNull hc hkHat
      (Real.toNNReal_pos.mpr ht)).2.1 z x
  have hDeriv := actualLifetimeRegularDensityReal_terminal_deriv G R.dual hNull hc hkHat z
  have hStart (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (U t) (-p t x) x :=
    actual_absorbedCDF_start_deriv_of_nonregular F G R hNull hc hk hq
      (Or.inr hLower) (Or.inr hUpper) (Real.toNNReal_pos.mpr ht) ⟨x,hx⟩ z
  have hU : ContinuousOn (uncurry U) (Ioi 0 ×ˢ I) :=
    (F.continuousOn_absorbedRealCDF_of_both_primalN G R hNull hc hk hq hLower hUpper).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,z.property⟩)
  apply exists_cumulative_backward_jets_of_spatial_derivatives R isOpen_Ioi (ordConnected_Ioi (a := (0 : ℝ)))
    (U := U) (phat := p) (dphat := dp) hU hDeriv.1 hDeriv.2.1 hStart hDeriv.2.2
  intro s hs t _ hst x hx
  have hs' : 0 < s := hs
  have hsub : Icc s t ⊆ Ioi (0 : ℝ) := fun _ h => hs'.trans_le h.1
  have hspace : (scalarDiffusionGenerator a b (fun y => ∫ r in s..t, U r y)) x =
      ∫ r in s..t, a x * (-dp r x) + b x * (-p r x) :=
    scalarDiffusionGenerator_timeIntegral R.isOpen hst hx a b
      (U := U) (Ux := fun r y => -p r y) (Uxx := fun r y => -dp r y)
      (hU.mono (prod_mono hsub Subset.rfl))
      (hDeriv.1.neg.mono (prod_mono hsub Subset.rfl))
      (hDeriv.2.1.neg.mono (prod_mono hsub Subset.rfl))
      (fun r hr => hStart r (hsub hr))
      (fun r hr y hy => (hDeriv.2.2 r (hsub hr) y hy).neg)
  change scalarDiffusionGenerator a b (fun y => ∫ r in s..t, U r y) x = U t x - U s x
  rw [hspace, show U t x = (G.kernel R.dual (z,t.toNNReal)).real (Ici x) from
    F.absorbedRealCDF_eq_dual_kernel_tail_of_both_primalN G R hNull hc hk hq hLower hUpper ⟨x,hx⟩ z _,
    show U s x = (G.kernel R.dual (z,s.toNNReal)).real (Ici x) from
      F.absorbedRealCDF_eq_dual_kernel_tail_of_both_primalN G R hNull hc hk hq hLower hUpper ⟨x,hx⟩ z _]
  trans ∫ r in s..t, ((deriv a x-b x) - deriv a x) * p r x - a x * dp r x
  · apply intervalIntegral.integral_congr
    intro r _
    ring
  · exact (G.kernel_tail_eq_integral_flux_of_conservative R.dual z
      (dual_lifetime_eq_top_ae_of_both_primalN G R hc hk hq hLower hUpper z) (p := p) (dp := dp)
      hDeriv.1 hDeriv.2.1 hDeriv.2.2 hNonneg hDensity hs hst hx).symm

include R hNull hc hk in
set_option maxHeartbeats 800000 in
/-- The actual scalar cumulative has continuous time, first-space and
second-space jets jointly in the terminal point as well as time and start.
The terminal coordinate is the open state carrier, suitable for compact
integration inside that carrier. -/
theorem exists_actualCDF_joint_backward_jets_of_both_primalN
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
    {q : ℝ} (hq : q ∈ I)
    (hLower : scalarFellerLowerN a b I c k q = ⊤)
    (hUpper : scalarFellerUpperN a b I c k q = ⊤) :
    let D := Ioi (0 : ℝ) ×ˢ I
    let U (z : I) (t x : ℝ) := F.absorbedRealCDF t.toNNReal x z.val
    ∃ J : ∀ z : I, C12JetsOn D (U z),
      (∀ z t x, (t,x) ∈ D →
        (J z).time t x = a x * (J z).hessian t x 1 1 + b x * (J z).space t x 1) ∧
      ContinuousOn (fun v : (ℝ × ℝ) × I => U v.2 v.1.1 v.1.2) (D ×ˢ univ) ∧
      ContinuousOn (fun v : (ℝ × ℝ) × I => (J v.2).time v.1.1 v.1.2) (D ×ˢ univ) ∧
      ContinuousOn (fun v : (ℝ × ℝ) × I => (J v.2).space v.1.1 v.1.2) (D ×ˢ univ) ∧
      ContinuousOn (fun v : (ℝ × ℝ) × I => (J v.2).hessian v.1.1 v.1.2) (D ×ˢ univ) := by
  let D := Ioi (0 : ℝ) ×ˢ I
  let U (z : I) (t x : ℝ) := F.absorbedRealCDF t.toNNReal x z.val
  let hkHat : 0 < 1/(a c*k) := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  let phat := actualLifetimeRegularDensityReal G R.dual hNull hc hkHat
  let v₁ (r : (ℝ × ℝ) × I) := -phat r.1.1 r.2.val r.1.2
  let v₂ (r : (ℝ × ℝ) × I) := -deriv (phat r.1.1 r.2.val) r.1.2
  let J (z : I) : C12JetsOn D (U z) :=
    (F.exists_actualCDF_backward_jets_of_both_primalN R hNull hc hk G hq z hLower hUpper).choose
  have hJ (z : I) (t x : ℝ) (htx : (t,x) ∈ D) :
      (J z).space t x 1 = v₁ ((t,x),z) ∧ (J z).hessian t x 1 1 = v₂ ((t,x),z) ∧
      (J z).time t x = a x * (J z).hessian t x 1 1 + b x * (J z).space t x 1 :=
    (F.exists_actualCDF_backward_jets_of_both_primalN R hNull hc hk G hq z hLower hUpper).choose_spec
      t htx.1 x htx.2
  have hPDE (z : I) (t x : ℝ) (htx : (t,x) ∈ D) :
      (J z).time t x = a x * (J z).hessian t x 1 1 + b x * (J z).space t x 1 :=
    (hJ z t x htx).2.2
  have hv : ContinuousOn (fun v : (ℝ × ℝ) × I => U v.2 v.1.1 v.1.2) (D ×ˢ univ) := by
    exact (F.continuousOn_absorbedRealCDF_of_both_primalN G R hNull hc hk hq hLower hUpper).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun v hv => ⟨hv.1,v.2.property⟩)
  let e (r : (ℝ × ℝ) × I) : (ℝ × ℝ) × ℝ := ((r.1.1,r.2.val),r.1.2)
  have he : Continuous e :=
    ((continuous_fst.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)
  have hmaps : MapsTo e (D ×ˢ univ) (D ×ˢ I) :=
    fun r hr => ⟨⟨hr.1.1,r.2.property⟩,hr.1.2⟩
  have hP := actualLifetimeRegularDensityReal_joint_terminal_deriv G R.dual hNull hc hkHat
  have hv₁ : ContinuousOn v₁ (D ×ˢ univ) := (hP.1.comp he.continuousOn hmaps).neg
  have hv₂ : ContinuousOn v₂ (D ×ˢ univ) := (hP.2.comp he.continuousOn hmaps).neg
  have hcoeff : MapsTo (fun r : (ℝ × ℝ) × I => r.1.2) (D ×ˢ univ) I :=
    fun _ h => h.1.2
  have hStart : Continuous (fun r : (ℝ × ℝ) × I => r.1.2) := continuous_snd.comp continuous_fst
  have ha := R.diffusion.continuousOn.comp hStart.continuousOn hcoeff
  have hb := R.drift.comp hStart.continuousOn hcoeff
  have hTime : ContinuousOn (fun r : (ℝ × ℝ) × I => (J r.2).time r.1.1 r.1.2) (D ×ˢ univ) := by
    apply ((ha.mul hv₂).add (hb.mul hv₁)).congr
    intro r hr
    obtain ⟨h₁,h₂,h₃⟩ := hJ r.2 r.1.1 r.1.2 hr.1
    change (J r.2).time r.1.1 r.1.2 =
      a r.1.2 * v₂ ((r.1.1,r.1.2),r.2) + b r.1.2 * v₁ ((r.1.1,r.1.2),r.2)
    rw [h₃,h₂,h₁]
  let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  let LL : (ℝ →L[ℝ] ℝ) ≃L[ℝ] (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toSpanSingletonCLE
  have hL (X : ℝ →L[ℝ] ℝ) : L (X 1) = X := L.apply_symm_apply X
  have hLL (X : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) : LL (X 1) = X := LL.apply_symm_apply X
  refine ⟨J,hPDE,hv,hTime,?_,?_⟩
  · apply (L.continuous.comp_continuousOn hv₁).congr
    intro r hr
    change (J r.2).space r.1.1 r.1.2 = L (v₁ ((r.1.1,r.1.2),r.2))
    rw [← (hJ r.2 r.1.1 r.1.2 hr.1).1,hL]
  · apply (LL.continuous.comp_continuousOn (L.continuous.comp_continuousOn hv₂)).congr
    intro r hr
    change (J r.2).hessian r.1.1 r.1.2 = LL (L (v₂ ((r.1.1,r.1.2),r.2)))
    rw [← (hJ r.2 r.1.1 r.1.2 hr.1).2.1,hL,hLL]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
