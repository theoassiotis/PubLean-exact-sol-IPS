module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerCDFBackwardJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeCDF

/-! Joint threshold continuity of the actual nonregular cumulative rows
and their backward jets, as needed for compact terminal integration. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped Topology NNReal ENNReal ProbabilityTheory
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

include R hNull in
/-- Under upper nonarrival, the full absorbed CDF is jointly continuous in
positive time, interior start, and interior terminal threshold. The proof
uses the complement of the actual killed tail. -/
theorem continuousOn_absorbedRealCDF_of_no_upper_arrival
    (hNA : ∀ x : I, P {ω | ∃ L : ℝ≥0, (F.interior x).lifetime ω = (L : WithTop ℝ≥0) ∧
      (x.val : EReal) < (F.interior x).endpoint ω} = 0) :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ => F.absorbedRealCDF q.1.1.toNNReal q.1.2 q.2)
      ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) := by
  let D : Set ((ℝ × ℝ) × ℝ) := (Ioi (0 : ℝ) ×ˢ I) ×ˢ I
  let T := {t : ℝ≥0 // 0 < t}
  let e (q : D) : (I × T) × ℝ :=
    ((⟨q.val.1.2,q.property.1.2⟩,⟨q.val.1.1.toNNReal,Real.toNNReal_pos.mpr q.property.1.1⟩),q.val.2)
  have he : Continuous e := by
    apply Continuous.prodMk _ (continuous_snd.comp continuous_subtype_val)
    apply Continuous.prodMk
    · exact ((continuous_snd.comp continuous_fst).comp continuous_subtype_val).subtype_mk _
    · exact (continuous_real_toNNReal.comp ((continuous_fst.comp continuous_fst).comp
        continuous_subtype_val)).subtype_mk _
  let A (q : D) := (F.kernel R ((e q).1.1,(e q).1.2.val)).real (Iic q.val.2)
  have hA : Continuous A := (F.continuous_cumulative_kernel_posTime R hNull).comp he
  let M (p : ℝ × ℝ) := (F.realTimeKernel R p.1.toNNReal p.2).real univ
  have hM : ContinuousOn M (Ioi (0 : ℝ) ×ˢ I) := by
    have H := F.continuousOn_realTimeKernel_bounded_posTime R hNull (fun _ => (1 : ℝ))
      measurable_const 1 (fun _ => le_of_eq norm_one)
    exact H.congr (fun _ _ => by simp only [M,integral_const,smul_eq_mul,mul_one])
  have hP : Continuous (fun q : D => M q.val.1) :=
    hM.comp_continuous (continuous_fst.comp continuous_subtype_val) (fun q => q.property.1)
  have hEq : (fun q : D => 1-M q.val.1+A q) =
      fun q : D => F.absorbedRealCDF q.val.1.1.toNNReal q.val.1.2 q.val.2 := by
    funext q
    let K := F.realTimeKernel R q.val.1.1.toNNReal q.val.1.2
    let : IsFiniteMeasure K :=
      ⟨(F.realStartKernel_mass_le_one R (q.val.1.2,q.val.1.1.toNNReal)).trans_lt ENNReal.one_lt_top⟩
    have hEqK : K = F.kernel R ((e q).1.1,(e q).1.2.val) :=
      F.realStartKernel_apply_of_mem R (q.val.1.2,q.val.1.1.toNNReal) q.property.1.2
    rw [F.absorbedRealCDF_eq_one_sub_integral_Ioi_of_no_upper_arrival R hNull hNA
      q.property.2 q.property.1.2,integral_indicator_one measurableSet_Ioi]
    change 1-K.real univ+A q = 1-K.real (Ioi q.val.2)
    rw [← compl_Iic,measureReal_compl measurableSet_Iic]
    change 1-K.real univ+(F.kernel R ((e q).1.1,(e q).1.2.val)).real (Iic q.val.2) =
      1-(K.real univ-K.real (Iic q.val.2))
    rw [← hEqK]
    ring
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun q : D => F.absorbedRealCDF q.val.1.1.toNNReal q.val.1.2 q.val.2)
  exact hEq ▸ (continuous_const.sub hP).add hA

include R hNull hc hk in
set_option maxHeartbeats 800000 in
/-- The actual scalar cumulative has continuous time, first-space and
second-space jets jointly in the terminal point as well as time and start.
The terminal coordinate is the open state carrier, suitable for compact
integration inside that carrier. -/
theorem exists_actualFellerCDF_joint_backward_jets
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
    {q : ℝ} (hq : q ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k q = ⊤ ∨ scalarFellerLowerN a b I c k q = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k q = ⊤) :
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
    (F.exists_actualFellerCDF_backward_jets R hNull hc hk G hq z hLower hUpper).choose
  have hJ (z : I) (t x : ℝ) (htx : (t,x) ∈ D) :
      (J z).space t x 1 = v₁ ((t,x),z) ∧ (J z).hessian t x 1 1 = v₂ ((t,x),z) ∧
      (J z).time t x = a x * (J z).hessian t x 1 1 + b x * (J z).space t x 1 :=
    (F.exists_actualFellerCDF_backward_jets R hNull hc hk G hq z hLower hUpper).choose_spec
      t htx.1 x htx.2
  have hPDE (z : I) (t x : ℝ) (htx : (t,x) ∈ D) :
      (J z).time t x = a x * (J z).hessian t x 1 1 + b x * (J z).space t x 1 :=
    (hJ z t x htx).2.2
  have hv : ContinuousOn (fun v : (ℝ × ℝ) × I => U v.2 v.1.1 v.1.2) (D ×ˢ univ) := by
    have hNA (x : I) : P {ω | ∃ L : ℝ≥0, (F.interior x).lifetime ω = (L : WithTop ℝ≥0) ∧
        (x.val : EReal) < (F.interior x).endpoint ω} = 0 :=
      (F.interior x).upper_endpoint_measure_zero_of_fellerSigma_eq_top
        (fun N _ hN => hNull N hN) R hc hk hq hUpper
    exact (F.continuousOn_absorbedRealCDF_of_no_upper_arrival R hNull hNA).comp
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
