module

public import InterlacingDiffusions.Analysis.ScalarTimePrimitiveJets
public import InterlacingDiffusions.Analysis.ScalarCDFDerivative
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeSmoothedJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryConservativeExhaustionSiegmund

/-! The B-entry source row is differentiated by actual Siegmund duality in
space and the actual killed time-primitive identity in time. All time
integration is over a finite interval of positive times. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped Topology Interval NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The actual time primitive recovers the cumulative row's time jet from
its two continuous spatial derivatives. -/
theorem exists_cumulative_backward_jets_of_spatial_derivatives
    {a b : ℝ → ℝ} {I S : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (hS : IsOpen S) (hSC : OrdConnected S)
    {U phat dphat : ℝ → ℝ → ℝ}
    (hU : ContinuousOn (uncurry U) (S ×ˢ I))
    (hphat : ContinuousOn (uncurry phat) (S ×ˢ I))
    (hdphat : ContinuousOn (uncurry dphat) (S ×ˢ I))
    (hD : ∀ t ∈ S, ∀ x ∈ I, HasDerivAt (U t) (-phat t x) x)
    (hDhat : ∀ t ∈ S, ∀ x ∈ I, HasDerivAt (phat t) (dphat t x) x)
    (hInt : ∀ s ∈ S, ∀ t ∈ S, s ≤ t →
      EqOn (scalarDiffusionGenerator a b (fun y => ∫ r in s..t, U r y))
        (fun y => U t y - U s y) I) :
    ∃ J : C12JetsOn (S ×ˢ I) U, ∀ t ∈ S, ∀ x ∈ I,
      J.space t x 1 = -phat t x ∧
      J.hessian t x 1 1 = -dphat t x ∧
      J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1 := by
  let W (t x : ℝ) := a x * (-dphat t x) + b x * (-phat t x)
  have hDD (t : ℝ) (ht : t ∈ S) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (fun y => -phat t y) (-dphat t x) x :=
    (hDhat t ht x hx).neg
  have hTime (t : ℝ) (ht : t ∈ S) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (fun s => U s x) (W t x) t :=
    hasDerivAt_time_of_scalarGenerator_timePrimitive hS hSC R.isOpen a b
      (Ux := fun t x => -phat t x) (Uxx := fun t x => -dphat t x)
      hU hphat.neg hdphat.neg hD hDD R.diffusion.continuousOn R.drift hInt ht hx
  have hW : ContinuousOn (uncurry W) (S ×ˢ I) :=
    (((R.diffusion.continuousOn.comp continuous_snd.continuousOn (fun _ h => h.2))).mul
      hdphat.neg).add ((R.drift.comp continuous_snd.continuousOn (fun _ h => h.2)).mul hphat.neg)
  let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  let LL : (ℝ →L[ℝ] ℝ) ≃L[ℝ] (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toSpanSingletonCLE
  let J : C12JetsOn (S ×ˢ I) U :=
    { time := W
      space := fun t x => L (-phat t x)
      hessian := fun t x => LL (L (-dphat t x))
      continuous_value := hU
      continuous_time := hW
      continuous_space := L.continuous.comp_continuousOn hphat.neg
      continuous_hessian := LL.continuous.comp_continuousOn
        (L.continuous.comp_continuousOn hdphat.neg)
      hasDerivAt_time := fun t x hx => hTime t hx.1 x hx.2
      hasFDerivAt_space := fun t x hx => (hD t hx.1 x hx.2).hasFDerivAt
      hasFDerivAt_hessian := fun t x hx =>
        ((L.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt x (hDD t hx.1 x hx.2)).hasFDerivAt }
  refine ⟨J,fun t _ x _ => ?_⟩
  simp [J,W,L,LL]

/-- A cumulative row identified with a full dual upper tail has classical
backward jets when its actual time primitive satisfies the Poisson equation
and the dual terminal density and its first derivative are continuous. -/
theorem exists_cumulative_backward_jets_of_dual_density
    {a b : ℝ → ℝ} {I S : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (hS : IsOpen S) (hSC : OrdConnected S)
    {U phat dphat : ℝ → ℝ → ℝ} (Phat : ℝ → Measure ℝ)
    (hFinite : ∀ t ∈ S, IsFiniteMeasure (Phat t))
    (hU : ContinuousOn (uncurry U) (S ×ˢ I))
    (hphat : ContinuousOn (uncurry phat) (S ×ˢ I))
    (hdphat : ContinuousOn (uncurry dphat) (S ×ˢ I))
    (hphatn : ∀ t ∈ S, ∀ x ∈ I, 0 ≤ phat t x)
    (hDhat : ∀ t ∈ S, ∀ x ∈ I, HasDerivAt (phat t) (dphat t x) x)
    (hDensity : ∀ t ∈ S, (Phat t).restrict I =
      (volume.restrict I).withDensity (fun x => ENNReal.ofReal (phat t x)))
    (hDual : ∀ t ∈ S, ∀ x ∈ I, U t x = (Phat t).real (Ici x))
    (hInt : ∀ s ∈ S, ∀ t ∈ S, s ≤ t →
      EqOn (scalarDiffusionGenerator a b (fun y => ∫ r in s..t, U r y))
        (fun y => U t y - U s y) I) :
    ∃ J : C12JetsOn (S ×ˢ I) U, ∀ t ∈ S, ∀ x ∈ I,
      J.space t x 1 = -phat t x ∧
      J.hessian t x 1 1 = -dphat t x ∧
      J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1 := by
  have hD (t : ℝ) (ht : t ∈ S) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (U t) (-phat t x) x := by
    let : IsFiniteMeasure (Phat t) := hFinite t ht
    have hC : ContinuousOn (phat t) I :=
      hphat.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨ht,hy⟩)
    exact hasDerivAt_of_eqOn_full_tail (Phat t) I R.isOpen (phat t) (U t)
      (hDensity t ht) hC (hphatn t ht) (hDual t ht) hx
  exact exists_cumulative_backward_jets_of_spatial_derivatives R hS hSC
    hU hphat hdphat hD hDhat hInt

namespace LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

include hNull in
/-- Actual killed CDF rows have continuous backward jets once their full
Siegmund partner has the stated interior terminal density and derivative.
This requires no speed-L² assumption on the CDF indicator. -/
theorem exists_killedCDF_backward_jets_of_dual_density
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (z : ℝ)
    {phat dphat : ℝ → ℝ → ℝ} (Phat : ℝ → Measure ℝ)
    (hFinite : ∀ t > 0, IsFiniteMeasure (Phat t))
    (hphat : ContinuousOn (uncurry phat) (Ioi 0 ×ˢ I))
    (hdphat : ContinuousOn (uncurry dphat) (Ioi 0 ×ˢ I))
    (hphatn : ∀ t > 0, ∀ x ∈ I, 0 ≤ phat t x)
    (hDhat : ∀ t > 0, ∀ x ∈ I, HasDerivAt (phat t) (dphat t x) x)
    (hDensity : ∀ t > 0, (Phat t).restrict I =
      (volume.restrict I).withDensity (fun x => ENNReal.ofReal (phat t x)))
    (hDual : ∀ t > 0, ∀ x ∈ I,
      (F.realTimeKernel R t.toNNReal x).real (Iic z) = (Phat t).real (Ici x)) :
    let U (t x : ℝ) := (F.realTimeKernel R t.toNNReal x).real (Iic z)
    ∃ J : C12JetsOn (Ioi 0 ×ˢ I) U, ∀ t > 0, ∀ x ∈ I,
      J.space t x 1 = -phat t x ∧
      J.hessian t x 1 1 = -dphat t x ∧
      J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1 := by
  let U (t x : ℝ) := (F.realTimeKernel R t.toNNReal x).real (Iic z)
  let g : ℝ → ℝ := (Iic z).indicator 1
  have hg : Measurable g := measurable_const.indicator measurableSet_Iic
  have hG (x : ℝ) : ‖g x‖ ≤ 1 := by
    by_cases hx : x ∈ Iic z <;> simp [g,hx]
  have hU : ContinuousOn (uncurry U) (Ioi 0 ×ˢ I) := by
    have h := F.continuousOn_realTimeKernel_bounded_posTime R hNull g hg 1 hG
    exact h.congr (fun _ _ => (integral_indicator_one measurableSet_Iic).symm)
  have hInt (s : ℝ) (hs : 0 < s) (t : ℝ) (_ht : 0 < t) (hst : s ≤ t) :
      EqOn (scalarDiffusionGenerator a b (fun y => ∫ r in s..t, U r y))
        (fun y => U t y - U s y) I := by
    have H := (F.timeAverage_cumulative_kernel_poisson R hNull hc hk z
      (Real.toNNReal_pos.mpr hs) (Real.toNNReal_mono hst)).2
    simpa only [U, Real.coe_toNNReal s hs.le, Real.coe_toNNReal t (hs.le.trans hst),
      intervalIntegral.integral_of_le hst] using H
  exact exists_cumulative_backward_jets_of_dual_density R isOpen_Ioi (ordConnected_Ioi (a := (0 : ℝ)))
    Phat hFinite hU hphat hdphat hphatn hDhat hDensity hDual hInt

include hNull in
/-- Actual conservative primal and dual lifetime rows give the full
Siegmund identity used in the backward CDF jets. The premises of
nonarrival refer to the actual paths. -/
theorem exists_conservativeCDF_backward_jets
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - b x) E hB ℱ hBa hind)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (z : I)
    (hF : ∀ x : I, ∀ᵐ ω ∂P, (F.interior x).lifetime ω = ⊤)
    (hG : ∀ᵐ ω ∂P, (G.interior z).lifetime ω = ⊤)
    {phat dphat : ℝ → ℝ → ℝ}
    (hphat : ContinuousOn (uncurry phat) (Ioi 0 ×ˢ I))
    (hdphat : ContinuousOn (uncurry dphat) (Ioi 0 ×ˢ I))
    (hphatn : ∀ t > 0, ∀ x ∈ I, 0 ≤ phat t x)
    (hDhat : ∀ t > 0, ∀ x ∈ I, HasDerivAt (phat t) (dphat t x) x)
    (hDensity : ∀ t > 0, G.kernel R.dual (z,t.toNNReal) =
      volume.withDensity (fun x => ENNReal.ofReal (phat t x))) :
    let U (t x : ℝ) := (F.realTimeKernel R t.toNNReal x).real (Iic z.val)
    ∃ J : C12JetsOn (Ioi 0 ×ˢ I) U, ∀ t > 0, ∀ x ∈ I,
      J.space t x 1 = -phat t x ∧
      J.hessian t x 1 1 = -dphat t x ∧
      J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1 := by
  let Phat (t : ℝ) := G.kernel R.dual (z,t.toNNReal)
  have hMass (t : ℝ) : IsFiniteMeasure (Phat t) :=
    ⟨(G.kernel_mass_le_one R.dual (z,t.toNNReal)).trans_lt ENNReal.one_lt_top⟩
  have hDensity' (t : ℝ) (ht : 0 < t) :
      (Phat t).restrict I = (volume.restrict I).withDensity (fun x => ENNReal.ofReal (phat t x)) := by
    dsimp [Phat]
    rw [hDensity t ht,restrict_withDensity R.isOpen.measurableSet]
  have hDual (t : ℝ) (_ : 0 < t) (x : ℝ) (hx : x ∈ I) :
      (F.realTimeKernel R t.toNNReal x).real (Iic z.val) = (Phat t).real (Ici x) := by
    have hE : F.realTimeKernel R t.toNNReal x = F.kernel R (⟨x,hx⟩,t.toNNReal) :=
      F.realStartKernel_apply_of_mem R (x,t.toNNReal) hx
    rw [hE]
    exact lifetime_siegmund_of_nonarrival F G R hc (fun N _ hN => hNull N hN)
      ⟨x,hx⟩ z (hF ⟨x,hx⟩) hG t.toNNReal
  exact F.exists_killedCDF_backward_jets_of_dual_density R hNull hc hk z.val Phat
    (fun t _ => hMass t) hphat hdphat hphatn hDhat hDensity' hDual

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
