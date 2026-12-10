module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CumulativeBackwardJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LeftAbsorbedCDFPrimitive
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.AbsorbedTailDerivative

/-! The equal-size left-absorption B row uses the full primal and dual CDFs.
The dual upper tail is differentiated only at interior thresholds, so an
actual upper endpoint atom, including one at infinity, is retained. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped Topology Interval NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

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

include R hNull in
/-- The full absorbed CDF has its actual backward jets under no upper
arrival, once Siegmund duality identifies it with the full dual upper tail
and the actual dual killed interior density has the displayed regularity. -/
theorem exists_absorbedCDF_backward_jets_of_no_upper_arrival
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - b x) E hB ℱ hBa hind)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (z : I)
    (hNA : ∀ x : I, P {ω | ∃ L : ℝ≥0, (F.interior x).lifetime ω = (L : WithTop ℝ≥0) ∧
      (x.val : EReal) < (F.interior x).endpoint ω} = 0)
    {phat dphat : ℝ → ℝ → ℝ}
    (hphat : ContinuousOn (uncurry phat) (Ioi 0 ×ˢ I))
    (hdphat : ContinuousOn (uncurry dphat) (Ioi 0 ×ˢ I))
    (hphatn : ∀ t > 0, ∀ x ∈ I, 0 ≤ phat t x)
    (hDhat : ∀ t > 0, ∀ x ∈ I, HasDerivAt (phat t) (dphat t x) x)
    (hDensity : ∀ t > 0, G.kernel R.dual (z,t.toNNReal) =
      volume.withDensity (fun y => ENNReal.ofReal (phat t y)))
    (hDual : ∀ (t : ℝ), 0 < t → ∀ x ∈ I, F.absorbedRealCDF t.toNNReal x z.val =
      ((G.interior z).absorbedLaw t.toNNReal).real (Ici (x : EReal))) :
    let U (t x : ℝ) := F.absorbedRealCDF t.toNNReal x z.val
    ∃ J : C12JetsOn (Ioi 0 ×ˢ I) U, ∀ t > 0, ∀ x ∈ I,
      J.space t x 1 = -phat t x ∧
      J.hessian t x 1 1 = -dphat t x ∧
      J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1 := by
  let U (t x : ℝ) := F.absorbedRealCDF t.toNNReal x z.val
  obtain ⟨hU,hInt⟩ :=
    F.absorbedRealCDF_continuousOn_and_timePrimitive_of_no_upper_arrival R hNull hc hk hNA z.property
  have hD (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (U t) (-phat t x) x := by
    have hC : ContinuousOn (phat t) I :=
      hphat.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨ht,hy⟩)
    exact G.hasDerivAt_of_eqOn_absorbedLaw_Ici R.dual (fun N _ hN => hNull N hN) z
      (Real.toNNReal_pos.mpr ht) (phat t) (hDensity t ht) hC (hphatn t ht)
      (fun _ hy => hDual t ht _ hy) hx
  exact exists_cumulative_backward_jets_of_spatial_derivatives R isOpen_Ioi (ordConnected_Ioi (a := (0 : ℝ)))
    hU hphat hdphat hD hDhat hInt

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
