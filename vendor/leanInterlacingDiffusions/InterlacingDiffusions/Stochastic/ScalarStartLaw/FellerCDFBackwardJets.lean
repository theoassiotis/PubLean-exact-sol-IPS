module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.AbsorbedCDFBackwardJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerNonregularSiegmund

/-! The actual B cumulative row in the nonregular physical endpoint
orientations of Propositions 5.4 and 5.5. -/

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

include hNull in
/-- No regular lower wall and an inaccessible upper end suffice for the
literal cumulative backward jets, once the actual dual interior density
has continuous terminal derivatives. Primal lower and dual upper atoms
remain in the full CDFs. -/
theorem exists_absorbedCDF_backward_jets_of_feller_ends
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - b x) E hB ℱ hBa hind)
    (hc : c ∈ I) {k q : ℝ} (hk : 0 < k) (hq : q ∈ I) (z : I)
    (hLower : scalarFellerLowerSigma a b I c k q = ⊤ ∨ scalarFellerLowerN a b I c k q = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k q = ⊤)
    {phat dphat : ℝ → ℝ → ℝ}
    (hphat : ContinuousOn (uncurry phat) (Ioi 0 ×ˢ I))
    (hdphat : ContinuousOn (uncurry dphat) (Ioi 0 ×ˢ I))
    (hphatn : ∀ t > 0, ∀ x ∈ I, 0 ≤ phat t x)
    (hDhat : ∀ t > 0, ∀ x ∈ I, HasDerivAt (phat t) (dphat t x) x)
    (hDensity : ∀ t > 0, G.kernel R.dual (z,t.toNNReal) =
      volume.withDensity (fun y => ENNReal.ofReal (phat t y))) :
    let U (t x : ℝ) := F.absorbedRealCDF t.toNNReal x z.val
    ∃ J : C12JetsOn (Ioi 0 ×ˢ I) U, ∀ t > 0, ∀ x ∈ I,
      J.space t x 1 = -phat t x ∧
      J.hessian t x 1 1 = -dphat t x ∧
      J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1 := by
  have hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N :=
    fun N _ hN => hNull N hN
  refine F.exists_absorbedCDF_backward_jets_of_no_upper_arrival R hNull G hc hk z
    (fun x => (F.interior x).upper_endpoint_measure_zero_of_fellerSigma_eq_top hnull R hc hk hq hUpper)
    hphat hdphat hphatn hDhat hDensity ?_
  intro t ht x hx
  rw [F.absorbedRealCDF_apply hx]
  exact lifetime_absorbed_siegmund_of_nonregular_feller_ends F G R hc hnull hk hq hLower
    (Or.inl hUpper) ⟨x,hx⟩ z t.toNNReal

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
