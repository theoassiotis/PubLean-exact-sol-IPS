module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.JointFellerCDFBackwardJets
public import InterlacingDiffusions.Analysis.ScalarAffineBackwardJets

/-! The literal B entry for either fixed rank orientation has jointly
continuous backward jets on the compact terminal integration domain. -/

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

include R hNull hc hk in
set_option maxHeartbeats 600000 in
/-- Joint backward jets for the actual B rows of both block conventions.
The fixed rank shift is arbitrary, and the terminal factor is the
normalized source dual speed. -/
theorem exists_actualFellerB_joint_backward_jets
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
    {q : ℝ} (hq : q ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k q = ⊤ ∨ scalarFellerLowerN a b I c k q = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k q = ⊤) (shift : ℝ) :
    let D := Ioi (0 : ℝ) ×ˢ I
    let mhat := scalarSpeedDensity a (fun x => deriv a x-b x) c (1/(a c*k))
    let U (z : I) (t x : ℝ) := mhat z.val * (F.absorbedRealCDF t.toNNReal x z.val-shift)
    ∃ J : ∀ z : I, C12JetsOn D (U z),
      (∀ z t x, (t,x) ∈ D →
        (J z).time t x = a x * (J z).hessian t x 1 1 + b x * (J z).space t x 1) ∧
      ContinuousOn (fun v : (ℝ × ℝ) × I => U v.2 v.1.1 v.1.2) (D ×ˢ univ) ∧
      ContinuousOn (fun v : (ℝ × ℝ) × I => (J v.2).time v.1.1 v.1.2) (D ×ˢ univ) ∧
      ContinuousOn (fun v : (ℝ × ℝ) × I => (J v.2).space v.1.1 v.1.2) (D ×ˢ univ) ∧
      ContinuousOn (fun v : (ℝ × ℝ) × I => (J v.2).hessian v.1.1 v.1.2) (D ×ˢ univ) := by
  let D := Ioi (0 : ℝ) ×ˢ I
  let mhat := scalarSpeedDensity a (fun x => deriv a x-b x) c (1/(a c*k))
  obtain ⟨J,hPDE,hv,ht,hx,hxx⟩ :=
    F.exists_actualFellerCDF_joint_backward_jets R hNull hc hk G hq hLower hUpper
  let K (z : I) := (J z).scalarAffine (mhat z.val) shift
  have hkHat : 0 < 1/(a c*k) := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hm : ContinuousOn (fun v : (ℝ × ℝ) × I => mhat v.2.val) (D ×ˢ univ) :=
    (R.dual.speedDensity_continuousOn hc hkHat).comp
      (continuous_subtype_val.comp continuous_snd).continuousOn (fun u _ => u.2.property)
  refine ⟨K,fun z => (J z).scalarAffine_backward a b (hPDE z) _ _, ?_, ?_, ?_, ?_⟩
  · exact hm.mul (hv.sub (continuousOn_const (c := shift)))
  · exact hm.mul ht
  · exact hm.smul hx
  · exact hm.smul hxx

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
