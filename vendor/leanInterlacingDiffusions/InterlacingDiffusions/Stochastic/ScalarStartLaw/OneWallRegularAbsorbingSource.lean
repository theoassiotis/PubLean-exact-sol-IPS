module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallReverseAbsorbedBackward
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSiegmundReverse

/-! Actual scalar B inputs for the one-regular-absorbing cases of
(10)–(11), arXiv:1607.07182v3. The primal drift is the original source
coefficient. The reflected dual uses its (BC+) finite extension; no
boundary value of the formal derivative is assumed. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 500000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall} {E : ScalarInteriorExhaustion I c}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hN : if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤
    else scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "kd" => (1/(a c*k))
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "Dom" => (Ioi (0 : ℝ) ×ˢ I)

include R R' hd hc hk q₀ hN in
/-- Source natural/exit nonentrance of the original primal makes its
actual reflected dual conservative at the opposite nonregular endpoint. -/
theorem regularAbsorbing_oneWall_dual_oppositeSigma :
    if isLower then scalarFellerUpperSigma a d I c kd q₀.val = ⊤
      else scalarFellerLowerSigma a d I c kd q₀.val = ⊤ := by
  have hFeller := R'.fellerTests_eq_of_eqOn_drift hd (k := kd) hc q₀.property
  cases isLower
  · exact (hFeller.1.trans (R.dual_fellerLowerSigma_eq_lowerN hc hk q₀.property)).trans hN
  · exact (hFeller.2.1.trans (R.dual_fellerUpperSigma_eq_upperN hc hk q₀.property)).trans hN

include R R' D' hd hNull hc hk q₀ hN in
/-- The original primal's full CDF, with all absorption mass, is the
complement of the actual reflected dual CDF for either regular wall. -/
theorem regularAbsorbing_oneWall_absorbedRealCDF_complement
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    X.absorbedRealCDF t x.val y.val = 1-Y.absorbedRealCDF t y.val x.val := by
  let Y₀ := Y.actual ⟨y.val,mem_insert_of_mem wall y.property⟩
  let μ := Y₀.absorbedLaw t
  have hm : Measurable (Y₀.absorbedPath t) :=
    Y₀.absorbedPath_jointlyMeasurable.comp (measurable_prodMk_left (x := t))
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hAtom : μ {(x.val : EReal)} = 0 :=
    Y₀.absorbedLaw_singleton_of_mem R' D' ht (mem_insert_of_mem wall x.property)
  have hMass := scalar_measureReal_Iic_add_Ici_of_no_atom μ (x.val : EReal) measurableSet_Ici hAtom
  have hDual := regularAbsorbing_oneWall_siegmund_of_opposite_nonregular_noYW (X.interior x) Y₀ R D' hd
    (fun N _ h => hNull N h) hc hk q₀.property (Or.inr hN) x.property y.property t
  rw [X.absorbedRealCDF_apply x.property,Y.absorbedRealCDF_apply (mem_insert_of_mem wall y.property)]
  change ((X.interior x).absorbedLaw t).real (Iic (y.val : EReal)) = 1-μ.real (Iic (x.val : EReal))
  change ((X.interior x).absorbedLaw t).real (Iic (y.val : EReal)) = μ.real (Ici (x.val : EReal)) at hDual
  linarith only [hMass,hDual]

include Y G R R' D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hN in
/-- The original source B row has genuine jointly continuous backward
time/space jets. Only the (R), (BC+) reflecting extension, YW,
and the source nonregular endpoint test are used. -/
theorem exists_regularAbsorbing_oneWall_absorbedRealCDF_joint_backward_jets :
    let U (z : I) (t x : ℝ) := X.absorbedRealCDF t.toNNReal x z.val
    ∃ J : C12JointFamilyOn Dom U, ∀ z t x, (t,x) ∈ Dom →
      (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1 := by
  have hSigma := regularAbsorbing_oneWall_dual_oppositeSigma R R' hd hc hk q₀ hN
  obtain ⟨J,hJ⟩ := Y.exists_reverse_absorbedRealCDF_joint_backward_jets G R' D' hNull hc hkd
    L hbd hρ hNoise q₀ u v huv hSigma
  let U (z : I) (t x : ℝ) := X.absorbedRealCDF t.toNNReal x z.val
  have hEq (z : I) : EqOn
      (uncurry (fun t x => G.absorbedRealCDF t.toNNReal x z.val)) (uncurry (U z)) Dom := by
    intro w hw
    change G.absorbedRealCDF w.1.toNNReal w.2 z.val = X.absorbedRealCDF w.1.toNNReal w.2 z.val
    rw [regularAbsorbing_oneWall_absorbedRealCDF_complement X Y R R' D' hd hNull hc hk q₀ hN
      (Real.toNNReal_pos.mpr hw.1) ⟨w.2,hw.2⟩ z,
      Y.reverse_absorbedRealCDF_eq_one_sub G hNull R' D' L hbd hρ hNoise hc hkd q₀.property
        (Or.inl hSigma) (Real.toNNReal_pos.mpr hw.1) ⟨w.2,hw.2⟩ z]
  refine ⟨J.congr (isOpen_Ioi.prod R.isOpen) hEq,?_⟩
  intro z t x h
  change (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1
  have hDouble : deriv a x-d x = b x := by rw [hd h.2]; ring
  simpa only [hDouble] using hJ z t x h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
