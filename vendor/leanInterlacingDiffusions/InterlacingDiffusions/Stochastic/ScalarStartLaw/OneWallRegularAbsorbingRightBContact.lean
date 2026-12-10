module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightContactFlux
public import InterlacingDiffusions.Stochastic.FellerOneWallNonarrival

/-! The actual absorbed upper-wall cumulative is continuous at its
physical zero starting value. Thus the literal B row itself has the
incident contact derivative supplied by the same actual D row. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 500000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "mhat" => scalarScaleDensity a b c k

local notation "kd" => 1/(a c*k)
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd

include Y R R' D' hd hNull hc hk q₀ hN in
/-- The actual full primal cumulative has its physical absorbing-right
value zero and is continuous from the closed physical side. -/
theorem regularAbsorbingRight_actualCDF_continuousWithinAt_wall
    {t : ℝ≥0} (ht : 0 < t) (z : I) :
    X.absorbedRealCDF t wall z.val = 0 ∧
      ContinuousWithinAt (fun x => X.absorbedRealCDF t x z.val) (Iic wall) wall := by
  have hXwall : X.absorbedRealCDF t wall z.val = 0 := by
    simp [LifetimeScalarKernelFamily.absorbedRealCDF,D'.endpoint_outside]
  let Y₀ := Y.actual ⟨z.val,mem_insert_of_mem wall z.property⟩
  have hAbs : Measurable (Y₀.absorbedPath t) :=
    Y₀.absorbedPath_jointlyMeasurable.comp (measurable_prodMk_left (x := t))
  have hSigma := regularAbsorbing_oneWall_dual_oppositeSigma (isLower := false) R R' hd hc hk q₀ hN
  have hAlive := Y₀.lifetime_eq_top_ae_of_opposite_fellerSigma_eq_top R' D' hc hkd q₀.property hSigma
  have hSupport : ∀ᵐ ω ∂P, Y₀.absorbedPath t ω ∈ Iic (wall : EReal) := by
    filter_upwards [hAlive,Y₀.path_mem_before_lifetime] with ω hA hMem
    have ht' : (t : WithTop ℝ≥0) < Y₀.lifetime ω := hA ▸ WithTop.coe_lt_top t
    change Y₀.absorbedPath t ω ≤ (wall : EReal)
    rw [ScalarOneWallFamily.absorbedPath,ite_eq_left ht']
    apply EReal.coe_le_coe
    rcases hMem t ht' with hw | hi
    · exact hw.le
    · exact (W.strict_side_of_mem R'.ordConnected D'.endpoint_outside hi).le
  have hMass : (Y₀.absorbedLaw t) (Iic (wall : EReal)) = 1 := by
    rw [ScalarOneWallFamily.absorbedLaw,Measure.map_apply hAbs measurableSet_Iic]
    exact (mem_ae_iff_prob_eq_one (hAbs measurableSet_Iic)).mp hSupport
  have hRealMass : (Y₀.absorbedLaw t).real (Iic (wall : EReal)) = 1 := by
    simp [Measure.real,hMass]
  have hCont : ContinuousAt (fun x : ℝ => (Y₀.absorbedLaw t).real (Iic (x : EReal))) wall := by
    have hc := Y₀.absorbedLaw_real_Iic_continuousAt R' D' ht (mem_insert wall I)
    exact hc.comp (continuous_const.prodMk continuous_id).continuousAt
  refine ⟨hXwall,?_⟩
  change Tendsto (fun x => X.absorbedRealCDF t x z.val) (𝓝[Iic wall] wall) (𝓝 (X.absorbedRealCDF t wall z.val))
  rw [hXwall]
  have hLimit : Tendsto (fun x : ℝ => 1-(Y₀.absorbedLaw t).real (Iic (x : EReal)))
      (𝓝[Iic wall] wall) (𝓝 (0 : ℝ)) := by
    have hNeg : ContinuousAt (fun x : ℝ => 1-(Y₀.absorbedLaw t).real (Iic (x : EReal))) wall :=
      continuousAt_const.sub hCont
    simpa only [hRealMass,sub_self] using (hNeg.continuousWithinAt (s := Iic wall)).tendsto
  apply hLimit.congr'
  have hNear : Ioi (W.cutoff 0) ∈ 𝓝[Iic wall] wall := nhdsWithin_le_nhds (Ioi_mem_nhds (W.wall_gap 0))
  filter_upwards [hNear,self_mem_nhdsWithin] with x hx hxLe
  by_cases hxWall : x = wall
  · subst x
    simp only [hXwall,hRealMass,sub_self]
  · have hxI : x ∈ I := W.inside 0 ⟨(show W.cutoff 0 < x from hx).le,lt_of_le_of_ne hxLe hxWall⟩
    have hEq := regularAbsorbing_oneWall_absorbedRealCDF_complement X Y R R' D' hd hNull hc hk q₀ hN ht ⟨x,hxI⟩ z
    rw [Y.absorbedRealCDF_apply (mem_insert_of_mem wall z.property)] at hEq
    exact hEq.symm

include R D G Y R' D' hd hNull hc hk hbd hρ hNoise q₀ u v huv hN in
/-- The literal actual B row has the physical incident-contact derivative
with the same actual reflected D density; no B-continuity premise remains. -/
theorem regularAbsorbingRight_actualB_inwardDerivative_eq_D
    {t : ℝ≥0} (ht : 0 < t) (z : I) (n : ℕ) (shift : ℝ) :
    HasDerivWithinAt (fun x => mhat z.val * (X.absorbedRealCDF t x z.val-shift))
      (-(mhat wall)*phat t u v wall z.val) (Iic wall) wall := by
  apply regularAbsorbingRight_BEntry_inwardDerivative_eq_D X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
    q₀ u v huv hN ht z n shift _ (fun _ _ => rfl)
  exact ((regularAbsorbingRight_actualCDF_continuousWithinAt_wall X Y R R' D' hd hNull hc hk q₀ hN ht z).2.sub_const shift).const_mul _

end InterlacingDiffusions.Stochastic.ScalarStartLaw
