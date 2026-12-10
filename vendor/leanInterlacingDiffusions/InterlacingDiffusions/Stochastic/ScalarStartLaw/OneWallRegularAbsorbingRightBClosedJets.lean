module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightBContact
public import InterlacingDiffusions.Stochastic.C12RegularBlockRowFamily
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightPrimitiveJets

/-! Closed absorbing-wall backward jets for the primal cumulative B row. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 550000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

private theorem reflected_flux_to_primal {a b m g gx : ℝ} (ha : a ≠ 0) :
    -(a*m*gx) = a*(-(-(b/a)*m*g + m*gx)) + b*(-(m*g)) := by
  field_simp [ha]
  ring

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

include R D G Y R' D' hd hNull hc hk hbd hρ hNoise q₀ u v huv hN in
/-- Positive-time jets of the actual primal inclusive CDF, with its
physical value zero at the regular absorbing right wall. -/
theorem exists_regularAbsorbingRight_absorbedCDF_closed_backward_jets (n : ℕ) :
    ∃ U : I → ℝ → ℝ → ℝ,
      (∀ z t, 0 < t → EqOn (U z t) (fun x => X.absorbedRealCDF t.toNNReal x z.val)
        (Icc (W.lower n) (W.upper n))) ∧
      ∃ J : C12JointFamilyOn
          (Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval false wall (W.cutoff n)) U,
        (∀ z t, 0 < t → ∀ x ∈ Icc (W.lower n) (W.upper n),
          (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1) ∧
        (∀ z t, 0 < t → U z t wall = 0 ∧ (J.jets z).time t wall = 0) := by
  let r := W.cutoff n
  let S := Ioi (0 : ℝ)
  let K := Icc r (2*wall-r)
  let Q := S ×ˢ K
  have hlr : r < wall := W.wall_gap n
  have hwK : wall ∈ K := ⟨hlr.le,by change wall ≤ 2*wall-r; linarith⟩
  obtain ⟨j,hj⟩ := W.exists_strictly_larger_chart n
  obtain ⟨i,hi⟩ := W.covers c hc
  let m := max i j
  have hrr : W.cutoff m < r :=
    (W.ordered j m (le_max_right _ _)).trans_lt (show W.cutoff j < r from hj.2)
  have hcm : W.cutoff m < c :=
    (W.ordered i m (le_max_left _ _)).trans_lt (show W.cutoff i < c from hi)
  have hSide (x : ℝ) (hx : x ∈ I) : x < wall :=
    W.strict_side_of_mem R.ordConnected D.endpoint_outside hx
  obtain ⟨M,Rext,hM,hRext,hMphys,hRphys,hDxM⟩ := exists_regularAbsorbingRight_scaleContinuation R D
    (W.wall_gap m).le (W.chart_subset m) (c := c) (k := k) ⟨hcm.le,(hSide c hc).le⟩
  let kd := 1/(a c*k)
  have hkd : 0 < kd := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hEndD := regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hN
  let phat := Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd
  let Adual := oneWallReflectedDEntry Y G R' D' hNull hc hkd
    L hbd hρ hNoise q₀ u v huv hEndD
  obtain ⟨JD,hPDE,hDwall⟩ := Adual.regular_jets m
  let O := oneWallRegularExtendedInterval false wall (W.cutoff m)
  let dualDensity (z : I) (t x : ℝ) := phat t.toNNReal u v (oneWallRegularArgument false wall x) z.val
  let normalizer (z : I) := (mhat z.val)⁻¹
  have hNorm : Continuous normalizer :=
    ((R.scaleDensity_continuousOn hc k).comp_continuous continuous_subtype_val (fun z => z.property)).inv₀
      (fun z => (scalarScaleDensity_pos a b c hk z.val).ne')
  let normalizedDual (z : I) (t x : ℝ) := normalizer z * (dualDensity z t x - 0)
  let normalizedDualJets : C12JointFamilyOn (S ×ˢ O) normalizedDual := JD.scalarAffine_terminal normalizer hNorm 0
  have hReg (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ Icc (W.cutoff m) wall) :
      (normalizedDualJets.jets z).time t x = a x * (normalizedDualJets.jets z).hessian t x 1 1 + d x * (normalizedDualJets.jets z).space t x 1 := by
    simp only [normalizedDualJets,C12JointFamilyOn.scalarAffine_terminal,C12JetsOn.scalarAffine,
      _root_.smul_apply,smul_eq_mul]
    rw [hPDE z t ht x hx]
    ring
  have hDualNeumann (z : I) (t : ℝ) (ht : 0 < t) : (normalizedDualJets.jets z).space t wall 1 = 0 := by
    simp only [normalizedDualJets,C12JointFamilyOn.scalarAffine_terminal,C12JetsOn.scalarAffine,
      _root_.smul_apply,smul_eq_mul,hDwall z t ht,mul_zero]
  let weightedDensity (z : I) (t x : ℝ) := M x * normalizedDual z t x
  let weightedTimeJet (z : I) (t x : ℝ) := M x * (normalizedDualJets.jets z).time t x
  let cdf (z : I) (t x : ℝ) := 0 - ∫ y in wall..x, weightedDensity z t y
  let cdfTime (z : I) (t x : ℝ) := -(∫ y in wall..x, weightedTimeJet z t y)
  let cdfSpace (z : I) (t x : ℝ) := -weightedDensity z t x
  let cdfSpaceSecond (z : I) (t x : ℝ) :=
    -((-Rext x * M x) * normalizedDual z t x + M x * (normalizedDualJets.jets z).space t x 1)
  have hKO : K ⊆ O := fun x hx => by
    change W.cutoff m < x ∧ x < 2*wall-W.cutoff m
    exact ⟨hrr.trans_le hx.1,by linarith [hx.2]⟩
  have hOpenO : IsOpen O := isOpen_Ioo
  have hMul : Continuous (fun p : (ℝ × ℝ) × I => M p.1.2) :=
    hM.comp continuous_fst.snd
  have hMv : ContinuousOn (fun p : (ℝ × ℝ) × I => weightedDensity p.2 p.1.1 p.1.2) ((S ×ˢ O) ×ˢ univ) :=
    hMul.continuousOn.mul normalizedDualJets.value
  have hMvt : ContinuousOn (fun p : (ℝ × ℝ) × I => weightedTimeJet p.2 p.1.1 p.1.2) ((S ×ˢ O) ×ˢ univ) :=
    hMul.continuousOn.mul normalizedDualJets.time
  have hCspace : ContinuousOn (fun p : (ℝ × ℝ) × I => (normalizedDualJets.jets p.2).space p.1.1 p.1.2 1)
      ((S ×ˢ O) ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).continuous.comp_continuousOn normalizedDualJets.space
  obtain ⟨J,hEval⟩ : ∃ J : C12JointFamilyOn Q cdf, ∀ z t x,
      (J.jets z).time t x = cdfTime z t x ∧ (J.jets z).space t x 1 = cdfSpace z t x ∧
      (J.jets z).hessian t x 1 1 = cdfSpaceSecond z t x :=
    exists_absorbingRight_weightedPrimitiveC12 hlr hOpenO hKO M (fun x => -Rext x * M x) hM
      (hRext.neg.mul hM) hDxM normalizedDual normalizedDualJets 0
  have hPhysO (x : ℝ) (hx : x ∈ Ioc (W.cutoff m) wall) : x ∈ O := by
    change W.cutoff m < x ∧ x < 2*wall-W.cutoff m
    exact ⟨hx.1,by linarith [hx.2,W.wall_gap m]⟩
  have hMod (x : ℝ) (hx : x ∈ Icc (W.lower n) (W.upper n)) : x ∈ Icc (W.cutoff m) wall :=
    ⟨hrr.le.trans hx.1,hx.2⟩
  have hWeight (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ Ioo (W.cutoff m) wall) :
      weightedDensity z t x = phat t.toNNReal u v z.val x := by
    have hxI := W.inside m ⟨hx.1.le,hx.2⟩
    have hSym := averagedDensity_speed_symmetry Y G R' D' hNull hc hkd L hbd hρ hNoise q₀ u v huv hEndD
      (Real.toNNReal_pos.mpr ht) z ⟨x,hxI⟩
    have hSpeed := regularAbsorbingRight_dual_speedDensity_eq_scaleDensity R hd hc hk
    rw [hSpeed z.property,hSpeed hxI] at hSym
    have hFold : oneWallRegularArgument false wall x = x := by
      change -lowerNeumannArgument (-wall) (-x) = x
      rw [lowerNeumannArgument_of_le (neg_le_neg hx.2.le),neg_neg]
    unfold weightedDensity normalizedDual dualDensity normalizer
    rw [hMphys ⟨hx.1.le,hx.2.le⟩,hFold,sub_zero]
    change mhat x * ((mhat z.val)⁻¹ * phat t.toNNReal u v x z.val) = _
    have hn := (scalarScaleDensity_pos a b c hk z.val).ne'
    field_simp
    nlinarith only [hSym]
  have hEq (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ Icc (W.lower n) (W.upper n)) :
      cdf z t x = X.absorbedRealCDF t.toNNReal x z.val := by
    have hZero := (regularAbsorbingRight_actualCDF_continuousWithinAt_wall X Y R R' D' hd hNull hc hk
      q₀ hN (Real.toNNReal_pos.mpr ht) z).1
    by_cases hxw : x = wall
    · subst x; simp [cdf,hZero]
    have hxw' : x < wall := lt_of_le_of_ne hx.2 hxw
    have hX (y : ℝ) (hy : y ∈ Icc x wall) : y ∈ Icc (W.cutoff m) wall := ⟨hrr.le.trans (hx.1.trans hy.1),hy.2⟩
    have hCont : ContinuousOn (fun y => X.absorbedRealCDF t.toNNReal y z.val) (Icc x wall) := by
      intro y hy
      by_cases hyw : y = wall
      · subst y
        exact (regularAbsorbingRight_actualCDF_continuousWithinAt_wall X Y R R' D' hd hNull hc hk q₀ hN
          (Real.toNNReal_pos.mpr ht) z).2.mono (fun _ h => h.2)
      · have hyI := W.inside m ⟨(hX y hy).1,lt_of_le_of_ne hy.2 hyw⟩
        exact (regularAbsorbingRight_absorbedRealCDF_start_hasDerivAt X Y G R R' D' hd hNull hc hk
          L hbd hρ hNoise q₀ u v huv hN (Real.toNNReal_pos.mpr ht) ⟨y,hyI⟩ z).continuousAt.continuousWithinAt
    have hCw : ContinuousOn (weightedDensity z t) (Icc x wall) :=
      hMv.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
        (fun y hy => ⟨⟨ht,hPhysO y ⟨hrr.trans_le (hx.1.trans hy.1),hy.2⟩⟩,mem_univ z⟩)
    have hDer (y : ℝ) (hy : y ∈ Ioo x wall) : HasDerivAt
        (fun y => X.absorbedRealCDF t.toNNReal y z.val) (-weightedDensity z t y) y := by
      have hym : y ∈ Ioo (W.cutoff m) wall := ⟨hrr.trans_le (hx.1.trans hy.1.le),hy.2⟩
      rw [hWeight z t ht y hym]
      exact regularAbsorbingRight_absorbedRealCDF_start_hasDerivAt X Y G R R' D' hd hNull hc hk
        L hbd hρ hNoise q₀ u v huv hN (Real.toNNReal_pos.mpr ht) ⟨y,W.inside m ⟨hym.1.le,hym.2⟩⟩ z
    have hxl : x ≤ wall := hx.2
    have hIntegrable : IntervalIntegrable (fun y => -weightedDensity z t y) volume x wall :=
      hCw.neg.intervalIntegrable_of_Icc hxl
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxl hCont hDer hIntegrable
    rw [intervalIntegral.integral_neg,hZero,zero_sub] at hInt
    unfold cdf
    rw [intervalIntegral.integral_symm]
    linarith only [hInt]
  let flux (z : I) (t x : ℝ) := (a x * M x) * (normalizedDualJets.jets z).space t x 1
  have hFlux (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ Icc (W.lower n) (W.upper n)) :
      ∫ y in wall..x, weightedTimeJet z t y = flux z t x := by
    have hWallP : flux z t wall = 0 := by simp [flux,hDualNeumann z t ht]
    have hCO : Icc x wall ⊆ O := fun y hy => hPhysO y ⟨hrr.trans_le (hx.1.trans hy.1),hy.2⟩
    have hConA : ContinuousOn a (Icc x wall) :=
      (D.continuousOn_compact R (W.chart_subset m)).1.mono
        (Icc_subset_Icc (hrr.le.trans hx.1) le_rfl)
    let eval (y : ℝ) : (ℝ × ℝ) × I := ((t,y),z)
    have hEvalC : Continuous eval := (continuous_const.prodMk continuous_id).prodMk continuous_const
    have hEvalM : MapsTo eval (Icc x wall) ((S ×ˢ O) ×ˢ univ) :=
      fun y hy => ⟨⟨ht,hCO hy⟩,mem_univ z⟩
    have hSpace := hCspace.comp (f := eval) hEvalC.continuousOn hEvalM
    change ContinuousOn (fun y => (normalizedDualJets.jets z).space t y 1) (Icc x wall) at hSpace
    have hCon : ContinuousOn (flux z t) (Icc x wall) :=
      (hConA.mul hM.continuousOn).mul hSpace
    have hFI := hMvt.comp (f := eval) hEvalC.continuousOn hEvalM
    change ContinuousOn (weightedTimeJet z t) (Icc x wall) at hFI
    have hDer (y : ℝ) (hy : y ∈ Ioo x wall) : HasDerivAt (flux z t) (weightedTimeJet z t y) y := by
      have hyC : y ∈ Icc (W.cutoff m) wall := ⟨hrr.le.trans (hx.1.trans hy.1.le),hy.2.le⟩
      have hyI := W.inside m ⟨hyC.1,hy.2⟩
      have hyO := hCO (Ioo_subset_Icc_self hy)
      have hCoeff : HasDerivAt (fun y => a y * M y) (d y * M y) y := by
        have hDA := (R.diffusion.differentiableOn_one y hyI).differentiableAt (R.isOpen.mem_nhds hyI)
        apply (hDA.hasDerivAt.mul (hDxM y)).congr_deriv
        rw [hRphys hyC,hd hyI]
        field_simp [(R.positive y hyI).ne']
        ring
      have hSec : HasDerivAt (fun x => (normalizedDualJets.jets z).space t x 1) ((normalizedDualJets.jets z).hessian t y 1 1) y := by
        apply ((normalizedDualJets.jets z).scalar_hasDerivAt_second (isOpen_Ioi.prod hOpenO) ⟨ht,hyO⟩).congr_of_eventuallyEq
        filter_upwards [hOpenO.mem_nhds hyO] with w hw
        exact ((normalizedDualJets.jets z).scalar_hasDerivAt_space ⟨ht,hw⟩).deriv.symm
      apply (hCoeff.mul hSec).congr_deriv
      unfold weightedTimeJet
      rw [hReg z t ht y hyC]
      ring
    have hxl : x ≤ wall := hx.2
    have hInt : IntervalIntegrable (weightedTimeJet z t) volume x wall := hFI.intervalIntegrable_of_Icc hxl
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxl hCon hDer hInt
    rw [hWallP,zero_sub] at hEq
    rw [intervalIntegral.integral_symm,hEq,neg_neg]
  let U := S ×ˢ oneWallRegularExtendedInterval false wall (W.cutoff n)
  have hUK : U ⊆ Q := prod_mono Subset.rfl Ioo_subset_Icc_self
  refine ⟨cdf,hEq,J.mono hUK,?_,?_⟩
  · intro z t ht x hx
    obtain ⟨h₀,h₁,h₂⟩ := hEval z t x
    change (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1
    rw [h₀,h₁,h₂]
    change -(∫ y in wall..x, weightedTimeJet z t y) = _
    rw [hFlux z t ht x hx]
    unfold cdfSpace cdfSpaceSecond weightedDensity flux
    rw [hRphys (hMod x hx)]
    exact reflected_flux_to_primal (D.positive_on_compact R (W.chart_subset m) x (hMod x hx)).ne'
  · intro z t ht
    refine ⟨by simp [cdf],?_⟩
    change (J.jets z).time t wall = 0
    rw [(hEval z t wall).1]
    simp [cdfTime]


include R D G Y R' D' hd hNull hc hk hbd hρ hNoise q₀ u v huv hN in
/-- The actual B row, including its terminal speed and fixed rank
subtraction, has the mixed regular-wall backward jets. -/
theorem exists_regularAbsorbingRight_BEntry_closed_backward_jets (n : ℕ) (shift : ℝ) :
    ∃ V : I → ℝ → ℝ → ℝ,
      (∀ z t, 0 < t → EqOn (V z t)
        (fun x => mhat z.val * (X.absorbedRealCDF t.toNNReal x z.val-shift))
        (Icc (W.lower n) (W.upper n))) ∧
      ∃ J : C12JointFamilyOn
          (Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval false wall (W.cutoff n)) V,
        (∀ z t, 0 < t → ∀ x ∈ Icc (W.lower n) (W.upper n),
          (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1) ∧
        (∀ z t, 0 < t → V z t wall = mhat z.val*(0-shift) ∧ (J.jets z).time t wall = 0) := by
  obtain ⟨U,hEq,J,hP,hWall⟩ := exists_regularAbsorbingRight_absorbedCDF_closed_backward_jets
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hN n
  let V (z : I) (t x : ℝ) := mhat z.val * (U z t x-shift)
  have hm : Continuous (fun z : I => mhat z.val) :=
    (R.scaleDensity_continuousOn hc k).comp_continuous continuous_subtype_val (fun z => z.property)
  let K := J.scalarAffine_terminal (fun z => mhat z.val) hm shift
  refine ⟨V,?_,K,?_,?_⟩
  · intro z t ht x hx
    unfold V
    rw [hEq z t ht hx]
  · intro z t ht x hx
    simp only [K,C12JointFamilyOn.scalarAffine_terminal,C12JetsOn.scalarAffine,
      _root_.smul_apply,smul_eq_mul]
    rw [hP z t ht x hx]
    ring
  · intro z t ht
    obtain ⟨hU,hT⟩ := hWall z t ht
    simp [V,K,hU,hT,C12JointFamilyOn.scalarAffine_terminal,C12JetsOn.scalarAffine]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
