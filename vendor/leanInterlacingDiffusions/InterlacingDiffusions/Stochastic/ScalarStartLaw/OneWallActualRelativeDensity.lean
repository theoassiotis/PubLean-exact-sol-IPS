module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualCDFDerivative
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.ProjIcc

/-! Differences of actual continued one-wall rows on interior test intervals
have a continuous relative density given by the dual starting derivative. -/

@[expose] public section
noncomputable section
open Classical Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall} {E' : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)

/-- The physical opposite endpoint contributes to neither the continued
row on an interior interval nor the difference of its two full CDF values. -/
theorem absorbedRealCDF_sub_eq_law_Ioc (t : ℝ≥0) {x l r : ℝ}
    (hx : x ∈ insert wall I) (hl : l ∈ I) (hr : r ∈ I) (hlr : l ≤ r) :
    F.absorbedRealCDF t x r - F.absorbedRealCDF t x l = (F.law ⟨x,hx⟩ t).real (Ioc l r) := by
  let X := F.actual ⟨x,hx⟩
  have hA : Measurable (X.absorbedPath t) :=
    X.absorbedPath_jointlyMeasurable.comp (measurable_prodMk_left (x := t))
  let : IsProbabilityMeasure (X.absorbedLaw t) := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have hOcc : (X.absorbedLaw t) (Ioc (l : EReal) (r : EReal)) = F.law ⟨x,hx⟩ t (Ioc l r) := by
    rw [ScalarOneWallFamily.absorbedLaw,Measure.map_apply hA measurableSet_Ioc,
      F.law_apply _ _ measurableSet_Ioc]
    congr 1
    ext ω
    change X.absorbedPath t ω ∈ Ioc (l : EReal) (r : EReal) ↔
      X.path t ω ∈ Ioc l r ∧ (t : WithTop ℝ≥0) < X.lifetime ω
    rw [ScalarOneWallFamily.absorbedPath]
    split_ifs with hLive
    · simp only [mem_Ioc,EReal.coe_lt_coe_iff,EReal.coe_le_coe_iff,hLive,and_true]
    · simp only [hLive,and_false,iff_false]
      have hl' := coe_mem_scalarAbsorbingBounds hl
      have hr' := coe_mem_scalarAbsorbingBounds hr
      rw [ScalarOneWallExhaustion.oppositeEndpoint]
      split_ifs with hLower
      · have hn := (F.startingExhaustion ⟨x,hx⟩).coe_ne_oppositeEndpoint_of_mem (Or.inr hr)
        rw [ScalarOneWallExhaustion.oppositeEndpoint,ite_eq_left hLower] at hn
        exact fun h => (hr'.2.lt_of_ne hn).not_ge h.2
      · exact fun h => hl'.1.not_gt h.1
  rw [F.absorbedRealCDF_apply hx,F.absorbedRealCDF_apply hx]
  change (X.absorbedLaw t).real (Iic (r : EReal)) - (X.absorbedLaw t).real (Iic (l : EReal)) = _
  have he : Iic (r : EReal) \ Iic (l : EReal) = Ioc (l : EReal) (r : EReal) := by
    rw [sdiff_eq,compl_Iic,inter_comm,Ioi_inter_Iic]
  rw [← measureReal_sdiff (Iic_subset_Iic.mpr (EReal.coe_le_coe_iff.mpr hlr)) measurableSet_Iic,
    he,measureReal_def,hOcc,measureReal_def]

variable (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E' hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
      else scalarFellerLowerSigma a b I c k q = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))

local notation "hkDual" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkDual

/-- The canonical signed density difference of two actual continued rows. -/
def relativeDensity (t : ℝ≥0) (x u y : ℝ) : ℝ :=
  ∫ z in u..x, -deriv (fun v => phat t v z) y

theorem relativeDensity_continuousOn_compacts {t : ℝ≥0} (ht : 0 < t) {p q l r : ℝ}
    (hpq : p ≤ q) (hlr : l ≤ r) (hpqI : Icc p q ⊆ I) (hlrI : Icc l r ⊆ I) :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => relativeDensity G hNull R hc hk t w.1 w.2.1 w.2.2)
      (Icc p q ×ˢ (Icc p q ×ˢ Icc l r)) := by
  let K (y z : ℝ) := -deriv (fun v => phat t v z) y
  have hK : ContinuousOn (Function.uncurry K) (I ×ˢ I) :=
    (actualLifetimeRegularDensity_start_deriv_continuousOn_pair G R.dual hNull hc hkDual ht).neg
  let A (y : ℝ) := (projIcc l r hlr y).val
  let B (z : ℝ) := (projIcc p q hpq z).val
  have hA : Continuous A := continuous_subtype_val.comp continuous_projIcc
  have hB' : Continuous B := continuous_subtype_val.comp continuous_projIcc
  let g (y z : ℝ) := K (A y) (B z)
  have hg : Continuous (Function.uncurry g) := by
    apply hK.comp_continuous ((hA.comp continuous_fst).prodMk (hB'.comp continuous_snd))
    exact fun w => ⟨hlrI (projIcc l r hlr w.1).property,hpqI (projIcc p q hpq w.2).property⟩
  have hPr : Continuous (fun v : ℝ × ℝ => ∫ z in (0 : ℝ)..v.2, g v.1 z) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hg
  have hAll : Continuous (fun w : ℝ × ℝ × ℝ => ∫ z in w.2.1..w.1, g w.2.2 z) := by
    have h₁ := hPr.comp (continuous_snd.snd.prodMk continuous_fst :
      Continuous (fun w : ℝ × ℝ × ℝ => (w.2.2,w.1)))
    have h₂ := hPr.comp (continuous_snd.snd.prodMk continuous_snd.fst :
      Continuous (fun w : ℝ × ℝ × ℝ => (w.2.2,w.2.1)))
    have he (w : ℝ × ℝ × ℝ) : Continuous (g w.2.2) :=
      hg.comp (continuous_const.prodMk continuous_id)
    convert h₁.sub h₂ using 1
    exact funext fun w => (intervalIntegral.integral_interval_sub_left
      ((he w).intervalIntegrable 0 w.1) ((he w).intervalIntegrable 0 w.2.1)).symm
  refine hAll.continuousOn.congr (fun w hw => ?_)
  apply intervalIntegral.integral_congr
  intro z hz
  have hz' : z ∈ Icc p q := (uIcc_subset_Icc hw.2.1 hw.1) hz
  change K w.2.2 z = K (A w.2.2) (B z)
  simp only [A,B,projIcc_of_mem _ hw.2.2,projIcc_of_mem _ hz']

include D L hb hρ hnoise hq hEnd in
theorem law_real_Ioc_sub_eq_integral_relativeDensity {t : ℝ≥0} (ht : 0 < t) (x u l r : I)
    (hlr : l.val ≤ r.val) :
    (F.law ⟨x.val,Or.inr x.property⟩ t).real (Ioc l.val r.val) -
      (F.law ⟨u.val,Or.inr u.property⟩ t).real (Ioc l.val r.val) =
    ∫ y in l.val..r.val, relativeDensity G hNull R hc hk t x.val u.val y := by
  have hux := R.ordConnected.uIcc_subset u.property x.property
  have hlrI := R.ordConnected.uIcc_subset l.property r.property
  let K (y z : ℝ) := -deriv (fun v => phat t v z) y
  have hK : ContinuousOn (Function.uncurry K) (I ×ˢ I) :=
    (actualLifetimeRegularDensity_start_deriv_continuousOn_pair G R.dual hNull hc hkDual ht).neg
  have hCDF (y : I) :
      F.absorbedRealCDF t x.val y.val - F.absorbedRealCDF t u.val y.val =
      ∫ z in u.val..x.val, -phat t y.val z := by
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z => F.absorbedRealCDF t z y.val) (f' := fun z => -phat t y.val z)
      (fun z hz => ?_) ?_
    · exact F.absorbedRealCDF_start_deriv G hNull R D L hb hρ hnoise hc hk hq hEnd ht ⟨z,hux hz⟩ y
    · exact ((actualLifetimeRegularDensity_continuousOn_terminal G R.dual hNull hc hkDual ht y).neg.mono hux).intervalIntegrable
  have hinner (z : ℝ) (hz : z ∈ uIcc u.val x.val) :
      (∫ y in l.val..r.val, K y z) = -phat t r.val z - -phat t l.val z := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => -phat t y z) (f' := fun y => K y z) ?_ ?_
    · intro y hy
      exact ((actualLifetimeRegularDensity_differentiableAt_start G R.dual hNull hc hkDual ht
        (hlrI hy) ⟨z,hux hz⟩).hasDerivAt).neg
    · exact (hK.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun y hy => show (y,z) ∈ I ×ˢ I from ⟨hlrI hy,hux hz⟩)).intervalIntegrable
  have hFub : (∫ y in l.val..r.val, ∫ z in u.val..x.val, K y z) =
      ∫ z in u.val..x.val, ∫ y in l.val..r.val, K y z := by
    apply intervalIntegral_intervalIntegral_swap
    apply ((hK.mono (Set.prod_mono hlrI hux)).integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    exact Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc
  rw [← F.absorbedRealCDF_sub_eq_law_Ioc t (Or.inr x.property) l.property r.property hlr,
    ← F.absorbedRealCDF_sub_eq_law_Ioc t (Or.inr u.property) l.property r.property hlr]
  have hi (y : I) : IntervalIntegrable (fun z => -phat t y.val z) volume u.val x.val :=
    ((actualLifetimeRegularDensity_continuousOn_terminal G R.dual hNull hc hkDual ht y).neg.mono hux).intervalIntegrable
  calc
    _ = (F.absorbedRealCDF t x.val r.val - F.absorbedRealCDF t u.val r.val) -
        (F.absorbedRealCDF t x.val l.val - F.absorbedRealCDF t u.val l.val) := by ring
    _ = ∫ z in u.val..x.val, (-phat t r.val z - -phat t l.val z) := by
      rw [hCDF r,hCDF l,intervalIntegral.integral_sub (hi r) (hi l)]
    _ = ∫ z in u.val..x.val, ∫ y in l.val..r.val, K y z := by
      apply intervalIntegral.integral_congr
      intro z hz
      exact (hinner z hz).symm
    _ = _ := hFub.symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
