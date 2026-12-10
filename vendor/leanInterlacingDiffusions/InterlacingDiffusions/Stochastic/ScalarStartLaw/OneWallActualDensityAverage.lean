module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualRelativeDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSpeedPairMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReversibleKernelTests

/-! Detailed balance supplies an absolute density for the continued
one-wall row by averaging its signed density differences on a compact
interior interval of positive speed mass. -/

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
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E' hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
      else scalarFellerLowerSigma a b I c k q = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))

local notation "m" => scalarSpeedDensity a b c k
local notation "ν" => scalarSpeedMeasure a b I c k
local notation "κ" => F.realTimeKernel hNull R D L hb hρ hnoise
local notation "H" => relativeDensity G hNull R hc hk

private theorem realTimeKernel_apply_of_mem (t : ℝ≥0) (x : I) :
    κ t x.val = F.law ⟨x.val,Or.inr x.property⟩ t :=
  F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x.val,t) (Or.inr x.property)

include R hc hk in
private theorem speed_setIntegral_Ioc_eq {l r : ℝ} (hI : Ioc l r ⊆ I) (g : ℝ → ℝ) :
    (∫ y in Ioc l r, g y ∂ν) = ∫ y in Ioc l r, m y * g y := by
  unfold scalarSpeedMeasure
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    (scalarSpeedWeight_measurable R hc hk).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g measurableSet_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  change (ENNReal.ofReal (scalarSpeedWeight a b I c k y)).toReal * g y = _
  rw [scalarSpeedWeight,indicator_of_mem (hI hy),ENNReal.toReal_ofReal (R.speedDensity_pos hk (hI hy)).le]

include G hc hk hq hEnd in
theorem realTimeKernel_Ioc_continuousOn_start {t : ℝ≥0} (ht : 0 < t) (l r : I)
    (hlr : l.val ≤ r.val) : ContinuousOn (fun x => (κ t x).real (Ioc l.val r.val)) I := by
  have hC (z : I) : ContinuousOn (fun x => F.absorbedRealCDF t x z.val) I := by
    intro x hx
    exact (F.absorbedRealCDF_start_deriv G hNull R D L hb hρ hnoise hc hk hq hEnd ht
      ⟨x,hx⟩ z).continuousAt.continuousWithinAt
  refine ((hC r).sub (hC l)).congr fun x hx => ?_
  rw [F.realTimeKernel_apply_of_mem hNull R D L hb hρ hnoise t ⟨x,hx⟩]
  exact (F.absorbedRealCDF_sub_eq_law_Ioc t (Or.inr hx) l.property r.property hlr).symm

include hc hk in
private theorem speed_average_realTimeKernel_Ioc_swap (t : ℝ≥0) (u v l r : I) :
    (∫ x in Ioc u.val v.val, (κ t x).real (Ioc l.val r.val) ∂ν) =
      ∫ y in Ioc l.val r.val, (κ t y).real (Ioc u.val v.val) ∂ν := by
  let S := Ioc u.val v.val
  let T := Ioc l.val r.val
  let f : ℝ → ℝ := S.indicator 1
  let g : ℝ → ℝ := T.indicator 1
  have hFi : Integrable f ν := by
    apply (integrable_indicator_iff measurableSet_Ioc).2
    let : IsFiniteMeasure ((ν).restrict S) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono Ioc_subset_Icc_self).trans_lt
          (scalarSpeedMeasure_lt_top_of_compact R hc hk isCompact_Icc
            (R.ordConnected.out u.property v.property))⟩
    exact integrable_const 1
  have he := reversibleKernel_integral_product ν (κ t)
    (fun x => F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise (x,t))
    (F.speedPairMeasure_swap hNull R D L hb hρ hnoise hc hk t) f g
    (measurable_const.indicator measurableSet_Ioc) hFi
    (measurable_const.indicator measurableSet_Ioc) 1 zero_le_one
    (fun y => by dsimp only [g]; by_cases hy : y ∈ T <;> simp [hy])
  have hIF (x : ℝ) : (∫ y, f y ∂κ t x) = (κ t x).real S :=
    integral_indicator_one measurableSet_Ioc
  have hIG (x : ℝ) : (∫ y, g y ∂κ t x) = (κ t x).real T :=
    integral_indicator_one measurableSet_Ioc
  simp_rw [hIF,hIG] at he
  rw [← integral_indicator (s := S) measurableSet_Ioc,
    ← integral_indicator (s := T) measurableSet_Ioc]
  refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans
    (he.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)))
  · by_cases hx : x ∈ S <;> simp [f, hx, T]
  · by_cases hx : x ∈ T <;> simp [g, hx, S]

include R hc hk in
private theorem speed_real_Ioc_eq_integral (u v : I) :
    (ν).real (Ioc u.val v.val) = ∫ y in Ioc u.val v.val, m y := by
  calc
    _ = ∫ y in Ioc u.val v.val, (1 : ℝ) ∂ν := by rw [setIntegral_const,smul_eq_mul,mul_one]
    _ = _ := (speed_setIntegral_Ioc_eq R hc hk
      (Ioc_subset_Icc_self.trans (R.ordConnected.out u.property v.property)) (fun _ => 1)).trans
      (by simp only [mul_one])

include R hc hk in
theorem speed_real_Ioc_pos (u v : I) (huv : u.val < v.val) :
    0 < (ν).real (Ioc u.val v.val) := by
  have hsub := R.ordConnected.out u.property v.property
  have hfin : ν (Ioc u.val v.val) < ⊤ :=
    (measure_mono Ioc_subset_Icc_self).trans_lt (scalarSpeedMeasure_lt_top_of_compact R hc hk isCompact_Icc hsub)
  have hne : ν (Ioc u.val v.val) ≠ 0 := by
    intro hz
    have hr := (volume_restrict_absolutelyContinuous_scalarSpeedMeasure R hc hk) hz
    rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Icc_self.trans hsub),
      Real.volume_Ioc,ENNReal.ofReal_eq_zero] at hr
    linarith
  exact ENNReal.toReal_pos hne hfin.ne

/-- The original continued transition density, computed with a compact
speed average of differences from interior reference starts. -/
def averagedDensity (t : ℝ≥0) (u v : I) (x y : ℝ) : ℝ :=
  (m y * (κ t y).real (Ioc u.val v.val) +
    ∫ z in Ioc u.val v.val, m z * H t x z y) / (ν).real (Ioc u.val v.val)

include hq hEnd in
theorem realTimeKernel_Ioc_eq_integral_averagedDensity {t : ℝ≥0} (ht : 0 < t)
    (u v x l r : I) (huv : u.val < v.val) (hlr : l.val ≤ r.val) :
    (κ t x.val).real (Ioc l.val r.val) =
      ∫ y in Ioc l.val r.val, F.averagedDensity G hNull R D L hb hρ hnoise hc hk t u v x.val y := by
  let S := Ioc u.val v.val
  let T := Ioc l.val r.val
  let Kd (z y : ℝ) := m z * H t x.val z y
  have hS := R.ordConnected.out u.property v.property
  have hT := R.ordConnected.out l.property r.property
  have hS' : S ⊆ I := Ioc_subset_Icc_self.trans hS
  have hT' : T ⊆ I := Ioc_subset_Icc_self.trans hT
  let A := min u.val x.val
  let B := max v.val x.val
  have hAB : A ≤ B := (min_le_right _ _).trans (le_max_right _ _)
  have hxAB : x.val ∈ Icc A B := ⟨min_le_right _ _,le_max_right _ _⟩
  have hSAB : Icc u.val v.val ⊆ Icc A B := Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
  have hAB' : Icc A B ⊆ I :=
    R.ordConnected.out (min_rec' (· ∈ I) u.property x.property) (max_rec' (· ∈ I) v.property x.property)
  have hKdC : ContinuousOn (Function.uncurry Kd) (Icc u.val v.val ×ˢ Icc l.val r.val) := by
    refine ((R.speedDensity_continuousOn hc hk).comp continuous_fst.continuousOn
      (fun z hz => hS hz.1)).mul ?_
    exact (relativeDensity_continuousOn_compacts G hNull R hc hk ht hAB hlr hAB' hT).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨hxAB,hSAB hz.1,hz.2⟩)
  have hKd : Integrable (Function.uncurry Kd) ((volume.restrict S).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict, ← IntegrableOn, ← Measure.volume_eq_prod]
    exact (hKdC.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hTInt : IntegrableOn (fun y => m y * (κ t y).real S) T :=
    (((R.speedDensity_continuousOn hc hk).mul
      (F.realTimeKernel_Ioc_continuousOn_start G hNull R D L hb hρ hnoise hc hk hq hEnd ht u v huv.le)).mono
      hT).integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hSInt : IntegrableOn (fun z => m z * (κ t z).real T) S :=
    (((R.speedDensity_continuousOn hc hk).mul
      (F.realTimeKernel_Ioc_continuousOn_start G hNull R D L hb hρ hnoise hc hk hq hEnd ht l r hlr)).mono
      hS).integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hMInt : IntegrableOn (fun z => m z * (κ t x.val).real T) S :=
    (((R.speedDensity_continuousOn hc hk).mul continuousOn_const).mono hS).integrableOn_compact
      isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hRev := F.speed_average_realTimeKernel_Ioc_swap hNull R D L hb hρ hnoise hc hk t u v l r
  rw [speed_setIntegral_Ioc_eq R hc hk hS',speed_setIntegral_Ioc_eq R hc hk hT'] at hRev
  have he (z : ℝ) (hz : z ∈ S) :
      m z * (κ t x.val).real T - m z * (κ t z).real T = ∫ y in T, Kd z y := by
    rw [← mul_sub,F.realTimeKernel_apply_of_mem hNull R D L hb hρ hnoise t x,
      F.realTimeKernel_apply_of_mem hNull R D L hb hρ hnoise t ⟨z,hS' hz⟩,
      F.law_real_Ioc_sub_eq_integral_relativeDensity G hNull R D L hb hρ hnoise hc hk hq hEnd ht
        x ⟨z,hS' hz⟩ l r hlr,intervalIntegral.integral_of_le hlr]
    exact (integral_const_mul (m z) (H t x.val z)).symm
  have hi : (∫ z in S, m z * (κ t x.val).real T - m z * (κ t z).real T) =
      ∫ y in T, ∫ z in S, Kd z y := by
    exact (setIntegral_congr_fun measurableSet_Ioc he).trans (integral_integral_swap hKd)
  rw [integral_sub hMInt hSInt,integral_mul_const,← speed_real_Ioc_eq_integral R hc hk u v,hRev] at hi
  have hMass := speed_real_Ioc_pos R hc hk u v huv
  have hAvgInt : IntegrableOn (fun y => ∫ z in S, Kd z y) T := hKd.swap.integral_prod_left
  change (κ t x.val).real T = (∫ y in T, (m y * (κ t y).real S + ∫ z in S, Kd z y) / (ν).real S)
  rw [integral_div,integral_add hTInt hAvgInt]
  apply (eq_div_iff hMass.ne').2
  rw [mul_comm]
  linarith only [hi]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
