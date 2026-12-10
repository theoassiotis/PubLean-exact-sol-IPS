module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityCDF
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The compact speed average equals the full positive-time continued row
as a Lebesgue density on the original open interval. -/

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
local notation "p" => F.averagedDensity G hNull R D L hb hρ hnoise hc hk

include hq hEnd in
theorem averagedDensity_nonneg {t : ℝ≥0} (ht : 0 < t) (u v x y : I)
    (huv : u.val < v.val) : 0 ≤ p t u v x.val y.val := by
  apply (F.absorbedRealCDF_terminal_deriv G hNull R D L hb hρ hnoise hc hk hq hEnd ht u v x y huv).nonneg_of_monotone
  intro r s hrs
  rw [F.absorbedRealCDF_apply (Or.inr x.property),F.absorbedRealCDF_apply (Or.inr x.property)]
  let X := F.actual ⟨x.val,Or.inr x.property⟩
  have hA : Measurable (X.absorbedPath t) :=
    X.absorbedPath_jointlyMeasurable.comp (measurable_prodMk_left (x := t))
  let : IsProbabilityMeasure (X.absorbedLaw t) := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  exact measureReal_mono (Iic_subset_Iic.mpr (EReal.coe_le_coe_iff.mpr hrs))

include hq hEnd in
theorem realTimeKernel_eq_withDensity_averagedDensity {t : ℝ≥0} (ht : 0 < t)
    (u v x : I) (huv : u.val < v.val) :
    κ t x.val = (volume.restrict I).withDensity (fun y => ENNReal.ofReal (p t u v x.val y)) := by
  let f := p t u v x.val
  let μ := κ t x.val
  let δ := volume.withDensity (fun y => ENNReal.ofReal (f y))
  have hμ : μ.restrict I = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr
    (F.realTimeKernel_interior_compl_eq_zero hNull R D L hb hρ hnoise t x.property))
  change μ = (volume.restrict I).withDensity (fun y => ENNReal.ofReal (f y))
  rw [← restrict_withDensity R.isOpen.measurableSet, ← hμ]
  change μ.restrict I = δ.restrict I
  let J (n : ℕ) := Ioc (E'.lower n) (E'.upper n)
  have hJI (n : ℕ) : J n ⊆ I := Ioc_subset_Icc_self.trans (E'.inside n)
  have hUnion : (⋃ n, J n) = I := by
    apply Subset.antisymm (iUnion_subset hJI)
    intro y hy
    obtain ⟨n,hn⟩ := E'.covers y hy
    exact mem_iUnion.mpr ⟨n, ⟨hn.1,hn.2.le⟩⟩
  have hDir : Directed (· ⊆ ·) J := by
    intro i j
    exact ⟨max i j,
      Ioc_subset_Ioc (E'.lower_antitone (le_max_left _ _)) (E'.upper_monotone (le_max_left _ _)),
      Ioc_subset_Ioc (E'.lower_antitone (le_max_right _ _)) (E'.upper_monotone (le_max_right _ _))⟩
  have hrow (l r : I) (hlr : l.val ≤ r.val) : μ (Ioc l.val r.val) = δ (Ioc l.val r.val) := by
    have hInt : IntegrableOn f (Ioc l.val r.val) :=
      (((F.averagedDensity_continuousOn_terminal G hNull R D L hb hρ hnoise hc hk hq hEnd ht
        u v x huv.le).mono (R.ordConnected.out l.property r.property)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hNonneg : 0 ≤ᵐ[volume.restrict (Ioc l.val r.val)] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact F.averagedDensity_nonneg G hNull R D L hb hρ hnoise hc hk hq hEnd ht u v x
        ⟨y,R.ordConnected.out l.property r.property (Ioc_subset_Icc_self hy)⟩ huv
    have hD := F.realTimeKernel_Ioc_eq_integral_averagedDensity G hNull R D L hb hρ hnoise
      hc hk hq hEnd ht u v x l r huv hlr
    change μ.real _ = ∫ y in Ioc l.val r.val, f y at hD
    change μ (Ioc l.val r.val) = (volume.withDensity (fun y => ENNReal.ofReal (f y))) (Ioc l.val r.val)
    rw [withDensity_apply _ measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal hInt hNonneg,
      ← hD, measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hJ (n : ℕ) : μ.restrict (J n) = δ.restrict (J n) := by
    apply Measure.ext_of_Ioc
    intro a b _
    rw [Measure.restrict_apply measurableSet_Ioc,Measure.restrict_apply measurableSet_Ioc]
    have he : Ioc a b ∩ J n = Ioc (max a (E'.lower n)) (min b (E'.upper n)) := by
      ext y
      simp only [J,mem_inter_iff,mem_Ioc,max_lt_iff,le_min_iff]
      tauto
    rw [he]
    let l := max a (E'.lower n)
    let r := min b (E'.upper n)
    by_cases hlr : l ≤ r
    · have hSub : Icc l r ⊆ Icc (E'.lower n) (E'.upper n) :=
        Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
      exact hrow ⟨l,E'.inside n (hSub (left_mem_Icc.mpr hlr))⟩
        ⟨r,E'.inside n (hSub (right_mem_Icc.mpr hlr))⟩ hlr
    · rw [Ioc_eq_empty_of_le (le_of_not_ge hlr),measure_empty,measure_empty]
  ext A hA
  rw [← hUnion,Measure.restrict_iUnion_apply_eq_iSup hDir hA,Measure.restrict_iUnion_apply_eq_iSup hDir hA]
  simp_rw [hJ]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
