module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerActualDensityTrace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! An elapsed-time mixture with a local Lipschitz envelope yields the
same regularity for the actual kernel density normalized by speed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "m" => scalarSpeedDensity a b c k

private theorem measurable_actualDensity_anchor_zero_extension (q : I) :
    Measurable (fun z : ℝ≥0 × ℝ => if 0 < z.1 then p z.1 q.val z.2 else 0) := by
  let D : Set (ℝ≥0 × ℝ) := {z | 0 < z.1}
  have hD : MeasurableSet D := measurableSet_lt measurable_const measurable_fst
  let e : D → (I × {s : ℝ≥0 // 0 < s}) × ℝ :=
    fun z => ((q,⟨z.val.1,z.property⟩),z.val.2)
  have he : Measurable e :=
    (measurable_const.prodMk ((measurable_fst.comp measurable_subtype_coe).subtype_mk)).prodMk
      (measurable_snd.comp measurable_subtype_coe)
  exact ((actualLifetimeRegularDensity_measurable F R hNull hc hk).comp he).dite measurable_const hD

/-- A local killed-row mixture inherits the normalized density Lipschitz
constant of its elapsed rows, multiplied by the total mixing mass. -/
theorem actualNormalizedDensity_terminal_lipschitz_of_elapsedMix
    (x q : I) {t : ℝ≥0} (ht : 0 < t) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ I)
    (hqU : q.val ∉ U) (η : Measure ℝ≥0) [IsFiniteMeasure η]
    (hMix : ∀ A ⊆ U, MeasurableSet A → F.kernel R (x,t) A =
      ∫⁻ s, F.kernel R (q,s) A ∂η)
    (L M : ℝ≥0)
    (hLip : ∀ s : ℝ≥0, 0 < s → LipschitzOnWith L (fun z => p s q.val z / m z) U)
    (hBnd : ∀ (s : ℝ≥0), 0 < s → ∀ z ∈ U, |p s q.val z / m z| ≤ (M : ℝ)) :
    LipschitzOnWith (L * (η univ).toNNReal) (fun z => p t x.val z / m z) U := by
  classical
  let m₀ (z : ℝ) := U.piecewise m (fun _ => 0) z
  have hm₀ (z : ℝ) (hz : z ∈ U) : m₀ z = m z := piecewise_eq_of_mem _ _ _ hz
  have hM : ContinuousOn m U := (R.speedDensity_continuousOn hc hk).mono hUI
  have hm₀m : Measurable m₀ := hM.measurable_piecewise continuousOn_const hU.measurableSet
  have hm₀c : ContinuousOn m₀ U := hM.congr hm₀
  have hm₀n (z : ℝ) : 0 ≤ m₀ z := by
    by_cases hz : z ∈ U
    · rw [hm₀ z hz]
      exact (R.speedDensity_pos hk (hUI hz)).le
    · simp [m₀,piecewise_eq_of_notMem _ _ _ hz]
  let r (s : ℝ≥0) (z : ℝ) := (if 0 < s then p s q.val z else 0)/m₀ z
  have hrm : Measurable (Function.uncurry r) :=
    (measurable_actualDensity_anchor_zero_extension F R hNull hc hk q).div (hm₀m.comp measurable_snd)
  have hr (s : ℝ≥0) (hs : 0 < s) (z : ℝ) (hz : z ∈ U) :
      r s z = p s q.val z / m z := by
    change (if 0 < s then p s q.val z else 0)/m₀ z = _
    rw [ite_eq_left hs,hm₀ z hz]
  have hr₀ (z : ℝ) : r 0 z = 0 := by simp [r]
  have hrn (s : ℝ≥0) (z : ℝ) : 0 ≤ r s z := by
    by_cases hs : 0 < s
    · change 0 ≤ (if 0 < s then p s q.val z else 0)/m₀ z
      rw [ite_eq_left hs]
      exact div_nonneg ((actualLifetimeRegularDensity_properties F R hNull hc hk hs).2.1 q z) (hm₀n z)
    · rw [le_antisymm (le_of_not_gt hs) (zero_le : 0 ≤ s),hr₀]
  have hrB (s : ℝ≥0) (z : ℝ) (hz : z ∈ U) : ‖r s z‖ ≤ (M : ℝ) := by
    by_cases hs : 0 < s
    · rw [hr s hs z hz, Real.norm_eq_abs]
      exact hBnd s hs z hz
    · rw [le_antisymm (le_of_not_gt hs) (zero_le : 0 ≤ s),hr₀,norm_zero]
      exact M.coe_nonneg
  have hrLip (s : ℝ≥0) : LipschitzOnWith L (r s) U := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro y hy z hz
    rcases (zero_le : 0 ≤ s).eq_or_lt with rfl | hs
    · rw [hr₀ y,hr₀ z,dist_self]
      exact mul_nonneg L.coe_nonneg dist_nonneg
    · rw [hr s hs y hy,hr s hs z hz]
      exact lipschitzOnWith_iff_dist_le_mul.mp (hLip s hs) y hy z hz
  let g (z : ℝ) := ∫ s, r s z ∂η
  have hInt (z : ℝ) (hz : z ∈ U) : Integrable (fun s => r s z) η :=
    Integrable.of_bound
      ((hrm.comp (measurable_id.prodMk (measurable_const (a := z)))).stronglyMeasurable.aestronglyMeasurable)
      M (Eventually.of_forall fun s => hrB s z hz)
  have hgm : Measurable g := hrm.stronglyMeasurable.integral_prod_left'.measurable
  have hgn (z : ℝ) : 0 ≤ g z := integral_nonneg (fun s => hrn s z)
  have hgL : LipschitzOnWith (L * (η univ).toNNReal) g U := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro y hy z hz
    simp only [g,Real.dist_eq,NNReal.coe_mul,← Real.norm_eq_abs,
      ← integral_sub (hInt y hy) (hInt z hz)]
    have hh := norm_integral_le_of_norm_le_const (μ := η) (f := fun s => r s y-r s z)
      (C := (L : ℝ)*‖y-z‖) (Eventually.of_forall fun s => by
        simpa only [Real.dist_eq,Real.norm_eq_abs] using
          (lipschitzOnWith_iff_dist_le_mul.mp (hrLip s)) y hy z hz)
    apply hh.trans_eq
    change (L : ℝ)*‖y-z‖*(η univ).toReal = (L : ℝ)*(η univ).toReal*‖y-z‖
    ring
  have hG (z : ℝ) (hz : z ∈ U) :
      (∫⁻ s, ENNReal.ofReal (m₀ z * r s z) ∂η) = ENNReal.ofReal (m₀ z * g z) := by
    have h := ofReal_integral_eq_lintegral_ofReal ((hInt z hz).const_mul (m₀ z))
      (Eventually.of_forall fun s => mul_nonneg (hm₀n z) (hrn s z))
    rw [integral_const_mul] at h
    exact h.symm
  have hRow (s : ℝ≥0) (A : Set ℝ) (hAU : A ⊆ U) (hA : MeasurableSet A) :
      F.kernel R (q,s) A = ∫⁻ z in A, ENNReal.ofReal (m₀ z * r s z) := by
    rcases (zero_le : 0 ≤ s).eq_or_lt with rfl | hs
    · rw [F.kernel_zero R q, Measure.dirac_apply' _ hA, indicator_of_notMem (fun h => hqU (hAU h))]
      simp [hr₀]
    · rw [((actualLifetimeRegularDensity_properties F R hNull hc hk hs).1 q).2,
        withDensity_apply _ hA]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hA] with z hz
      rw [hr s hs z (hAU hz),hm₀ z (hAU hz),mul_comm,div_mul_cancel₀ _ (R.speedDensity_pos hk (hUI (hAU hz))).ne']
  have hMixedDensity : (F.kernel R (x,t)).restrict U =
      (volume.restrict U).withDensity (fun z => ENNReal.ofReal (m₀ z * g z)) := by
    apply Measure.ext
    intro A hA
    rw [Measure.restrict_apply hA,withDensity_apply _ hA,Measure.restrict_restrict hA]
    have hAI : MeasurableSet (A ∩ U) := hA.inter hU.measurableSet
    rw [hMix _ inter_subset_right hAI]
    simp_rw [hRow _ _ inter_subset_right hAI]
    have hJoint : Measurable (fun sz : ℝ≥0 × ℝ => ENNReal.ofReal (m₀ sz.2 * r sz.1 sz.2)) :=
      ((hm₀m.comp measurable_snd).mul hrm).ennreal_ofReal
    rw [lintegral_lintegral_swap hJoint.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hAI] with z hz using hG z hz.2
  have hActual := (actualLifetimeRegularDensity_properties F R hNull hc hk ht).1 x
  have hEqD : (volume.restrict U).withDensity (fun z => ENNReal.ofReal (p t x.val z)) =
      (volume.restrict U).withDensity (fun z => ENNReal.ofReal (m₀ z*g z)) := by
    rwa [hActual.2,restrict_withDensity hU.measurableSet] at hMixedDensity
  have hae₀ := (withDensity_eq_iff_of_sigmaFinite
    hActual.1.aemeasurable.restrict.ennreal_ofReal
    (hm₀m.mul hgm).ennreal_ofReal.aemeasurable).mp hEqD
  have hae : (fun z => p t x.val z) =ᵐ[volume.restrict U] (fun z => m₀ z * g z) := by
    filter_upwards [hae₀] with z h
    have h' : (ENNReal.ofReal (p t x.val z)).toReal =
        (ENNReal.ofReal (m₀ z*g z)).toReal := congrArg ENNReal.toReal h
    simpa only [ENNReal.toReal_ofReal ((actualLifetimeRegularDensity_properties F R hNull hc hk ht).2.1 x z),
      ENNReal.toReal_ofReal (mul_nonneg (hm₀n z) (hgn z))] using h'
  have hpc : ContinuousOn (fun z => p t x.val z) U := by
    apply ContinuousOn.mono ?_ hUI
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (actualLifetimeRegularDensity_continuous F R hNull hc hk).comp
      (continuous_const.prodMk continuous_id : Continuous (fun z : I => ((x,⟨t,ht⟩),z)))
  have he := Measure.eqOn_open_of_ae_eq hae hU hpc (hm₀c.mul hgL.continuousOn)
  have hRho (z : ℝ) (hz : z ∈ U) : p t x.val z / m z = g z := by
    have hzEq : p t x.val z = m₀ z*g z := he hz
    rw [hzEq,hm₀ z hz,mul_div_cancel_left₀ _ (R.speedDensity_pos hk (hUI hz)).ne']
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro y hy z hz
  change dist (p t x.val y / m y) (p t x.val z / m z) ≤ _
  rw [hRho y hy,hRho z hz]
  exact lipschitzOnWith_iff_dist_le_mul.mp hgL y hy z hz

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
