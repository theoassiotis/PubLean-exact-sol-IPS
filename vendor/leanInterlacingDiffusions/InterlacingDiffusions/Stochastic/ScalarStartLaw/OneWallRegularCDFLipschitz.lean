module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSideCDF
import Mathlib.Tactic

/-! The actual full CDF has a uniform interior Lipschitz estimate
in the source coordinate near its regular reflecting wall. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall} {E : ScalarInteriorExhaustion I c}
  (X : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k

include G R D hNull hc hk L hb hρ hNoise in
theorem exists_absorbedRealCDF_lipschitz_near_regularWall
    (q₀ y : I)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
        else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤ else scalarFellerLowerN a b I c k q₀.val = ⊤))
    (T : ℝ≥0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ≥0, 0 < t → t ≤ T →
      LipschitzOnWith 1 (fun x => X.absorbedRealCDF t x y.val) (I ∩ Metric.ball wall r) := by
  let U := scalarEndpointStartFilter I (wall : EReal)
  let M := mhat wall+1
  have hM : 0 < M := add_pos (scalarScaleDensity_pos a b c hk wall) zero_lt_one
  have hGt : mhat wall < M := lt_add_one _
  have hKI : ({y.val} : Set ℝ) ⊆ I := singleton_subset_iff.mpr y.property
  have hNorm := eventually_actualNormalizedDualDensity_abs_lt_compact_at_regularWall
    (W := W) G R D hNull hc hk isCompact_singleton hKI q₀ T (one_div_pos.mpr hM)
  have hVal : Tendsto (fun x : I => x.val) U (𝓝[I] wall) :=
    (map_val_scalarEndpointStartFilter_coe (I := I) wall).le
  have hScale := (scaleDensity_tendsto_regularWall (W := W) R D hc hk).comp hVal
  have hBnd : ∀ᶠ x : I in U, ∀ t : ℝ≥0, 0 < t → t ≤ T →
      |deriv (fun z => X.absorbedRealCDF t z y.val) x.val| ≤ 1 := by
    filter_upwards [hNorm,hScale.eventually (gt_mem_nhds hGt)] with x hN hm t ht htT
    have hDx := (X.absorbedRealCDF_start_deriv G hNull R D L hb hρ hNoise hc hk
      q₀.property hEnd ht x y).deriv
    rw [hDx,abs_neg]
    have hEq : phat t y.val x.val = (phat t y.val x.val / mhat x.val) * mhat x.val :=
      (div_mul_cancel₀ _ (scalarScaleDensity_pos a b c hk x.val).ne').symm
    rw [hEq,abs_mul,abs_of_pos (scalarScaleDensity_pos a b c hk x.val)]
    calc
      _ ≤ (1/M)*M := mul_le_mul (hN t ht htT y.val (mem_singleton y.val)).le hm.le
        (scalarScaleDensity_pos a b c hk x.val).le (one_div_nonneg.mpr hM.le)
      _ = 1 := div_mul_cancel₀ _ hM.ne'
  have hB : ∀ᶠ x in 𝓝[I] wall, ∀ t : ℝ≥0, 0 < t → t ≤ T →
      |deriv (fun z => X.absorbedRealCDF t z y.val) x| ≤ 1 := by
    rw [← map_val_scalarEndpointStartFilter_coe]
    exact hBnd
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhdsWithin_iff.mp hB
  refine ⟨r,hr,fun t ht htT => ?_⟩
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx z hz
  have hDeriv (w : ℝ) (hw : w ∈ I ∩ Metric.ball wall r) : DifferentiableAt ℝ
      (fun z => X.absorbedRealCDF t z y.val) w :=
    (X.absorbedRealCDF_start_deriv G hNull R D L hb hρ hNoise hc hk
      q₀.property hEnd ht ⟨w,hw.1⟩ y).differentiableAt
  have hNorm' (w : ℝ) (hw : w ∈ I ∩ Metric.ball wall r) :
      ‖deriv (fun z => X.absorbedRealCDF t z y.val) w‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs]
    exact hrB ⟨hw.2,hw.1⟩ t ht htT
  simpa only [Real.dist_eq,Real.norm_eq_abs,NNReal.coe_one] using
    (R.ordConnected.convex.inter (convex_ball wall r)).norm_image_sub_le_of_norm_deriv_le
      hDeriv hNorm' hz hx

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
