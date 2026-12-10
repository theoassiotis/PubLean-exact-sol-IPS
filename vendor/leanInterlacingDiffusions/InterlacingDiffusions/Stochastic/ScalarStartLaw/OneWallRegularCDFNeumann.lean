module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularTerminalTraces
public import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic

/-! The interior source derivative of the actual continued primal CDF
vanishes at its regular reflecting start. Continuity of the full CDF
at the reflecting start then gives its physical one-sided Neumann data. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

theorem map_val_scalarEndpointStartFilter_coe {I : Set ℝ} (w : ℝ) :
    map (fun x : I => x.val) (scalarEndpointStartFilter I (w : EReal)) = 𝓝[I] w := by
  change map (fun x : I => x.val) (comap (Real.toEReal ∘ fun x : I => x.val) (𝓝 (w : EReal))) = _
  rw [← comap_comap,← EReal.isEmbedding_coe.isInducing.nhds_eq_comap w,map_comap,
    Subtype.range_val,nhdsWithin]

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

set_option quotPrecheck false
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k

include W R D hc hk in
theorem scaleDensity_tendsto_regularWall :
    Tendsto (scalarScaleDensity a b c k) (𝓝[I] wall) (𝓝 (scalarScaleDensity a b c k wall)) := by
  obtain ⟨i,hi⟩ := W.covers c hc
  have hc' := W.strict_side_of_mem R.ordConnected D.endpoint_outside hc
  cases isLower
  · have hGap : W.cutoff i < wall := W.wall_gap i
    have hC : c ∈ Icc (W.cutoff i) wall := ⟨hi.le,hc'.le⟩
    exact (ScalarRegularEndpointLimits.scaleDensity_tendsto_endpoint R false hGap D
      (W.chart_subset i) hC hk).1
  · have hGap : wall < W.cutoff i := W.wall_gap i
    have hC : c ∈ Icc wall (W.cutoff i) := ⟨hc'.le,hi.le⟩
    exact (ScalarRegularEndpointLimits.scaleDensity_tendsto_endpoint R true hGap D
      (W.chart_subset i) hC hk).1

include G R D hNull hc hk L hb hρ hNoise in
theorem tendsto_deriv_absorbedRealCDF_start_regularWall
    (q₀ y : I)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
        else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤ else scalarFellerLowerN a b I c k q₀.val = ⊤))
    {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (deriv (fun x => X.absorbedRealCDF t x y.val)) (𝓝[I] wall) (𝓝 0) := by
  let f := fun x => X.absorbedRealCDF t x y.val
  let U := scalarEndpointStartFilter I (wall : EReal)
  have hKI : ({y.val} : Set ℝ) ⊆ I := singleton_subset_iff.mpr y.property
  have hNorm : Tendsto (fun x : I => phat t y.val x.val / mhat x.val) U (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_actualNormalizedDualDensity_abs_lt_compact_at_regularWall
      (W := W) G R D hNull hc hk isCompact_singleton hKI q₀ t hε] with x hx
    rw [Real.dist_eq,sub_zero]
    exact hx t ht le_rfl y.val (mem_singleton y.val)
  have hVal : Tendsto (fun x : I => x.val) U (𝓝[I] wall) :=
    (map_val_scalarEndpointStartFilter_coe (I := I) wall).le
  have hScale := (scaleDensity_tendsto_regularWall (W := W) R D hc hk).comp hVal
  have hD := (hNorm.mul hScale).neg
  have hD' : Tendsto (fun x : I => deriv f x.val) U (𝓝 0) := by
    rw [zero_mul,neg_zero] at hD
    apply hD.congr fun x => ?_
    change -(phat t y.val x.val / mhat x.val * mhat x.val) = deriv f x.val
    rw [div_mul_cancel₀ _ (scalarScaleDensity_pos a b c hk x.val).ne']
    exact (X.absorbedRealCDF_start_deriv G hNull R D L hb hρ hNoise hc hk
      q₀.property hEnd ht x y).deriv.symm
  change Tendsto (deriv f ∘ fun x : I => x.val) U (𝓝 0) at hD'
  rw [Tendsto,← map_map,map_val_scalarEndpointStartFilter_coe] at hD'
  exact hD'

include G R D hNull hc hk L hb hρ hNoise in
/-- The actual full B primitive has zero one-sided derivative at a
regular reflecting start once its full CDF is continuous there. -/
theorem absorbedRealCDF_start_hasDerivWithinAt_zero_regularWall
    (q₀ y : I)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
        else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤ else scalarFellerLowerN a b I c k q₀.val = ⊤))
    {t : ℝ≥0} (ht : 0 < t)
    (hCont : ContinuousWithinAt (fun x => X.absorbedRealCDF t x y.val) I wall) :
    HasDerivWithinAt (fun x => X.absorbedRealCDF t x y.val) 0 (insert wall I) wall := by
  let f := fun x => X.absorbedRealCDF t x y.val
  have hDiff : DifferentiableOn ℝ f I := fun x hx => by
    have h := X.absorbedRealCDF_start_deriv G hNull R D L hb hρ hNoise hc hk q₀.property hEnd ht ⟨x,hx⟩ y
    exact h.differentiableAt.differentiableWithinAt
  have hLim := X.tendsto_deriv_absorbedRealCDF_start_regularWall G R D hNull hc hk L hb hρ hNoise
    q₀ y hEnd ht
  have hGap := W.wall_gap 0
  have hIn := W.inside 0
  cases isLower
  · have hSide : I ∈ 𝓝[<] wall := mem_nhdsLT_iff_exists_Ico_subset.mpr ⟨W.cutoff 0,hGap,hIn⟩
    have hLe : 𝓝[<] wall ≤ 𝓝[I] wall :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hSide)
    have hDeriv := hasDerivWithinAt_Iic_of_tendsto_deriv hDiff hCont hSide (hLim.mono_left hLe)
    exact hDeriv.mono (by
      intro x hx
      rcases mem_insert_iff.mp hx with rfl | hx
      · exact le_rfl
      · exact (W.strict_side_of_mem R.ordConnected D.endpoint_outside hx).le)
  · have hSide : I ∈ 𝓝[>] wall := mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨W.cutoff 0,hGap,hIn⟩
    have hLe : 𝓝[>] wall ≤ 𝓝[I] wall :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hSide)
    have hDeriv := hasDerivWithinAt_Ici_of_tendsto_deriv hDiff hCont hSide (hLim.mono_left hLe)
    exact hDeriv.mono (by
      intro x hx
      rcases mem_insert_iff.mp hx with rfl | hx
      · exact le_rfl
      · exact (W.strict_side_of_mem R.ordConnected D.endpoint_outside hx).le)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
