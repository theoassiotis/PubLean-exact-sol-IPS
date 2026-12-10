module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallKernelEvaluationBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestrictedKernelL2Evaluation
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Actual one-wall speed-L² evaluations and their continuous Riesz
rows on the full physical half-closed interval. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1700000
set_option Elab.async false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory InnerProductSpace
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤))

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise
local notation "ν" => scalarSpeedMeasure a b I c k
local notation "H" => Lp ℂ 2 ν
local notation "State" => insert wall I

include W R D in
private theorem exists_chart_mem_nhdsWithin_state {x : ℝ} (hx : x ∈ State) :
    ∃ n, Icc (W.lower n) (W.upper n) ∈ 𝓝[State] x := by
  have hFind : ∃ n, if isLower then x < W.cutoff n else W.cutoff n < x := by
    rcases mem_insert_iff.mp hx with he | hi
    · rw [he]; exact ⟨0,W.wall_gap 0⟩
    · exact W.covers x hi
  obtain ⟨n,hn⟩ := hFind
  refine ⟨n,?_⟩
  have hSide {z : ℝ} (hz : z ∈ State) : if isLower then wall ≤ z else z ≤ wall := by
    rcases mem_insert_iff.mp hz with he | hi
    · rw [he]
      cases isLower <;> exact le_rfl
    · have h := W.strict_side_of_mem R.ordConnected D.endpoint_outside hi
      cases isLower <;> exact h.le
  cases isLower
  · have hNear : ∀ᶠ z in 𝓝[State] x, W.cutoff n < z :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hn)
    filter_upwards [hNear,self_mem_nhdsWithin (s := State)] with z hz hState
    exact ⟨hz.le,hSide hState⟩
  · have hNear : ∀ᶠ z in 𝓝[State] x, z < W.cutoff n :=
      nhdsWithin_le_nhds (Iio_mem_nhds hn)
    filter_upwards [hNear,self_mem_nhdsWithin (s := State)] with z hz hState
    exact ⟨hSide hState,hz.le⟩

include G hc hk q₀ huv hEnd in
private theorem exists_realTimeKernel_evaluation_on_chart (n : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    let J := Icc (W.lower n) (W.upper n)
    ∃ e : J → (H →L[ℂ] ℂ), Continuous e ∧ ∀ (x : J) (f : H),
      e x f = ∫ y, f y ∂κ t x.val := by
  let J := Icc (W.lower n) (W.upper n)
  obtain ⟨C,D₀,hC,hD,hB⟩ := F.exists_realTimeKernel_compactTest_L2_bounds G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd n
  let M := C+D₀/(t : ℝ)
  have hM : 0 ≤ M := add_nonneg hC (div_nonneg hD t.coe_nonneg)
  have hTest : CompactNonnegativeL2Bounds ν (κ t) I J M := by
    constructor
    intro K hK hKI f g hg hG₀ Cg hG hSupp hfg
    obtain ⟨hVal,hLip⟩ := hB t ht f K hK hKI g hg hG₀ Cg
      (fun y => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hG y)) hSupp hfg
    refine ⟨?_,?_⟩
    · intro x hx
      simpa only [Real.norm_eq_abs] using hVal x hx
    · intro x hx z hz
      simpa only [Real.norm_eq_abs] using
        (show ‖(∫ y, g y ∂κ t z) - ∫ y, g y ∂κ t x‖ ≤ M * ‖f‖ * ‖z-x‖ from hLip z hz x hx)
  have hFinite (x : ℝ) (_ : x ∈ J) : IsFiniteMeasure (κ t x) :=
    ⟨(F.realStartKernel_mass_le_one hNull R D L hb hρ hNoise (x,t)).trans_lt ENNReal.one_lt_top⟩
  have hAC (x : ℝ) (hx : x ∈ J) : κ t x ≪ ν :=
    F.realTimeKernel_absolutelyContinuous_speed_insertWall G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht (W.chart_subset_state n hx)
  let hν := scalarSpeedMeasure_compl_eq_zero (c := c) (k := k) R
  exact ⟨restrictedKernelL2Evaluation E hν hFinite hAC hM hTest,
    restrictedKernelL2Evaluation_continuous E hν hFinite hAC hM hTest,
    restrictedKernelL2Evaluation_apply E hν hFinite hAC hM hTest⟩

include G hc hk q₀ huv hEnd in
private theorem exists_realTimeKernel_evaluation {t : ℝ≥0} (ht : 0 < t) :
    ∃ e : ℝ → (H →L[ℂ] ℂ), ContinuousOn e State ∧ ∀ x ∈ State, ∀ f : H,
      e x f = ∫ y, f y ∂κ t x := by
  classical
  choose e heC he using fun n =>
    F.exists_realTimeKernel_evaluation_on_chart G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd n ht
  have hExist (x : ℝ) (hx : x ∈ State) :
      ∃ ex : H →L[ℂ] ℂ, ∀ f : H, ex f = ∫ y, f y ∂κ t x := by
    obtain ⟨n,hn⟩ := exists_chart_mem_nhdsWithin_state (W := W) R D hx
    have hxJ := mem_of_mem_nhdsWithin hx hn
    exact ⟨e n ⟨x,hxJ⟩,he n ⟨x,hxJ⟩⟩
  let E₀ (x : ℝ) : H →L[ℂ] ℂ := if hx : x ∈ State then (hExist x hx).choose else 0
  have hSame (x : ℝ) (hx : x ∈ State) (f : H) : E₀ x f = ∫ y, f y ∂κ t x := by
    rw [show E₀ x = (hExist x hx).choose from dite_eq_left hx]
    exact (hExist x hx).choose_spec f
  refine ⟨E₀,?_,hSame⟩
  intro x hx
  obtain ⟨n,hn⟩ := exists_chart_mem_nhdsWithin_state (W := W) R D hx
  have hxJ := mem_of_mem_nhdsWithin hx hn
  have hC : ContinuousOn E₀ (Icc (W.lower n) (W.upper n)) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert heC n using 1
    funext y
    ext f
    exact (hSame y.val (W.chart_subset_state n y.property) f).trans (he n y f).symm
  exact (hC x hxJ).mono_of_mem_nhdsWithin hn

include G hc hk q₀ huv hEnd in
/-- Continuous Riesz rows for the actual semigroup through the regular
reflecting wall, with their exact finite-speed-set evaluations. -/
theorem exists_realTimeKernel_rieszRows :
    ∃ q : ℝ≥0 → ℝ → H,
      (∀ {t : ℝ≥0}, 0 < t → ∀ x ∈ State, ∀ (A : Set ℝ) (hA : MeasurableSet A)
        (hνA : ν A ≠ ∞), inner ℂ (q t x) (indicatorConstLp 2 hA hνA (1 : ℂ)) =
          ((κ t x).real A : ℂ)) ∧
      (∀ {t : ℝ≥0}, 0 < t → ContinuousOn (q t) State) := by
  classical
  have hE (t : ℝ≥0) (ht : 0 < t) :=
    F.exists_realTimeKernel_evaluation G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht
  let q (t : ℝ≥0) (x : ℝ) : H :=
      if ht : 0 < t then (InnerProductSpace.toDual ℂ H).symm ((hE t ht).choose x) else 0
  refine ⟨q,?_,?_⟩
  · intro t ht x hx A hA hνA
    let f := indicatorConstLp 2 hA hνA (1 : ℂ)
    have hAC := F.realTimeKernel_absolutelyContinuous_speed_insertWall G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht hx
    change inner ℂ (q t x) f = _
    rw [show q t x = (InnerProductSpace.toDual ℂ H).symm ((hE t ht).choose x) from dite_eq_left ht,
      InnerProductSpace.toDual_symm_apply, (hE t ht).choose_spec.2 x hx f]
    have hRep : (fun y => f y) =ᵐ[ν] A.indicator (fun _ => (1 : ℂ)) :=
      indicatorConstLp_coeFn
    rw [integral_congr_ae (hAC.ae_le hRep),integral_indicator hA,setIntegral_const,
      Complex.real_smul,mul_one]
  · intro t ht
    have he := (InnerProductSpace.toDual ℂ H).symm.continuous.comp_continuousOn
      (hE t ht).choose_spec.1
    exact he.congr (fun x _ => (show q t x =
      (InnerProductSpace.toDual ℂ H).symm ((hE t ht).choose x) from dite_eq_left ht))

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
