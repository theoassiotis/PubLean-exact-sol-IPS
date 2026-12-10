module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbedFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerActualBlockGlobalBounds

/-! Actual regular one-wall C and D envelopes and physical death traces
for the continued primal block. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
set_option Elab.async false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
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

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "khat" => (1/(a c*k))
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k
local notation "speedhat" => scalarSpeedDensity a (fun z => deriv a z-b z) c khat

include G hc hk q₀ huv hEnd in
/-- The C entry of the original continued primal block is the terminal
derivative of the speed-normalized killed dual density. -/
theorem hasDerivAt_normalizedDualDensity_eq_actualOneWall_C {t : ℝ≥0}
    (ht : 0 < t) (y z : I) :
    HasDerivAt (fun u => phat t y.val u / speedhat u)
      (diffusionTerminalC (p t u v) mhat y.val z.val) z.val := by
  have hD := F.diffusionTerminalPrimitive_hasDerivAt G hNull R D L hb hρ hNoise hc hk
    q₀.property hEnd ht u v y z huv
  apply hD.congr_of_eventuallyEq
  filter_upwards [R.isOpen.mem_nhds z.property] with x hx
  calc
    phat t y.val x / speedhat x = phat t x y.val / speedhat y.val :=
      G.actualDensity_div_speed_swap R.dual hNull hc hkhat ht y ⟨x,hx⟩
    _ = phat t x y.val / mhat y.val := by rw [R.dual_speedDensity hc y.property hk]
    _ = _ := (F.diffusionTerminalPrimitive_eq G hNull R D L hb hρ hNoise hc hk
      q₀.property hEnd ht y ⟨x,hx⟩).symm

include G hc hk q₀ huv hEnd in
theorem exists_actualOneWallBlockC_bound_all_interior_starts
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) {ε T : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc ε T, ∀ y ∈ I, ∀ z ∈ K,
      |diffusionTerminalC (p t.toNNReal u v) mhat y z| ≤ (M : ℝ) := by
  obtain ⟨M,hM⟩ := G.exists_actualNormalizedDensity_terminalDeriv_bound_all_interior_starts
    R.dual hNull hc hkhat hK hKI (T := T.toNNReal) (Real.toNNReal_pos.mpr hε)
  refine ⟨M,fun t ht y hy z hz => ?_⟩
  have ht₀ : 0 < t.toNNReal := Real.toNNReal_pos.mpr (hε.trans_le ht.1)
  have ht' : t.toNNReal ∈ Icc ε.toNNReal T.toNNReal :=
    ⟨Real.toNNReal_mono ht.1,Real.toNNReal_mono ht.2⟩
  rw [← (F.hasDerivAt_normalizedDualDensity_eq_actualOneWall_C G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd ht₀ ⟨y,hy⟩ ⟨z,hKI hz⟩).deriv]
  exact hM t.toNNReal ht' ⟨y,hy⟩ z hz

include G hc hk q₀ huv hEnd in
theorem eventually_actualOneWallBlockC_abs_lt_compact_physLower_of_primalSigma
    (hSigma : scalarFellerLowerSigma a b I c k q₀ = ⊤)
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : I in scalarEndpointStartFilter I (scalarAbsorbingLower I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |diffusionTerminalC (p t u v) mhat y.val z| < ε := by
  have hN := (R.dual_fellerLowerN_eq_lowerSigma hc hk q₀.property).trans hSigma
  filter_upwards [G.eventually_actualNormalizedDensity_terminalDeriv_abs_lt_compact_of_lowerN
    R.dual hNull hc hkhat hK hKI q₀ hN T hε] with y hy t ht htT z hz
  rw [← (F.hasDerivAt_normalizedDualDensity_eq_actualOneWall_C G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd ht y ⟨z,hKI hz⟩).deriv]
  exact hy t ht htT z hz

include G hc hk q₀ huv hEnd in
theorem eventually_actualOneWallBlockC_abs_lt_compact_physUpper_of_primalSigma
    (hSigma : scalarFellerUpperSigma a b I c k q₀ = ⊤)
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |diffusionTerminalC (p t u v) mhat y.val z| < ε := by
  have hN := (R.dual_fellerUpperN_eq_upperSigma hc hk q₀.property).trans hSigma
  filter_upwards [G.eventually_actualNormalizedDensity_terminalDeriv_abs_lt_compact_of_upperN
    R.dual hNull hc hkhat hK hKI q₀ hN T hε] with y hy t ht htT z hz
  rw [← (F.hasDerivAt_normalizedDualDensity_eq_actualOneWall_C G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd ht y ⟨z,hKI hz⟩).deriv]
  exact hy t ht htT z hz

private theorem compact_C_D_trace_of_finite_primal_N
    (lower : Bool) (edge : ℝ) (z₀ : I)
    (hSide : if lower then (edge : EReal) = scalarAbsorbingLower I else (edge : EReal) = scalarAbsorbingUpper I)
    (hN : (if lower then scalarFellerLowerN a b I c k z₀ else scalarFellerUpperN a b I c k z₀) < ⊤)
    (P₀ : ℝ≥0 → ℝ → ℝ → ℝ)
    (hFlux : ∀ t : ℝ≥0, 0 < t → ∀ y z : I,
      HasDerivAt (fun u => phat t y.val u / mhat u)
        (diffusionTerminalC (P₀ t) mhat y.val z.val) z.val)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : I in scalarEndpointStartFilter I (edge : EReal),
      ∀ t : ℝ≥0, 0 < t → t ≤ T →
        (∀ z ∈ KX, |diffusionTerminalC (P₀ t) mhat y.val z| < ε) ∧
        (∀ z ∈ KY, |phat t y.val z| < ε) := by
  cases lower
  · rw [hSide]
    exact G.eventually_actualBlockCD_abs_lt_compact_physUpper_of_primalN_lt_top
      R hNull hc hk hKX hKXI hKY hKYI z₀ hN P₀ hFlux T hε
  · rw [hSide]
    exact G.eventually_actualBlockCD_abs_lt_compact_physLower_of_primalN_lt_top
      R hNull hc hk hKX hKXI hKY hKYI z₀ hN P₀ hFlux T hε

include G hc hk q₀ huv hEnd in
/-- The literal C,D entries vanish at the regular absorbing dual wall,
uniformly on compact terminal sets and bounded positive times. -/
theorem eventually_actualOneWallBlockCD_abs_lt_compact_at_regularReflectingWall
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : I in scalarEndpointStartFilter I (wall : EReal),
      ∀ t : ℝ≥0, 0 < t → t ≤ T →
        (∀ z ∈ KX, |diffusionTerminalC (p t u v) mhat y.val z| < ε) ∧
        (∀ z ∈ KY, |phat t y.val z| < ε) := by
  have hFlux (t : ℝ≥0) (ht : 0 < t) (y z : I) :
      HasDerivAt (fun u => phat t y.val u / mhat u)
        (diffusionTerminalC (p t u v) mhat y.val z.val) z.val := by
    apply (F.hasDerivAt_normalizedDualDensity_eq_actualOneWall_C G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht y z).congr_of_eventuallyEq
    filter_upwards [R.isOpen.mem_nhds z.property] with x hx
    rw [R.dual_speedDensity hc hx hk]
  exact compact_C_D_trace_of_finite_primal_N G R hNull hc hk isLower wall q₀
    (W.physicalWall_eq_scalarAbsorbingEndpoint R.ordConnected D.endpoint_outside)
    (by
      have hN := scalarFellerN_lt_top_at_regularWall (W := W) R D hc hk q₀
      split <;> rename_i h <;> simpa [h] using hN)
    (fun t => p t u v) hFlux hKX hKXI hKY hKYI T hε

/-- The actual full cumulative includes any mass absorbed at the opposite
end and takes values in the unit interval on the physical state. -/
theorem absorbedRealCDF_mem_unitInterval_insertWall {t : ℝ≥0} {x y : ℝ}
    (hx : x ∈ insert wall I) : F.absorbedRealCDF t x y ∈ Icc 0 1 := by
  rw [F.absorbedRealCDF_apply hx]
  let X := F.actual ⟨x,hx⟩
  have hm : Measurable (X.absorbedPath t) :=
    X.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  let _ : IsProbabilityMeasure (X.absorbedLaw t) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
