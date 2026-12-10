module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerActualBlockCTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerCompactTerminalTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerDensityGlobalStartBounds
import Mathlib.Tactic

/-! Global C and D row envelopes on compact terminal families and the
uniform exit traces used for the actual killed block. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "khat" => (1/(a c*k))
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k
local notation "speedhat" => scalarSpeedDensity a (fun z => deriv a z-b z) c khat

include G in
/-- On a compact terminal family and a compact positive time band, the
actual C entry is bounded uniformly over all interior dual starts. -/
theorem exists_actualBlockC_bound_all_interior_starts_of_nonregular
    (q₀ : I)
    (hL : scalarFellerLowerSigma a b I c k q₀.val = ⊤ ∨ scalarFellerLowerN a b I c k q₀.val = ⊤)
    (hU : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨ scalarFellerUpperN a b I c k q₀.val = ⊤)
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) {ε T : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc ε T, ∀ y ∈ I, ∀ z ∈ K,
      |diffusionTerminalC (p t.toNNReal) mhat y z| ≤ (M : ℝ) := by
  obtain ⟨M,hM⟩ := G.exists_actualNormalizedDensity_terminalDeriv_bound_all_interior_starts
    R.dual hNull hc hkhat hK hKI (T := T.toNNReal) (Real.toNNReal_pos.mpr hε)
  refine ⟨M,fun t ht y hy z hz => ?_⟩
  have ht₀ : 0 < t.toNNReal := Real.toNNReal_pos.mpr (hε.trans_le ht.1)
  have ht' : t.toNNReal ∈ Icc ε.toNNReal T.toNNReal :=
    ⟨Real.toNNReal_mono ht.1,Real.toNNReal_mono ht.2⟩
  have hEq : deriv (fun u => phat t.toNNReal y u / speedhat u) z =
      diffusionTerminalC (p t.toNNReal) mhat y z :=
    (hasDerivAt_actualNormalizedDualDensity_eq_C_of_nonregular F G R hNull hc hk
      q₀ hL hU ht₀ ⟨y,hy⟩ ⟨z,hKI hz⟩).deriv
  rw [← hEq]
  exact hM t.toNNReal ht' ⟨y,hy⟩ z hz

/-- The D envelope is the all-start bound for the actual killed
Siegmund dual density at the checked scale-speed normalization. -/
theorem exists_actualBlockD_bound_all_interior_starts
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) {ε T : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc ε T, ∀ y ∈ I, ∀ z ∈ K, |phat t.toNNReal y z| ≤ (M : ℝ) :=
  G.exists_actualDensityReal_bound_all_interior_starts R.dual hNull hc hkhat hK hKI hε

theorem eventually_actualBlockD_abs_lt_compact_physLower_of_primalSigma
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    (q₀ : I) (hSigma : scalarFellerLowerSigma a b I c k q₀.val = ⊤) (T : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : I in scalarEndpointStartFilter I (scalarAbsorbingLower I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |phat t y.val z| < ε :=
  G.eventually_actualDensity_abs_lt_compact_of_lowerN R.dual hNull hc hkhat hK hKI q₀
    ((R.dual_fellerLowerN_eq_lowerSigma hc hk q₀.property).trans hSigma) T hε

theorem eventually_actualBlockD_abs_lt_compact_physUpper_of_primalSigma
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    (q₀ : I) (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤) (T : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |phat t y.val z| < ε :=
  G.eventually_actualDensity_abs_lt_compact_of_upperN R.dual hNull hc hkhat hK hKI q₀
    ((R.dual_fellerUpperN_eq_upperSigma hc hk q₀.property).trans hSigma) T hε

theorem eventually_actualNormalizedDualDensity_abs_lt_compact_physLower_of_primalSigma
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    (q₀ : I) (hSigma : scalarFellerLowerSigma a b I c k q₀.val = ⊤) (T : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : I in scalarEndpointStartFilter I (scalarAbsorbingLower I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |phat t z y.val / mhat y.val| < ε := by
  have hN := (R.dual_fellerLowerN_eq_lowerSigma hc hk q₀.property).trans hSigma
  filter_upwards [G.eventually_normalizedActualDensity_abs_lt_compact_of_lowerN
    R.dual hNull hc hkhat hK hKI q₀ hN T hε] with y hy t ht htT z hz
  have hEq : phat t y.val z / speedhat z = phat t z y.val / speedhat y.val :=
    G.actualDensity_div_speed_swap R.dual hNull hc hkhat ht y ⟨z,hKI hz⟩
  rw [← R.dual_speedDensity hc y.property hk,← hEq]
  exact hy t ht htT z hz

theorem eventually_actualNormalizedDualDensity_abs_lt_compact_physUpper_of_primalSigma
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    (q₀ : I) (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤) (T : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |phat t z y.val / mhat y.val| < ε := by
  have hN := (R.dual_fellerUpperN_eq_upperSigma hc hk q₀.property).trans hSigma
  filter_upwards [G.eventually_normalizedActualDensity_abs_lt_compact_of_upperN
    R.dual hNull hc hkhat hK hKI q₀ hN T hε] with y hy t ht htT z hz
  have hEq : phat t y.val z / speedhat z = phat t z y.val / speedhat y.val :=
    G.actualDensity_div_speed_swap R.dual hNull hc hkhat ht y ⟨z,hKI hz⟩
  rw [← R.dual_speedDensity hc y.property hk,← hEq]
  exact hy t ht htT z hz

include G in
theorem eventually_actualBlockC_abs_lt_compact_physLower_of_primalSigma
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    (q₀ : I) (hSigma : scalarFellerLowerSigma a b I c k q₀.val = ⊤)
    (hU : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨ scalarFellerUpperN a b I c k q₀.val = ⊤)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : I in scalarEndpointStartFilter I (scalarAbsorbingLower I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |diffusionTerminalC (p t) mhat y.val z| < ε := by
  have hN := (R.dual_fellerLowerN_eq_lowerSigma hc hk q₀.property).trans hSigma
  filter_upwards [G.eventually_actualNormalizedDensity_terminalDeriv_abs_lt_compact_of_lowerN
    R.dual hNull hc hkhat hK hKI q₀ hN T hε] with y hy t ht htT z hz
  have hEq : deriv (fun u => phat t y.val u / speedhat u) z =
      diffusionTerminalC (p t) mhat y.val z :=
    (hasDerivAt_actualNormalizedDualDensity_eq_C_of_nonregular F G R hNull hc hk
      q₀ (Or.inl hSigma) hU ht y ⟨z,hKI hz⟩).deriv
  rw [← hEq]
  exact hy t ht htT z hz

include G in
theorem eventually_actualBlockC_abs_lt_compact_physUpper_of_primalSigma
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    (q₀ : I)
    (hL : scalarFellerLowerSigma a b I c k q₀.val = ⊤ ∨ scalarFellerLowerN a b I c k q₀.val = ⊤)
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |diffusionTerminalC (p t) mhat y.val z| < ε := by
  have hN := (R.dual_fellerUpperN_eq_upperSigma hc hk q₀.property).trans hSigma
  filter_upwards [G.eventually_actualNormalizedDensity_terminalDeriv_abs_lt_compact_of_upperN
    R.dual hNull hc hkhat hK hKI q₀ hN T hε] with y hy t ht htT z hz
  have hEq : deriv (fun u => phat t y.val u / speedhat u) z =
      diffusionTerminalC (p t) mhat y.val z :=
    (hasDerivAt_actualNormalizedDualDensity_eq_C_of_nonregular F G R hNull hc hk
      q₀ hL (Or.inl hSigma) ht y ⟨z,hKI hz⟩).deriv
  rw [← hEq]
  exact hy t ht htT z hz

end InterlacingDiffusions.Stochastic.ScalarStartLaw
