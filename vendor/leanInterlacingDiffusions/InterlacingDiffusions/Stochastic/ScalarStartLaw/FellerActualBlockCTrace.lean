module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerActualTerminalDerivativeTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerDensityExhaustionTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedDensityRows
import Mathlib.Tactic

/-! The actual C row has zero trace when its dual starting point
approaches a physical nonentrance endpoint. -/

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
local notation "CEntry" => (fun t y z => diffusionTerminalC (p t) mhat y z)

/-- The literal C entry is the terminal derivative of the normalized
dual killed density, by the checked full-law flux and speed symmetry. -/
theorem hasDerivAt_actualNormalizedDualDensity_eq_C_of_nonregular
    (q₀ : I)
    (hL : scalarFellerLowerSigma a b I c k q₀.val = ⊤ ∨ scalarFellerLowerN a b I c k q₀.val = ⊤)
    (hU : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨ scalarFellerUpperN a b I c k q₀.val = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (y z : I) :
    HasDerivAt (fun u => phat t y.val u / speedhat u) (CEntry t y.val z.val) z.val := by
  have hD := actual_diffusionTerminalPrimitive_hasDerivAt_of_nonregular F G R hNull hc hk
    q₀.property hL hU ht y z
  apply hD.congr_of_eventuallyEq
  filter_upwards [R.isOpen.mem_nhds z.property] with u hu
  calc
    phat t y.val u / speedhat u = phat t u y.val / speedhat y.val :=
      G.actualDensity_div_speed_swap R.dual hNull hc hkhat ht y ⟨u,hu⟩
    _ = phat t u y.val / mhat y.val := by rw [R.dual_speedDensity hc y.property hk]
    _ = _ := (actual_diffusionTerminalPrimitive_eq_of_nonregular F G R hNull hc hk
      q₀.property hL hU ht y ⟨u,hu⟩).symm

include G

/-- The lower physical C trace, locally uniform over terminal locations
and positive times bounded above. -/
theorem exists_eventually_actualBlockC_lt_physLower_of_primalSigma
    (q₀ z₀ : I) (hSigma : scalarFellerLowerSigma a b I c k q₀.val = ⊤)
    (hU : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨ scalarFellerUpperN a b I c k q₀.val = ⊤) :
    ∃ U : Set ℝ, IsOpen U ∧ z₀.val ∈ U ∧
      ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
        ∀ᶠ y : I in scalarEndpointStartFilter I (scalarAbsorbingLower I),
          ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z : I, z.val ∈ U → |CEntry t y.val z.val| < ε := by
  have hN := (R.dual_fellerLowerN_eq_lowerSigma hc hk q₀.property).trans hSigma
  obtain ⟨U,hOpen,hz₀,hTrace⟩ := G.exists_eventually_actualNormalizedDensity_terminalDeriv_lt_of_lowerN
    R.dual hNull hc hkhat q₀ z₀ hN
  refine ⟨U,hOpen,hz₀,fun T ε hε => ?_⟩
  filter_upwards [hTrace T ε hε] with y hy t ht htT z hz
  have hEq : deriv (fun u => phat t y.val u / speedhat u) z.val =
      diffusionTerminalC (p t) mhat y.val z.val :=
    (hasDerivAt_actualNormalizedDualDensity_eq_C_of_nonregular F G R hNull hc hk
      q₀ (Or.inl hSigma) hU ht y z).deriv
  rw [← hEq]
  exact hy t ht htT z.val hz

/-- The corresponding upper physical C trace. -/
theorem exists_eventually_actualBlockC_lt_physUpper_of_primalSigma
    (q₀ z₀ : I)
    (hL : scalarFellerLowerSigma a b I c k q₀.val = ⊤ ∨ scalarFellerLowerN a b I c k q₀.val = ⊤)
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤) :
    ∃ U : Set ℝ, IsOpen U ∧ z₀.val ∈ U ∧
      ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
        ∀ᶠ y : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I),
          ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z : I, z.val ∈ U → |CEntry t y.val z.val| < ε := by
  have hN := (R.dual_fellerUpperN_eq_upperSigma hc hk q₀.property).trans hSigma
  obtain ⟨U,hOpen,hz₀,hTrace⟩ := G.exists_eventually_actualNormalizedDensity_terminalDeriv_lt_of_upperN
    R.dual hNull hc hkhat q₀ z₀ hN
  refine ⟨U,hOpen,hz₀,fun T ε hε => ?_⟩
  filter_upwards [hTrace T ε hε] with y hy t ht htT z hz
  have hEq : deriv (fun u => phat t y.val u / speedhat u) z.val =
      diffusionTerminalC (p t) mhat y.val z.val :=
    (hasDerivAt_actualNormalizedDualDensity_eq_C_of_nonregular F G R hNull hc hk
      q₀ hL (Or.inl hSigma) ht y z).deriv
  rw [← hEq]
  exact hy t ht htT z.val hz

theorem actualBlockC_tendsto_zero_physLower_of_primalSigma
    (q₀ z : I) (hSigma : scalarFellerLowerSigma a b I c k q₀.val = ⊤)
    (hU : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨ scalarFellerUpperN a b I c k q₀.val = ⊤)
    {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun y : I => CEntry t y.val z.val)
      (scalarEndpointStartFilter I (scalarAbsorbingLower I)) (𝓝 0) := by
  obtain ⟨U,_,hz,hT⟩ := exists_eventually_actualBlockC_lt_physLower_of_primalSigma
    F G R hNull hc hk q₀ z hSigma hU
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hT t ε hε] with y hy
  rw [Real.dist_eq,sub_zero]
  exact hy t ht le_rfl z hz

theorem actualBlockC_tendsto_zero_physUpper_of_primalSigma
    (q₀ z : I)
    (hL : scalarFellerLowerSigma a b I c k q₀.val = ⊤ ∨ scalarFellerLowerN a b I c k q₀.val = ⊤)
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun y : I => CEntry t y.val z.val)
      (scalarEndpointStartFilter I (scalarAbsorbingUpper I)) (𝓝 0) := by
  obtain ⟨U,_,hz,hT⟩ := exists_eventually_actualBlockC_lt_physUpper_of_primalSigma
    F G R hNull hc hk q₀ z hL hSigma
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hT t ε hε] with y hy
  rw [Real.dist_eq,sub_zero]
  exact hy t ht le_rfl z hz

theorem actualBlockC_lowerExhaustion_tendsto_zero_of_primalSigma
    (q₀ z : I) (hSigma : scalarFellerLowerSigma a b I c k q₀.val = ⊤)
    (hU : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨ scalarFellerUpperN a b I c k q₀.val = ⊤)
    {t : ℝ≥0} (ht : 0 < t) {d : ℝ} (J : ScalarInteriorExhaustion I d) :
    Tendsto (fun n => CEntry t (J.lower n) z.val) atTop (𝓝 0) := by
  have h := actualBlockC_tendsto_zero_physLower_of_primalSigma F G R hNull hc hk q₀ z hSigma hU ht
  simpa only [Function.comp_def] using h.comp (scalarInteriorExhaustion_tendsto_lowerStartFilter J)

theorem actualBlockC_upperExhaustion_tendsto_zero_of_primalSigma
    (q₀ z : I)
    (hL : scalarFellerLowerSigma a b I c k q₀.val = ⊤ ∨ scalarFellerLowerN a b I c k q₀.val = ⊤)
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    {t : ℝ≥0} (ht : 0 < t) {d : ℝ} (J : ScalarInteriorExhaustion I d) :
    Tendsto (fun n => CEntry t (J.upper n) z.val) atTop (𝓝 0) := by
  have h := actualBlockC_tendsto_zero_physUpper_of_primalSigma F G R hNull hc hk q₀ z hL hSigma ht
  simpa only [Function.comp_def] using h.comp (scalarInteriorExhaustion_tendsto_upperStartFilter J)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
