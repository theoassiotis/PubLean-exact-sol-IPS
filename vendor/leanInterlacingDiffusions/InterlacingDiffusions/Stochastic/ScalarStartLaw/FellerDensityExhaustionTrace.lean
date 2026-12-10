module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerActualDensityTrace
import Mathlib.Tactic

/-! The actual physical endpoint traces along the source compact exhaustion. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

theorem scalarInteriorExhaustion_upper_tendsto {I : Set ℝ} {c : ℝ}
    (E : ScalarInteriorExhaustion I c) :
    Tendsto (fun n => (E.upper n : EReal)) atTop (𝓝 (scalarAbsorbingUpper I)) := by
  have hUp (n : ℕ) : E.upper n ∈ I := E.inside n
    (right_mem_Icc.mpr ((E.lower_initial n).trans (E.upper_initial n)).le)
  have he : (⨆ n, (E.upper n : EReal)) = scalarAbsorbingUpper I := by
    apply le_antisymm
    · exact iSup_le fun n => (coe_mem_scalarAbsorbingBounds (hUp n)).2
    · apply sSup_le
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨n,hn⟩ := E.covers y hy
      exact (EReal.coe_le_coe hn.2.le).trans (le_iSup (fun i : ℕ => (E.upper i : EReal)) n)
  rw [← he]
  exact tendsto_atTop_iSup fun _ _ h => EReal.coe_le_coe (E.upper_monotone h)

theorem scalarInteriorExhaustion_tendsto_lowerStartFilter
    {I : Set ℝ} {c : ℝ} (E : ScalarInteriorExhaustion I c) :
    Tendsto (fun n => (⟨E.lower n,E.inside n
      (left_mem_Icc.mpr ((E.lower_initial n).trans (E.upper_initial n)).le)⟩ : I))
      atTop (scalarEndpointStartFilter I (scalarAbsorbingLower I)) := by
  exact tendsto_comap_iff.mpr (scalarInteriorExhaustion_lower_tendsto E)

theorem scalarInteriorExhaustion_tendsto_upperStartFilter
    {I : Set ℝ} {c : ℝ} (E : ScalarInteriorExhaustion I c) :
    Tendsto (fun n => (⟨E.upper n,E.inside n
      (right_mem_Icc.mpr ((E.lower_initial n).trans (E.upper_initial n)).le)⟩ : I))
      atTop (scalarEndpointStartFilter I (scalarAbsorbingUpper I)) := by
  exact tendsto_comap_iff.mpr (scalarInteriorExhaustion_upper_tendsto E)

namespace ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat

set_option maxHeartbeats 800000 in
theorem actualDualDensity_lowerExhaustion_tendsto_zero_of_primalSigma
    (q₀ y : I) (hSigma : scalarFellerLowerSigma a b I c k q₀.val = ⊤)
    {t : ℝ≥0} (ht : 0 < t) {d : ℝ} (J : ScalarInteriorExhaustion I d) :
    Tendsto (fun n => phat t (J.lower n) y.val) atTop (𝓝 0) := by
  have hh := G.actualDensity_tendsto_zero_physLower R.dual hNull hc hkhat q₀ y
    ((R.dual_fellerLowerN_eq_lowerSigma hc hk q₀.property).trans hSigma) ht
  simpa only [Function.comp_def] using hh.comp (scalarInteriorExhaustion_tendsto_lowerStartFilter J)

set_option maxHeartbeats 800000 in
theorem actualDualDensity_upperExhaustion_tendsto_zero_of_primalSigma
    (q₀ y : I) (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    {t : ℝ≥0} (ht : 0 < t) {d : ℝ} (J : ScalarInteriorExhaustion I d) :
    Tendsto (fun n => phat t (J.upper n) y.val) atTop (𝓝 0) := by
  have hh := G.actualDensity_tendsto_zero_physUpper R.dual hNull hc hkhat q₀ y
    ((R.dual_fellerUpperN_eq_upperSigma hc hk q₀.property).trans hSigma) ht
  simpa only [Function.comp_def] using hh.comp (scalarInteriorExhaustion_tendsto_upperStartFilter J)

end ScalarStartLaw.LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic
