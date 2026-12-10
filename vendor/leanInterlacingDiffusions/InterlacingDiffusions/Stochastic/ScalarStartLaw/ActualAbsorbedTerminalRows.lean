module

public import InterlacingDiffusions.Analysis.DiffusionTerminalClippedLimits
public import InterlacingDiffusions.Kernel.TerminalBlockMeasurability
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedDensityRows

/-! Local terminal primitives and Borel rows of the actual full absorbed
block. The C primitive is the differentiated inclusive scalar CDF. -/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (hv : v ∈ I)
  (hL : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
  (hU : scalarFellerUpperSigma a b I c k v = ⊤ ∨ scalarFellerUpperN a b I c k v = ⊤)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k

include R hNull hc hk in
theorem actual_absorbedRealCDF_continuousOn_terminal {t : ℝ≥0} (ht : 0 < t) (x : I) :
    ContinuousOn (F.absorbedRealCDF t x.val) I :=
  fun z hz => (actual_absorbedCDF_terminal_deriv F R hNull hc hk ht x ⟨z,hz⟩).continuousAt.continuousWithinAt

theorem actual_diffusionTerminalC_continuousOn {t : ℝ≥0} (ht : 0 < t) (y : I) :
    ContinuousOn (diffusionTerminalC (p t) mhat y.val) I := by
  have h := (actualLifetimeRegularDensity_start_deriv_continuousOn_pair F R hNull hc hk ht).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨y.property,hz⟩)
  exact continuousOn_const.mul h

theorem actual_absorbedTerminal_p_primitiveData
    (J : DiffusionTerminalCompactExhaustion I) {t : ℝ≥0} (ht : 0 < t) (x : I) :
    J.PrimitiveData (p t x.val) (F.absorbedRealCDF t x.val) :=
  J.primitiveData_of_continuousOn (actualLifetimeRegularDensity_continuousOn_terminal F R hNull hc hk ht x)
    (actual_absorbedRealCDF_continuousOn_terminal F R hNull hc hk ht x)
    (fun z hz => actual_absorbedCDF_terminal_deriv F R hNull hc hk ht x ⟨z,hz⟩)

include G hv hL hU in
theorem actual_absorbedTerminal_C_primitiveData
    (J : DiffusionTerminalCompactExhaustion I) {t : ℝ≥0} (ht : 0 < t) (y : I) :
    J.PrimitiveData (diffusionTerminalC (p t) mhat y.val)
      (diffusionTerminalPrimitive (F.absorbedRealCDF t) mhat y.val) := by
  have hd (z : ℝ) (hz : z ∈ I) :=
    actual_diffusionTerminalPrimitive_hasDerivAt_of_nonregular F G R hNull hc hk hv hL hU ht y ⟨z,hz⟩
  exact J.primitiveData_of_continuousOn (actual_diffusionTerminalC_continuousOn F R hNull hc hk ht y)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt) hd

/-- Borel zero extension of the actual block on its live terminal chamber. -/
theorem measurable_actual_absorbedBlockDensity_terminal_indicator {nx ny : ℕ}
    (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))) (hw : IsClosed weak)
    (S : Matrix (Fin nx) (Fin ny) ℝ) {t : ℝ≥0} (ht : 0 < t)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) :
    Measurable ((interlacingLiveSet weak I I).indicator (fun w =>
      diffusionBlockDensity S (p t) (F.absorbedRealCDF t) (phat t) mhat x w.1 y w.2)) :=
  measurable_diffusionBlockDensity_terminal_indicator weak
    (interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed)
    S (p t) (F.absorbedRealCDF t) (phat t) mhat x y
    (fun i => actualLifetimeRegularDensity_continuousOn_terminal F R hNull hc hk ht ⟨x i,hx i⟩)
    (fun i => actual_absorbedRealCDF_continuousOn_terminal F R hNull hc hk ht ⟨x i,hx i⟩)
    (fun i => actual_diffusionTerminalC_continuousOn F R hNull hc hk ht ⟨y i,hy i⟩)
    (fun i => actualLifetimeRegularDensity_continuousOn_terminal G R.dual hNull hc kd_pos ht ⟨y i,hy i⟩)
    (R.scaleDensity_continuousOn hc k)

include hv hL hU in
/-- The trace of the actual derivative primitive follows from the
dual density with terminal primitive argument in the starting slot. -/
theorem tendsto_actual_diffusionTerminalPrimitive_of_dual_density
    {t : ℝ≥0} (ht : 0 < t) (y : I) (u : ℕ → ℝ) (hu : ∀ n, u n ∈ I)
    (hTrace : Tendsto (fun n => phat t (u n) y.val) atTop (𝓝 0)) :
    Tendsto (fun n => diffusionTerminalPrimitive (F.absorbedRealCDF t) mhat y.val (u n))
      atTop (𝓝 0) := by
  have h := hTrace.div_const (mhat y.val)
  rw [zero_div] at h
  exact h.congr (fun n =>
    (actual_diffusionTerminalPrimitive_eq_of_nonregular F G R hNull hc hk hv hL hU ht y ⟨u n,hu n⟩).symm)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
