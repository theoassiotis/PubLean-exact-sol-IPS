module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAnchorInvariance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerDensityEnvelope
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerDensityTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerSiegmund
import Mathlib.Tactic

/-! Actual density and normalized dual flux traces at endpoints with a
diverging Feller N test. The local separated estimate supplies the
anchor envelope within the scalar hypotheses. -/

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

/-- At the physical lower endpoint with a divergent N test, every fixed
interior target has a neighborhood with a vanishing actual density trace,
uniformly over the neighborhood and bounded positive observation times. -/
theorem exists_eventually_actualDensity_lt_of_lowerN
    (q₀ y : I) (hN : scalarFellerLowerN a b I c k q₀.val = ⊤) :
    ∃ U : Set ℝ, IsOpen U ∧ y.val ∈ U ∧
      ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
        ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingLower I),
          ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z : I, z.val ∈ U → p t x.val z.val < ε := by
  obtain ⟨l,r,hly,hyr,hJ⟩ := scalar_open_interval_margin R.isOpen y.property
  let q : I := ⟨l,hJ ⟨le_rfl,(hly.trans hyr).le⟩⟩
  have hNq := (R.fellerLowerN_eq_top_iff_anchor hc hk q₀.property q.property).mp hN
  obtain ⟨U,M,hU,hUq,hy,hM⟩ := exists_actualDensity_upperEnvelope F R hNull hc hk q y hly
  exact ⟨U,hU,hy,fun T ε hε => F.eventually_actualDensity_lt_of_lowerN R hNull hc hk q hNq
    hU hUq T M (fun t ht _ => hM t ht) ε hε⟩

/-- The same locally uniform actual trace at the upper physical endpoint. -/
theorem exists_eventually_actualDensity_lt_of_upperN
    (q₀ y : I) (hN : scalarFellerUpperN a b I c k q₀.val = ⊤) :
    ∃ U : Set ℝ, IsOpen U ∧ y.val ∈ U ∧
      ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
        ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I),
          ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z : I, z.val ∈ U → p t x.val z.val < ε := by
  obtain ⟨l,r,hly,hyr,hJ⟩ := scalar_open_interval_margin R.isOpen y.property
  let q : I := ⟨r,hJ ⟨(hly.trans hyr).le,le_rfl⟩⟩
  have hNq := (R.fellerUpperN_eq_top_iff_anchor hc hk q₀.property q.property).mp hN
  obtain ⟨U,M,hU,hUq,hy,hM⟩ := exists_actualDensity_lowerEnvelope F R hNull hc hk q y hyr
  exact ⟨U,hU,hy,fun T ε hε => F.eventually_actualDensity_lt_of_upperN R hNull hc hk q hNq
    hU hUq T M (fun t ht _ => hM t ht) ε hε⟩

theorem actualDensity_tendsto_zero_physLower
    (q₀ y : I) (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)
    {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun x : I => p t x.val y.val)
      (scalarEndpointStartFilter I (scalarAbsorbingLower I)) (𝓝 0) := by
  obtain ⟨U,_,hy,hTrace⟩ := F.exists_eventually_actualDensity_lt_of_lowerN R hNull hc hk q₀ y hN
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hTrace t ε hε] with x hx
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ((actualLifetimeRegularDensity_properties F R hNull hc hk ht).2.1 x _)]
  exact hx t ht le_rfl y hy

theorem actualDensity_tendsto_zero_physUpper
    (q₀ y : I) (hN : scalarFellerUpperN a b I c k q₀.val = ⊤)
    {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun x : I => p t x.val y.val)
      (scalarEndpointStartFilter I (scalarAbsorbingUpper I)) (𝓝 0) := by
  obtain ⟨U,_,hy,hTrace⟩ := F.exists_eventually_actualDensity_lt_of_upperN R hNull hc hk q₀ y hN
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hTrace t ε hε] with x hx
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ((actualLifetimeRegularDensity_properties F R hNull hc hk ht).2.1 x _)]
  exact hx t ht le_rfl y hy

/-- Exact speed normalization permits transposition before taking a
physical endpoint limit. No bound on the endpoint speed is needed. -/
theorem actualDensity_div_speed_swap {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    p t x.val y.val / m y.val = p t y.val x.val / m x.val := by
  exact (div_eq_div_iff (R.speedDensity_pos hk y.property).ne'
    (R.speedDensity_pos hk x.property).ne').mpr (by
      simpa only [mul_comm] using (actualLifetimeRegularDensity_properties F R hNull hc hk ht).2.2.2 x y)

theorem normalizedActualDensity_tendsto_zero_physLower
    (q₀ y : I) (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)
    {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun x : I => p t y.val x.val / m x.val)
      (scalarEndpointStartFilter I (scalarAbsorbingLower I)) (𝓝 0) := by
  have h := (F.actualDensity_tendsto_zero_physLower R hNull hc hk q₀ y hN ht).div_const (m y.val)
  rw [zero_div] at h
  exact h.congr (fun x => F.actualDensity_div_speed_swap R hNull hc hk ht x y)

theorem normalizedActualDensity_tendsto_zero_physUpper
    (q₀ y : I) (hN : scalarFellerUpperN a b I c k q₀.val = ⊤)
    {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun x : I => p t y.val x.val / m x.val)
      (scalarEndpointStartFilter I (scalarAbsorbingUpper I)) (𝓝 0) := by
  have h := (F.actualDensity_tendsto_zero_physUpper R hNull hc hk q₀ y hN ht).div_const (m y.val)
  rw [zero_div] at h
  exact h.congr (fun x => F.actualDensity_div_speed_swap R hNull hc hk ht x y)

variable
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)

local notation "khat" => (1 / (a c*k))
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat

/-- The lower physical trace of the actual normalized dual density used
in terminal projection. The source scale-speed interchange discharges
the dual N test from the primal Sigma test at any interior anchor. -/
theorem normalizedDualDensity_tendsto_zero_physLower_of_primalSigma
    (q₀ y : I) (hSigma : scalarFellerLowerSigma a b I c k q₀.val = ⊤)
    {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun x : I => phat t y.val x.val / scalarScaleDensity a b c k x.val)
      (scalarEndpointStartFilter I (scalarAbsorbingLower I)) (𝓝 0) := by
  have hN := (R.dual_fellerLowerN_eq_lowerSigma hc hk q₀.property).trans hSigma
  apply (G.normalizedActualDensity_tendsto_zero_physLower R.dual hNull hc hkhat q₀ y hN ht).congr
  intro x
  rw [R.dual_speedDensity hc x.property hk]

/-- The upper normalized dual trace, with the primal right Sigma test. -/
theorem normalizedDualDensity_tendsto_zero_physUpper_of_primalSigma
    (q₀ y : I) (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun x : I => phat t y.val x.val / scalarScaleDensity a b c k x.val)
      (scalarEndpointStartFilter I (scalarAbsorbingUpper I)) (𝓝 0) := by
  have hN := (R.dual_fellerUpperN_eq_upperSigma hc hk q₀.property).trans hSigma
  apply (G.normalizedActualDensity_tendsto_zero_physUpper R.dual hNull hc hkhat q₀ y hN ht).congr
  intro x
  rw [R.dual_speedDensity hc x.property hk]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
