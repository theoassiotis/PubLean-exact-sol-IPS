module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerFiniteScaleHits
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerCompactTerminalTraces
public import InterlacingDiffusions.Analysis.DiffusionBlockTerminalProjection
import Mathlib.Tactic

/-! Exact compact-target traces for a finite-scale absorbing endpoint,
including regular absorption. The C trace uses the full-law normalized
dual primitive supplied by the applicable primal endpoint realization. -/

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

private theorem tendsto_hitMass_mul_of_scale_endpoint
    {e : EReal} (q : I) (T M : ℝ≥0)
    (hHit : Tendsto (fun x : I => P ((F.interior x).hitsInteriorLevelBy q.val T))
      (scalarEndpointStartFilter I e) (𝓝 0)) :
    Tendsto (fun x : I => (M : ℝ)*P.real ((F.interior x).hitsInteriorLevelBy q.val T))
      (scalarEndpointStartFilter I e) (𝓝 0) := by
  have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hHit
  simpa only [Function.comp_def,measureReal_def,ENNReal.toReal_zero,mul_zero] using h.const_mul (M : ℝ)

theorem eventually_actualDensity_abs_lt_compact_of_lowerSigma_lt_top
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) (q₀ : I)
    (hSigma : scalarFellerLowerSigma a b I c k q₀.val < ⊤) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingLower I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |p t x.val z| < ε := by
  have h := eventually_forall_on_compact_of_local hK
    (l := scalarEndpointStartFilter I (scalarAbsorbingLower I))
    (holds := fun x : I => fun z => ∀ t : ℝ≥0, 0 < t → t ≤ T → |p t x.val z| < ε) (by
      intro y hy
      have hyI := hKI hy
      obtain ⟨l,r,hly,hyr,hJ⟩ := scalar_open_interval_margin R.isOpen hyI
      let q : I := ⟨l,hJ ⟨le_rfl,(hly.trans hyr).le⟩⟩
      obtain ⟨U,M,hU,hUq,hyU,hEnv⟩ := exists_actualDensity_upperEnvelope F R hNull hc hk q ⟨y,hyI⟩ hly
      have hh := F.tendsto_upperHitBy_of_lowerSigma_lt_top R hNull hc hk q₀ q hSigma T
      have hLim := F.tendsto_hitMass_mul_of_scale_endpoint q T M hh
      refine ⟨U ∩ I,hU.inter R.isOpen,⟨hyU,hyI⟩,?_⟩
      filter_upwards [(tendsto_scalarEndpointStartFilter I (scalarAbsorbingLower I)).eventually
        (gt_mem_nhds (scalarAbsorbingLower_lt_coe R.isOpen q.property)),hLim.eventually (gt_mem_nhds hε)]
        with x hx hSmall z hz t ht htT
      rw [abs_of_nonneg ((actualLifetimeRegularDensity_properties F R hNull hc hk ht).2.1 x z)]
      exact (F.actualDensity_le_hitAnchor_of_upperEnvelope R hNull hc hk x q (EReal.coe_lt_coe_iff.mp hx)
        ht htT hU hUq ⟨z,hz.2⟩ hz.1 M (fun s hs _ => hEnv s hs)).trans_lt hSmall)
  exact h.mono fun _ hx t ht htT z hz => hx z hz t ht htT

theorem eventually_actualDensity_abs_lt_compact_of_upperSigma_lt_top
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) (q₀ : I)
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val < ⊤) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |p t x.val z| < ε := by
  have h := eventually_forall_on_compact_of_local hK
    (l := scalarEndpointStartFilter I (scalarAbsorbingUpper I))
    (holds := fun x : I => fun z => ∀ t : ℝ≥0, 0 < t → t ≤ T → |p t x.val z| < ε) (by
      intro y hy
      have hyI := hKI hy
      obtain ⟨l,r,hly,hyr,hJ⟩ := scalar_open_interval_margin R.isOpen hyI
      let q : I := ⟨r,hJ ⟨(hly.trans hyr).le,le_rfl⟩⟩
      obtain ⟨U,M,hU,hUq,hyU,hEnv⟩ := exists_actualDensity_lowerEnvelope F R hNull hc hk q ⟨y,hyI⟩ hyr
      have hh := F.tendsto_lowerHitBy_of_upperSigma_lt_top R hNull hc hk q₀ q hSigma T
      have hLim := F.tendsto_hitMass_mul_of_scale_endpoint q T M hh
      refine ⟨U ∩ I,hU.inter R.isOpen,⟨hyU,hyI⟩,?_⟩
      filter_upwards [(tendsto_scalarEndpointStartFilter I (scalarAbsorbingUpper I)).eventually
        (lt_mem_nhds (coe_lt_scalarAbsorbingUpper R.isOpen q.property)),hLim.eventually (gt_mem_nhds hε)]
        with x hx hSmall z hz t ht htT
      rw [abs_of_nonneg ((actualLifetimeRegularDensity_properties F R hNull hc hk ht).2.1 x z)]
      exact (F.actualDensity_le_hitAnchor_of_lowerEnvelope R hNull hc hk x q (EReal.coe_lt_coe_iff.mp hx)
        ht htT hU hUq ⟨z,hz.2⟩ hz.1 M (fun s hs _ => hEnv s hs)).trans_lt hSmall)
  exact h.mono fun _ hx t ht htT z hz => hx z hz t ht htT

theorem eventually_actualNormalizedDensity_terminalDeriv_abs_lt_compact_of_lowerSigma_lt_top
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) (q₀ : I)
    (hSigma : scalarFellerLowerSigma a b I c k q₀.val < ⊤) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingLower I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |deriv (fun v => p t x.val v / m v) z| < ε := by
  have h := eventually_forall_on_compact_of_local hK
    (l := scalarEndpointStartFilter I (scalarAbsorbingLower I))
    (holds := fun x : I => fun z => ∀ t : ℝ≥0, 0 < t → t ≤ T →
      |deriv (fun v => p t x.val v / m v) z| < ε) (by
      intro y hy
      obtain ⟨U,hU,hyU,hTrace⟩ := F.exists_eventually_actualNormalizedDensity_terminalDeriv_lt_of_lowerHitLimit
        R hNull hc hk ⟨y,hKI hy⟩ (fun q T' => F.tendsto_upperHitBy_of_lowerSigma_lt_top
          R hNull hc hk q₀ q hSigma T')
      exact ⟨U,hU,hyU,(hTrace T ε hε).mono fun _ hx z hz t ht htT => hx t ht htT z hz⟩)
  exact h.mono fun _ hx t ht htT z hz => hx z hz t ht htT

theorem eventually_actualNormalizedDensity_terminalDeriv_abs_lt_compact_of_upperSigma_lt_top
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) (q₀ : I)
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val < ⊤) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |deriv (fun v => p t x.val v / m v) z| < ε := by
  have h := eventually_forall_on_compact_of_local hK
    (l := scalarEndpointStartFilter I (scalarAbsorbingUpper I))
    (holds := fun x : I => fun z => ∀ t : ℝ≥0, 0 < t → t ≤ T →
      |deriv (fun v => p t x.val v / m v) z| < ε) (by
      intro y hy
      obtain ⟨U,hU,hyU,hTrace⟩ := F.exists_eventually_actualNormalizedDensity_terminalDeriv_lt_of_upperHitLimit
        R hNull hc hk ⟨y,hKI hy⟩ (fun q T' => F.tendsto_lowerHitBy_of_upperSigma_lt_top
          R hNull hc hk q₀ q hSigma T')
      exact ⟨U,hU,hyU,(hTrace T ε hε).mono fun _ hx z hz t ht htT => hx t ht htT z hz⟩)
  exact h.mono fun _ hx t ht htT z hz => hx z hz t ht htT

variable
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)

local notation "khat" => (1/(a c*k))
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k
local notation "speedhat" => scalarSpeedDensity a (fun z => deriv a z-b z) c khat

private theorem deriv_actualDualDensity_div_speed_eq_C
    (p₀ : ℝ≥0 → ℝ → ℝ → ℝ)
    (hFlux : ∀ (t : ℝ≥0), 0 < t → ∀ y z : I,
      HasDerivAt (fun u => phat t y.val u / mhat u)
        (diffusionTerminalC (p₀ t) mhat y.val z.val) z.val)
    {t : ℝ≥0} (ht : 0 < t) (y z : I) :
    deriv (fun u => phat t y.val u / speedhat u) z.val =
      diffusionTerminalC (p₀ t) mhat y.val z.val := by
  apply HasDerivAt.deriv
  apply (hFlux t ht y z).congr_of_eventuallyEq
  filter_upwards [R.isOpen.mem_nhds z.property] with u hu
  rw [R.dual_speedDensity hc hu hk]

/-- Exact compact C/D traces at a finite-scale dual absorbing lower end.
The caller supplies the actual normalized dual flux for its chosen
primal law, which may have the regular reflecting realization. -/
theorem eventually_actualBlockCD_abs_lt_compact_physLower_of_primalN_lt_top
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I) (q₀ : I)
    (hN : scalarFellerLowerN a b I c k q₀.val < ⊤)
    (p₀ : ℝ≥0 → ℝ → ℝ → ℝ)
    (hFlux : ∀ (t : ℝ≥0), 0 < t → ∀ y z : I,
      HasDerivAt (fun u => phat t y.val u / mhat u)
        (diffusionTerminalC (p₀ t) mhat y.val z.val) z.val)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : I in scalarEndpointStartFilter I (scalarAbsorbingLower I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T →
        (∀ z ∈ KX, |diffusionTerminalC (p₀ t) mhat y.val z| < ε) ∧
        (∀ z ∈ KY, |phat t y.val z| < ε) := by
  have hSigma : scalarFellerLowerSigma a (fun z => deriv a z-b z) I c khat q₀.val < ⊤ := by
    rwa [R.dual_fellerLowerSigma_eq_lowerN hc hk q₀.property]
  have hC := G.eventually_actualNormalizedDensity_terminalDeriv_abs_lt_compact_of_lowerSigma_lt_top
    R.dual hNull hc hkhat hKX hKXI q₀ hSigma T hε
  have hD := G.eventually_actualDensity_abs_lt_compact_of_lowerSigma_lt_top R.dual hNull hc hkhat
    hKY hKYI q₀ hSigma T hε
  filter_upwards [hC,hD] with y hyC hyD t ht htT
  refine ⟨fun z hz => ?_,hyD t ht htT⟩
  rw [← deriv_actualDualDensity_div_speed_eq_C R hNull hc hk G p₀ hFlux ht y ⟨z,hKXI hz⟩]
  exact hyC t ht htT z hz

theorem eventually_actualBlockCD_abs_lt_compact_physUpper_of_primalN_lt_top
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I) (q₀ : I)
    (hN : scalarFellerUpperN a b I c k q₀.val < ⊤)
    (p₀ : ℝ≥0 → ℝ → ℝ → ℝ)
    (hFlux : ∀ (t : ℝ≥0), 0 < t → ∀ y z : I,
      HasDerivAt (fun u => phat t y.val u / mhat u)
        (diffusionTerminalC (p₀ t) mhat y.val z.val) z.val)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I),
      ∀ t : ℝ≥0, 0 < t → t ≤ T →
        (∀ z ∈ KX, |diffusionTerminalC (p₀ t) mhat y.val z| < ε) ∧
        (∀ z ∈ KY, |phat t y.val z| < ε) := by
  have hSigma : scalarFellerUpperSigma a (fun z => deriv a z-b z) I c khat q₀.val < ⊤ := by
    rwa [R.dual_fellerUpperSigma_eq_upperN hc hk q₀.property]
  have hC := G.eventually_actualNormalizedDensity_terminalDeriv_abs_lt_compact_of_upperSigma_lt_top
    R.dual hNull hc hkhat hKX hKXI q₀ hSigma T hε
  have hD := G.eventually_actualDensity_abs_lt_compact_of_upperSigma_lt_top R.dual hNull hc hkhat
    hKY hKYI q₀ hSigma T hε
  filter_upwards [hC,hD] with y hyC hyD t ht htT
  refine ⟨fun z hz => ?_,hyD t ht htT⟩
  rw [← deriv_actualDualDensity_div_speed_eq_C R hNull hc hk G p₀ hFlux ht y ⟨z,hKXI hz⟩]
  exact hyC t ht htT z hz

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
