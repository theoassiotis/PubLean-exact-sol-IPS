module

public import InterlacingDiffusions.Stochastic.FellerEntrancePotential
public import InterlacingDiffusions.Stochastic.FellerEntranceHitBound
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling
import Mathlib.Tactic

/-! Infinite source N gives actual no-entrance estimates on bounded
physical horizons, at finite or infinite endpoints. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

private theorem tendsto_zero_of_potential_mul_le {X : Type*} {f : Filter X}
    (g : X → ℝ) (p : X → ℝ≥0∞) (T : ℝ≥0)
    (hg : Tendsto g f atTop) (hfin : ∀ x, p x ≠ ⊤)
    (hbound : ∀ᶠ x in f, ENNReal.ofReal (g x) * p x ≤ ENNReal.ofReal (T : ℝ)) :
    Tendsto p f (𝓝 0) := by
  have hInv : Tendsto (fun x => (T : ℝ) / g x) f (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp hg).const_mul (T : ℝ)
  have hReal : Tendsto (fun x => (p x).toReal) f (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hInv
    filter_upwards [hbound, hg.eventually (eventually_gt_atTop (0 : ℝ))] with x hB hx
    apply (le_div_iff₀ hx).mpr
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hx.le, ENNReal.toReal_ofReal T.coe_nonneg] at h
    simpa only [mul_comm] using h
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp hReal
  have he : ENNReal.ofReal ∘ (fun x => (p x).toReal) = p :=
    funext fun x => ENNReal.ofReal_toReal (hfin x)
  simpa only [he, ENNReal.ofReal_zero] using h

namespace ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {r : ℝ} {E : ScalarInteriorExhaustion I r}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

variable (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
  {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)

include R hnull hc hk hq in
/-- Under divergence of the lower N test, the probability of an actual
surviving hit of any fixed interior anchor by finite time vanishes as the
start approaches the physical lower endpoint. -/
theorem tendsto_upperHitBy_of_lowerN (hN : scalarFellerLowerN a b I c k q = ⊤)
    (T : ℝ≥0) :
    Tendsto (fun x : I => P ((F.interior x).hitsInteriorLevelBy q T))
      (scalarEndpointStartFilter I (scalarAbsorbingLower I)) (𝓝 0) := by
  apply tendsto_zero_of_potential_mul_le (fun x : I => scalarFellerPotential a b c k x.val q) _ T
    (R.fellerPotential_variableAnchor_tendsto_lower E hc hk hq hN) (fun _ => measure_ne_top _ _)
  filter_upwards [(tendsto_scalarEndpointStartFilter I (scalarAbsorbingLower I)).eventually
    (gt_mem_nhds (scalarAbsorbingLower_lt_coe R.isOpen hq))] with x hx
  exact (F.interior x).upperHitBy_mul_fellerPotential_le R hnull hc hk hq
    (EReal.coe_lt_coe_iff.mp hx) T

include R hnull hc hk hq in
/-- The symmetric no-entrance bound under divergence of the upper N test. -/
theorem tendsto_lowerHitBy_of_upperN (hN : scalarFellerUpperN a b I c k q = ⊤)
    (T : ℝ≥0) :
    Tendsto (fun x : I => P ((F.interior x).hitsInteriorLevelBy q T))
      (scalarEndpointStartFilter I (scalarAbsorbingUpper I)) (𝓝 0) := by
  apply tendsto_zero_of_potential_mul_le (fun x : I => scalarFellerPotential a b c k x.val q) _ T
    (R.fellerPotential_variableAnchor_tendsto_upper E hc hk hq hN) (fun _ => measure_ne_top _ _)
  filter_upwards [(tendsto_scalarEndpointStartFilter I (scalarAbsorbingUpper I)).eventually
    (lt_mem_nhds (coe_lt_scalarAbsorbingUpper R.isOpen hq))] with x hx
  exact (F.interior x).lowerHitBy_mul_fellerPotential_le R hnull hc hk hq
    (EReal.coe_lt_coe_iff.mp hx) T

/-- A surviving observation above an interior anchor from a lower start
requires an actual hit of that anchor before the observation. -/
theorem kernel_Ici_le_hitBy_of_lt (x : I) (q : ℝ) (hxq : x.val ≤ q)
    {t T : ℝ≥0} (ht : t ≤ T) :
    F.kernel R (x,t) (Ici q) ≤ P ((F.interior x).hitsInteriorLevelBy q T) := by
  let G := F.interior x
  have hm : Measurable (G.path t) := ((G.path_adapted t).mono (ℱ.le t)).measurable
  rw [F.kernel_apply R, ScalarInteriorFamily.killedLaw, Measure.map_apply hm measurableSet_Ici,
    Measure.restrict_apply (hm measurableSet_Ici)]
  apply measure_mono_ae
  filter_upwards [G.path_prefix_continuous] with ω hC hω
  have hqω : q ≤ G.path t ω := hω.1
  have hSurv : (t : WithTop ℝ≥0) < G.lifetime ω := hω.2
  obtain ⟨n,hn⟩ := (G.clock_lt_lifetime_coverage ω t).mp hSurv
  have hcont := (hC n).mono (show Icc (0 : ℝ≥0) t ⊆ Iic (G.clock n ω) from
    fun _ hs => hs.2.trans hn.le)
  have hQ : q ∈ Icc (G.path 0 ω) (G.path t ω) := ⟨(G.path_initial ω).le.trans hxq,hqω⟩
  obtain ⟨s,hs,hq_s⟩ := intermediate_value_Icc bot_le hcont hQ
  exact ⟨s, hs.2.trans ht, (WithTop.coe_le_coe.mpr hs.2).trans_lt hSurv, hq_s⟩

/-- The mirror bound for an observation below an interior anchor. -/
theorem kernel_Iic_le_hitBy_of_ge (x : I) (q : ℝ) (hqx : q ≤ x.val)
    {t T : ℝ≥0} (ht : t ≤ T) :
    F.kernel R (x,t) (Iic q) ≤ P ((F.interior x).hitsInteriorLevelBy q T) := by
  let G := F.interior x
  have hm : Measurable (G.path t) := ((G.path_adapted t).mono (ℱ.le t)).measurable
  rw [F.kernel_apply R, ScalarInteriorFamily.killedLaw, Measure.map_apply hm measurableSet_Iic,
    Measure.restrict_apply (hm measurableSet_Iic)]
  apply measure_mono_ae
  filter_upwards [G.path_prefix_continuous] with ω hC hω
  have hqω : G.path t ω ≤ q := hω.1
  have hSurv : (t : WithTop ℝ≥0) < G.lifetime ω := hω.2
  obtain ⟨n,hn⟩ := (G.clock_lt_lifetime_coverage ω t).mp hSurv
  have hcont := (hC n).mono (show Icc (0 : ℝ≥0) t ⊆ Iic (G.clock n ω) from
    fun _ hs => hs.2.trans hn.le)
  have hQ : q ∈ Icc (G.path t ω) (G.path 0 ω) := ⟨hqω,hqx.trans (G.path_initial ω).ge⟩
  obtain ⟨s,hs,hq_s⟩ := intermediate_value_Icc' bot_le hcont hQ
  exact ⟨s, hs.2.trans ht, (WithTop.coe_le_coe.mpr hs.2).trans_lt hSurv, hq_s⟩

include hnull hc hk hq in
/-- Uniform killed-tail estimate over all observations up to a fixed
finite horizon, as the start tends to a lower no-entrance endpoint. -/
theorem eventually_kernel_Ici_lt_of_lowerN
    (hN : scalarFellerLowerN a b I c k q = ⊤) (T : ℝ≥0)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingLower I),
      ∀ t ≤ T, F.kernel R (x,t) (Ici q) < ε := by
  filter_upwards [(tendsto_scalarEndpointStartFilter I (scalarAbsorbingLower I)).eventually
    (gt_mem_nhds (scalarAbsorbingLower_lt_coe R.isOpen hq)),
    (F.tendsto_upperHitBy_of_lowerN R hnull hc hk hq hN T).eventually (gt_mem_nhds hε)]
    with x hx hHit t ht
  exact (F.kernel_Ici_le_hitBy_of_lt R x q (EReal.coe_lt_coe_iff.mp hx).le ht).trans_lt hHit

include hnull hc hk hq in
/-- The uniform killed-tail estimate at an upper no-entrance endpoint. -/
theorem eventually_kernel_Iic_lt_of_upperN
    (hN : scalarFellerUpperN a b I c k q = ⊤) (T : ℝ≥0)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I),
      ∀ t ≤ T, F.kernel R (x,t) (Iic q) < ε := by
  filter_upwards [(tendsto_scalarEndpointStartFilter I (scalarAbsorbingUpper I)).eventually
    (lt_mem_nhds (coe_lt_scalarAbsorbingUpper R.isOpen hq)),
    (F.tendsto_lowerHitBy_of_upperN R hnull hc hk hq hN T).eventually (gt_mem_nhds hε)]
    with x hx hHit t ht
  exact (F.kernel_Iic_le_hitBy_of_ge R x q (EReal.coe_lt_coe_iff.mp hx).le ht).trans_lt hHit

end ScalarStartLaw.LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic
