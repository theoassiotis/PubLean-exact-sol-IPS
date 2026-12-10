module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerSiegmund
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.AbsorbedCDFEndpointTraces
import Mathlib.Tactic

/-! The Feller N test controls the generator-one potential with the
initial state as its variable anchor. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology Interval

namespace InterlacingDiffusions
namespace ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

private theorem fellerScalePrimitive_continuousOn {c k : ℝ} (hc : c ∈ I) :
    ContinuousOn (scalarScalePrimitive a b c k) I :=
  fun _z hz => (R.hasDerivAt_scalePrimitive hc hz k).continuousAt.continuousWithinAt

/-- Exchange the ordered scale and speed integration in the generator-one
potential by integration by parts on the compact segment. -/
theorem fellerPotential_eq_scaleSpeed_integral {c k x q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hx : x ∈ I) (hq : q ∈ I) :
    scalarFellerPotential a b c k x q =
      ∫ z in x..q, (scalarScalePrimitive a b c k q - scalarScalePrimitive a b c k z) *
        scalarSpeedDensity a b c k z := by
  let s := scalarScalePrimitive a b c k
  let m := scalarSpeedDensity a b c k
  let M := scalarSpeedPrimitive a b c k
  let g := scalarFellerIntegrand a b c k x
  let f (z : ℝ) := (s q - s z)*m z
  let V (z : ℝ) := (s q - s z)*(M z-M x)
  have hseg := R.ordConnected.uIcc_subset hx hq
  have hN : ContinuousOn f I :=
    (continuousOn_const.sub (R.fellerScalePrimitive_continuousOn (k := k) hc)).mul (R.speedDensity_continuousOn hc hk)
  have hG : ContinuousOn g I := (R.fellerIntegrand_contDiffOn hc hk).continuousOn
  have hD (z : ℝ) (hz : z ∈ uIcc x q) : HasDerivAt V (-g z+f z) z := by
    have h := ((hasDerivAt_const z (s q)).sub (R.hasDerivAt_scalePrimitive hc (hseg hz) k)).mul
      ((R.hasDerivAt_speedPrimitive hc (hseg hz) hk).sub_const (M x))
    convert h using 1
    simp only [g, f, scalarFellerIntegrand, s, m, M, zero_sub, neg_mul, Pi.sub_apply]
  have hZero : (∫ z in x..q, -g z+f z)=0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hD
      (((hG.neg.add hN).mono hseg).intervalIntegrable)
    simpa only [V, sub_self, mul_zero, zero_mul] using h
  change (∫ z in x..q, (-g) z + f z) = 0 at hZero
  rw [intervalIntegral.integral_add ((hG.neg.mono hseg).intervalIntegrable) ((hN.mono hseg).intervalIntegrable)] at hZero
  change (∫ z in x..q, -g z) + (∫ z in x..q, f z) = 0 at hZero
  rw [intervalIntegral.integral_neg] at hZero
  change (∫ z in x..q, g z) = ∫ z in x..q, f z
  linarith only [hZero]

theorem ofReal_fellerPotential_variableAnchor_lower {c k x q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hx : x ∈ I) (hq : q ∈ I) (hxq : x ≤ q) :
    ENNReal.ofReal (scalarFellerPotential a b c k x q) =
      ∫⁻ z in Ioc x q, ENNReal.ofReal ((scalarScalePrimitive a b c k q -
        scalarScalePrimitive a b c k z) * scalarSpeedDensity a b c k z) := by
  let f (z : ℝ) := (scalarScalePrimitive a b c k q - scalarScalePrimitive a b c k z) *
    scalarSpeedDensity a b c k z
  have hSeg := R.ordConnected.out hx hq
  have hf : ContinuousOn f I :=
    (continuousOn_const.sub (R.fellerScalePrimitive_continuousOn (k := k) hc)).mul (R.speedDensity_continuousOn hc hk)
  have hi : IntegrableOn f (Ioc x q) volume :=
    ((hf.mono hSeg).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc x q)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact R.fellerN_integrand_nonneg hc hk hq (hSeg (Ioc_subset_Icc_self hz)) hz.2
  rw [← ofReal_integral_eq_lintegral_ofReal hi hpos, R.fellerPotential_eq_scaleSpeed_integral hc hk hx hq,
    intervalIntegral.integral_of_le hxq]

theorem ofReal_fellerPotential_variableAnchor_upper {c k x q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hx : x ∈ I) (hq : q ∈ I) (hqx : q ≤ x) :
    ENNReal.ofReal (scalarFellerPotential a b c k x q) =
      ∫⁻ z in Icc q x, ENNReal.ofReal (scalarSpeedDensity a b c k z *
        (scalarScalePrimitive a b c k z - scalarScalePrimitive a b c k q)) := by
  let f (z : ℝ) := scalarSpeedDensity a b c k z *
    (scalarScalePrimitive a b c k z - scalarScalePrimitive a b c k q)
  have hSeg := R.ordConnected.out hq hx
  have hf : ContinuousOn f I :=
    (R.speedDensity_continuousOn hc hk).mul ((R.fellerScalePrimitive_continuousOn (k := k) hc).sub continuousOn_const)
  have hi : IntegrableOn f (Icc q x) volume :=
    (hf.mono hSeg).integrableOn_compact isCompact_Icc
  have hpos : 0 ≤ᵐ[volume.restrict (Icc q x)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    exact mul_nonneg (R.speedDensity_pos hk (hSeg hz)).le
      (sub_nonneg.mpr ((R.scalePrimitive_strictMonoOn hc hk).monotoneOn hq (hSeg hz) hz.1))
  rw [← ofReal_integral_eq_lintegral_ofReal hi hpos,
    R.fellerPotential_eq_scaleSpeed_integral hc hk hx hq, intervalIntegral.integral_symm]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hqx, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp [f]
  ring

end ScalarDiffusionRegularOn
private theorem tendsto_atTop_of_eventually_lintegral {S : ℕ → Set ℝ}
    (hS : Monotone S) (hSm : ∀ n, MeasurableSet (S n))
    (f : ℝ → ℝ≥0∞) (g : ℕ → ℝ)
    (hg : ∀ᶠ n in atTop, ENNReal.ofReal (g n) = ∫⁻ y in S n, f y)
    (hInf : (∫⁻ y in ⋃ n, S n, f y) = ⊤) :
    Tendsto g atTop atTop := by
  let μ := volume.withDensity f
  have hL := tendsto_measure_iUnion_atTop (μ := μ) hS
  have hTop : μ (⋃ n, S n) = ⊤ := by
    change volume.withDensity f (⋃ n, S n) = ⊤
    rwa [withDensity_apply _ (MeasurableSet.iUnion hSm)]
  rw [hTop] at hL
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  apply hL.congr'
  filter_upwards [hg] with n hn
  simpa only [Function.comp_apply, μ, withDensity_apply _ (hSm n)] using hn.symm

namespace Stochastic

/-- Interior starts approaching a physical endpoint in EReal. This is the
ordinary interior approach to a finite or infinite interval endpoint. -/
def scalarEndpointStartFilter (I : Set ℝ) (e : EReal) : Filter I :=
  comap (fun x : I => (x.val : EReal)) (𝓝 e)

theorem tendsto_scalarEndpointStartFilter (I : Set ℝ) (e : EReal) :
    Tendsto (fun x : I => (x.val : EReal)) (scalarEndpointStartFilter I e) (𝓝 e) :=
  tendsto_comap

end Stochastic

namespace ScalarDiffusionRegularOn
open Stochastic

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

/-- Divergence of the lower N test forces the variable-initial-state
potential to diverge on the entire interior approach to the lower end. -/
theorem fellerPotential_variableAnchor_tendsto_lower {c k q r : ℝ}
    (E : ScalarInteriorExhaustion I r) (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hN : scalarFellerLowerN a b I c k q = ⊤) :
    Tendsto (fun x : I => scalarFellerPotential a b c k x.val q)
      (scalarEndpointStartFilter I (scalarAbsorbingLower I)) atTop := by
  let S (n : ℕ) := Ioc (E.lower n) q
  let f (z : ℝ) := ENNReal.ofReal ((scalarScalePrimitive a b c k q -
    scalarScalePrimitive a b c k z) * scalarSpeedDensity a b c k z)
  have hMon : Monotone S :=
    fun _ _ h _ hy => ⟨(E.lower_antitone h).trans_lt hy.1,hy.2⟩
  have hLI (n : ℕ) : E.lower n ∈ I :=
    E.inside n ⟨le_rfl, ((E.lower_initial n).trans (E.upper_initial n)).le⟩
  obtain ⟨M,hM⟩ := E.covers q hq
  have hMQ (n : ℕ) (hn : M ≤ n) : E.lower n ≤ q :=
    (E.lower_antitone hn).trans hM.1.le
  have hInt : (∫⁻ z in ⋃ n, S n, f z) = ⊤ := by
    rw [show (⋃ n, S n) = I ∩ Iic q from E.iUnion_Ioc_lower_eq R.ordConnected hq]
    exact hN
  have hlim : Tendsto (fun n => scalarFellerPotential a b c k (E.lower n) q) atTop atTop := by
    apply tendsto_atTop_of_eventually_lintegral hMon (fun _ => measurableSet_Ioc) f _ ?_ hInt
    filter_upwards [eventually_ge_atTop M] with n hn
    exact R.ofReal_fellerPotential_variableAnchor_lower hc hk (hLI n) hq (hMQ n hn)
  apply tendsto_atTop.mpr
  intro K
  obtain ⟨n,hn,hnM⟩ := ((tendsto_atTop.mp hlim K).and (eventually_ge_atTop M)).exists
  have hNear := (tendsto_scalarEndpointStartFilter I (scalarAbsorbingLower I)).eventually
    (gt_mem_nhds (scalarAbsorbingLower_lt_coe R.isOpen (hLI n)))
  filter_upwards [hNear] with x hx
  have hxle : x.val ≤ E.lower n := (EReal.coe_lt_coe_iff.mp hx).le
  refine hn.trans ((ENNReal.ofReal_le_ofReal_iff (R.fellerPotential_nonneg hc hk x.property hq)).mp ?_)
  rw [R.ofReal_fellerPotential_variableAnchor_lower hc hk (hLI n) hq (hMQ n hnM),
    R.ofReal_fellerPotential_variableAnchor_lower hc hk x.property hq (hxle.trans (hMQ n hnM))]
  exact lintegral_mono_set (fun _ hz => ⟨hxle.trans_lt hz.1, hz.2⟩)

/-- The upper N test controls the full interior approach to the upper end. -/
theorem fellerPotential_variableAnchor_tendsto_upper {c k q r : ℝ}
    (E : ScalarInteriorExhaustion I r) (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hN : scalarFellerUpperN a b I c k q = ⊤) :
    Tendsto (fun x : I => scalarFellerPotential a b c k x.val q)
      (scalarEndpointStartFilter I (scalarAbsorbingUpper I)) atTop := by
  let S (n : ℕ) := Icc q (E.upper n)
  let f (z : ℝ) := ENNReal.ofReal (scalarSpeedDensity a b c k z *
    (scalarScalePrimitive a b c k z - scalarScalePrimitive a b c k q))
  have hMon : Monotone S :=
    fun _ _ h _ hy => ⟨hy.1,hy.2.trans (E.upper_monotone h)⟩
  have hUI (n : ℕ) : E.upper n ∈ I :=
    E.inside n ⟨((E.lower_initial n).trans (E.upper_initial n)).le, le_rfl⟩
  obtain ⟨M,hM⟩ := E.covers q hq
  have hQM (n : ℕ) (hn : M ≤ n) : q ≤ E.upper n :=
    hM.2.le.trans (E.upper_monotone hn)
  have hInt : (∫⁻ z in ⋃ n, S n, f z) = ⊤ := by
    rw [show (⋃ n, S n) = I ∩ Ici q from E.iUnion_Icc_upper_eq R.ordConnected hq]
    exact hN
  have hlim : Tendsto (fun n => scalarFellerPotential a b c k (E.upper n) q) atTop atTop := by
    apply tendsto_atTop_of_eventually_lintegral hMon (fun _ => measurableSet_Icc) f _ ?_ hInt
    filter_upwards [eventually_ge_atTop M] with n hn
    exact R.ofReal_fellerPotential_variableAnchor_upper hc hk (hUI n) hq (hQM n hn)
  apply tendsto_atTop.mpr
  intro K
  obtain ⟨n,hn,hnM⟩ := ((tendsto_atTop.mp hlim K).and (eventually_ge_atTop M)).exists
  have hNear := (tendsto_scalarEndpointStartFilter I (scalarAbsorbingUpper I)).eventually
    (lt_mem_nhds (coe_lt_scalarAbsorbingUpper R.isOpen (hUI n)))
  filter_upwards [hNear] with x hx
  have hxge : E.upper n ≤ x.val := (EReal.coe_lt_coe_iff.mp hx).le
  refine hn.trans ((ENNReal.ofReal_le_ofReal_iff (R.fellerPotential_nonneg hc hk x.property hq)).mp ?_)
  rw [R.ofReal_fellerPotential_variableAnchor_upper hc hk (hUI n) hq (hQM n hnM),
    R.ofReal_fellerPotential_variableAnchor_upper hc hk x.property hq ((hQM n hnM).trans hxge)]
  exact lintegral_mono_set (fun _ hz => ⟨hz.1, hz.2.trans hxge⟩)

end ScalarDiffusionRegularOn

end InterlacingDiffusions
