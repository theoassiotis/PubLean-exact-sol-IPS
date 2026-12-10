module

public import InterlacingDiffusions.Stochastic.CompactExitScaleLyapunov
public import InterlacingDiffusions.Analysis.ScalarDiffusionFeller
import Mathlib.Tactic

/-! Appendix 6 inaccessible endpoint criterion: the actual stopped interior
SDE cannot reach an endpoint whose source scale-speed quantity `Σ` diverges. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval
namespace InterlacingDiffusions

/-- The integrand of the signed double primitive for Feller's criterion. -/
def scalarFellerIntegrand (a b : ℝ → ℝ) (c k x z : ℝ) : ℝ :=
  scalarScaleDensity a b c k z * (scalarSpeedPrimitive a b c k z - scalarSpeedPrimitive a b c k x)

/-- The potential has formal generator one and vanishes at its interior anchor. -/
def scalarFellerPotential (a b : ℝ → ℝ) (c k x z : ℝ) : ℝ :=
  ∫ y in x..z, scalarFellerIntegrand a b c k x y

/-- The left endpoint quantity `Σ(l)` of Appendix 6, with interior anchor `x`. -/
abbrev scalarFellerLowerSigma (a b : ℝ → ℝ) (I : Set ℝ) (c k x : ℝ) : ℝ≥0∞ :=
  scalarFellerSigma a b c k x (I ∩ Iic x)

/-- The analogous right endpoint quantity `Σ(r)`. -/
def scalarFellerUpperSigma (a b : ℝ → ℝ) (I : Set ℝ) (c k x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in I ∩ Ici x, ENNReal.ofReal (scalarFellerIntegrand a b c k x y)

namespace ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

theorem speedPrimitive_monotoneOn {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) :
    MonotoneOn (scalarSpeedPrimitive a b c k) I := by
  intro u hu v hv huv
  apply sub_nonneg.mp
  rw [R.speedPrimitive_sub hc hk hv hu]
  exact intervalIntegral.integral_nonneg huv
    (fun y hy => (R.speedDensity_pos hk (R.ordConnected.out hu hv hy)).le)

theorem fellerIntegrand_contDiffOn {c k x : ℝ} (hc : c ∈ I) (hk : 0 < k) :
    ContDiffOn ℝ 1 (scalarFellerIntegrand a b c k x) I := by
  have hM : ContDiffOn ℝ 1 (scalarSpeedPrimitive a b c k) I := by
    rw [show (1 : WithTop ℕ∞) = 0+1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen R.isOpen]
    refine ⟨fun z hz => (R.hasDerivAt_speedPrimitive hc hz hk).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (R.speedDensity_continuousOn hc hk).congr fun z hz =>
      (R.hasDerivAt_speedPrimitive hc hz hk).deriv
  exact (R.scaleDensity_contDiffOn hc k).mul (hM.sub contDiffOn_const)

theorem hasDerivAt_fellerPotential {c k x z : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hx : x ∈ I) (hz : z ∈ I) :
    HasDerivAt (scalarFellerPotential a b c k x) (scalarFellerIntegrand a b c k x z) z := by
  have hcont := (R.fellerIntegrand_contDiffOn (x := x) hc hk).continuousOn
  exact intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono (R.ordConnected.uIcc_subset hx hz)).intervalIntegrable)
    (hcont.stronglyMeasurableAtFilter R.isOpen z hz) (hcont.continuousAt (R.isOpen.mem_nhds hz))

theorem fellerPotential_contDiffOn {c k x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hx : x ∈ I) :
    ContDiffOn ℝ 2 (scalarFellerPotential a b c k x) I := by
  rw [show (2 : WithTop ℕ∞) = 1+1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen R.isOpen]
  refine ⟨fun z hz => (R.hasDerivAt_fellerPotential hc hk hx hz).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  exact (R.fellerIntegrand_contDiffOn hc hk).congr fun z hz =>
    (R.hasDerivAt_fellerPotential hc hk hx hz).deriv

theorem fellerPotential_generator {c k x z : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hx : x ∈ I) (hz : z ∈ I) :
    scalarDiffusionGenerator a b (scalarFellerPotential a b c k x) z = 1 := by
  have hd : deriv (scalarFellerPotential a b c k x) =ᶠ[𝓝 z] scalarFellerIntegrand a b c k x := by
    filter_upwards [R.isOpen.mem_nhds hz] with y hy
    exact (R.hasDerivAt_fellerPotential hc hk hx hy).deriv
  have hI : HasDerivAt (scalarFellerIntegrand a b c k x)
      ((-(b z/a z)*scalarScaleDensity a b c k z)*
        (scalarSpeedPrimitive a b c k z-scalarSpeedPrimitive a b c k x)+
        scalarScaleDensity a b c k z*scalarSpeedDensity a b c k z) z :=
    (R.hasDerivAt_scaleDensity hc hz k).mul
      ((R.hasDerivAt_speedPrimitive hc hz hk).sub_const (scalarSpeedPrimitive a b c k x))
  rw [scalarDiffusionGenerator, hd.deriv_eq, hI.deriv,
    (R.hasDerivAt_fellerPotential hc hk hx hz).deriv, scalarFellerIntegrand, scalarSpeedDensity]
  field_simp [(R.positive z hz).ne', (scalarScaleDensity_pos a b c hk z).ne']
  ring

theorem fellerIntegrand_nonpos {c k x z : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hx : x ∈ I) (hz : z ∈ I) (hzx : z ≤ x) :
    scalarFellerIntegrand a b c k x z ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (scalarScaleDensity_pos a b c hk z).le
    (sub_nonpos.mpr (R.speedPrimitive_monotoneOn hc hk hz hx hzx))

theorem fellerIntegrand_nonneg {c k x z : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hx : x ∈ I) (hz : z ∈ I) (hxz : x ≤ z) :
    0 ≤ scalarFellerIntegrand a b c k x z :=
  mul_nonneg (scalarScaleDensity_pos a b c hk z).le
    (sub_nonneg.mpr (R.speedPrimitive_monotoneOn hc hk hx hz hxz))

theorem fellerPotential_nonneg {c k x z : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hx : x ∈ I) (hz : z ∈ I) :
    0 ≤ scalarFellerPotential a b c k x z := by
  unfold scalarFellerPotential
  rcases le_total x z with hxz | hzx
  · apply intervalIntegral.integral_nonneg hxz
    intro y hy
    exact R.fellerIntegrand_nonneg hc hk hx (R.ordConnected.out hx hz hy) hy.1
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg hzx
    intro y hy
    exact neg_nonneg.mpr (R.fellerIntegrand_nonpos hc hk hx (R.ordConnected.out hz hx hy) hy.2)


theorem ofReal_fellerPotential_lower_eq {c k x z : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hx : x ∈ I) (hz : z ∈ I) (hzx : z ≤ x) :
    ENNReal.ofReal (scalarFellerPotential a b c k x z) =
      ∫⁻ y in Ioc z x, ENNReal.ofReal (-scalarFellerIntegrand a b c k x y) := by
  have hInt : IntervalIntegrable (fun y => -scalarFellerIntegrand a b c k x y) volume z x :=
    (((R.fellerIntegrand_contDiffOn (x := x) hc hk).continuousOn.neg).mono
    (R.ordConnected.uIcc_subset hz hx)).intervalIntegrable
  have hInt' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hzx).mp hInt
  have hPos : 0 ≤ᵐ[volume.restrict (Ioc z x)] (fun y => -scalarFellerIntegrand a b c k x y) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hy =>
      neg_nonneg.mpr (R.fellerIntegrand_nonpos hc hk hx
        (R.ordConnected.out hz hx (Ioc_subset_Icc_self hy)) hy.2)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt' hPos,
    scalarFellerPotential, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
    intervalIntegral.integral_of_le hzx]

theorem ofReal_fellerPotential_upper_eq {c k x z : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hx : x ∈ I) (hz : z ∈ I) (hxz : x ≤ z) :
    ENNReal.ofReal (scalarFellerPotential a b c k x z) =
      ∫⁻ y in Icc x z, ENNReal.ofReal (scalarFellerIntegrand a b c k x y) := by
  have hInt' : IntegrableOn (scalarFellerIntegrand a b c k x) (Icc x z) volume :=
    ((R.fellerIntegrand_contDiffOn (x := x) hc hk).continuousOn.mono
      (R.ordConnected.out hx hz)).integrableOn_compact isCompact_Icc
  have hPos : 0 ≤ᵐ[volume.restrict (Icc x z)] (scalarFellerIntegrand a b c k x) :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hy =>
      R.fellerIntegrand_nonneg hc hk hx (R.ordConnected.out hx hz hy) hy.1
  rw [← ofReal_integral_eq_lintegral_ofReal hInt' hPos, integral_Icc_eq_integral_Ioc,
    scalarFellerPotential, intervalIntegral.integral_of_le hxz]

end ScalarDiffusionRegularOn

private theorem tendsto_atTop_of_setLIntegral_exhaustion (S : ℕ → Set ℝ)
    (hS : Monotone S) (hSm : ∀ n, MeasurableSet (S n))
    (f : ℝ → ℝ≥0∞) (g : ℕ → ℝ)
    (hg : ∀ᶠ n in atTop, ENNReal.ofReal (g n) = ∫⁻ y in S n, f y)
    (hInf : (∫⁻ y in ⋃ n, S n, f y) = ⊤) :
    Tendsto g atTop atTop := by
  let μ := volume.withDensity f
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hS
  have htop : μ (⋃ n, S n) = ⊤ := by
    change volume.withDensity f (⋃ n, S n) = ⊤
    rw [withDensity_apply _ (MeasurableSet.iUnion hSm), hInf]
  rw [htop] at hlim
  refine ENNReal.tendsto_ofReal_nhds_top.mp (hlim.congr' ?_)
  filter_upwards [hg] with n hn
  simpa only [Function.comp_apply, μ, withDensity_apply _ (hSm n)] using hn.symm

namespace ScalarInteriorExhaustion

variable {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} (E : ScalarInteriorExhaustion I x)

theorem iUnion_Ioc_lower_eq (hI : OrdConnected I) {q : ℝ} (hq : q ∈ I) :
    (⋃ n, Ioc (E.lower n) q) = I ∩ Iic q := by
  ext y
  constructor
  · intro hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    have hL : E.lower n ∈ I :=
      E.inside n ⟨le_rfl, ((E.lower_initial n).trans (E.upper_initial n)).le⟩
    exact ⟨hI.out hL hq (Ioc_subset_Icc_self hn), hn.2⟩
  · rintro ⟨hyI, hyq⟩
    obtain ⟨n, hn⟩ := E.covers y hyI
    exact mem_iUnion.mpr ⟨n, hn.1, hyq⟩

theorem iUnion_Icc_upper_eq (hI : OrdConnected I) {q : ℝ} (hq : q ∈ I) :
    (⋃ n, Icc q (E.upper n)) = I ∩ Ici q := by
  ext y
  constructor
  · intro hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    have hU : E.upper n ∈ I :=
      E.inside n ⟨((E.lower_initial n).trans (E.upper_initial n)).le, le_rfl⟩
    exact ⟨hI.out hq hU hn, hn.1⟩
  · rintro ⟨hyI, hqy⟩
    obtain ⟨n, hn⟩ := E.covers y hyI
    exact mem_iUnion.mpr ⟨n, hqy, hn.2.le⟩

theorem fellerPotential_lower_tendsto_of_lowerSigma_eq_top
    (R : ScalarDiffusionRegularOn a b I) {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerLowerSigma a b I c k q = ⊤) :
    Tendsto (fun n => scalarFellerPotential a b c k q (E.lower n)) atTop atTop := by
  have hs : Monotone (fun n => Ioc (E.lower n) q) :=
    fun _ _ h _ hy => ⟨(E.lower_antitone h).trans_lt hy.1, hy.2⟩
  apply tendsto_atTop_of_setLIntegral_exhaustion (fun n => Ioc (E.lower n) q) hs
    (fun _ => measurableSet_Ioc) (fun y => ENNReal.ofReal (-scalarFellerIntegrand a b c k q y))
  · obtain ⟨N,hN⟩ := E.covers q hq
    filter_upwards [eventually_ge_atTop N] with n hn
    exact R.ofReal_fellerPotential_lower_eq hc hk hq
      (E.inside n ⟨le_rfl, ((E.lower_initial n).trans (E.upper_initial n)).le⟩)
      ((E.lower_antitone hn).trans hN.1.le)
  · rw [E.iUnion_Ioc_lower_eq R.ordConnected hq, ← hSigma]
    unfold scalarFellerLowerSigma scalarFellerSigma
    apply setLIntegral_congr_fun (R.isOpen.measurableSet.inter measurableSet_Iic)
    intro y _
    unfold scalarFellerIntegrand
    apply congrArg ENNReal.ofReal
    ring

theorem fellerPotential_upper_tendsto_of_upperSigma_eq_top
    (R : ScalarDiffusionRegularOn a b I) {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerUpperSigma a b I c k q = ⊤) :
    Tendsto (fun n => scalarFellerPotential a b c k q (E.upper n)) atTop atTop := by
  have hs : Monotone (fun n => Icc q (E.upper n)) :=
    fun _ _ h _ hy => ⟨hy.1, hy.2.trans (E.upper_monotone h)⟩
  apply tendsto_atTop_of_setLIntegral_exhaustion (fun n => Icc q (E.upper n)) hs
    (fun _ => measurableSet_Icc) (fun y => ENNReal.ofReal (scalarFellerIntegrand a b c k q y))
  · obtain ⟨N,hN⟩ := E.covers q hq
    filter_upwards [eventually_ge_atTop N] with n hn
    exact R.ofReal_fellerPotential_upper_eq hc hk hq
      (E.inside n ⟨((E.lower_initial n).trans (E.upper_initial n)).le, le_rfl⟩)
      (hN.2.le.trans (E.upper_monotone hn))
  · rwa [E.iUnion_Icc_upper_eq R.ordConnected hq]

end ScalarInteriorExhaustion
end InterlacingDiffusions
