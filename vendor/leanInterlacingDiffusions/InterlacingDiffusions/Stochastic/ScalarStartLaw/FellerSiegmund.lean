module

public import InterlacingDiffusions.Stochastic.FellerNonarrival
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryConservativeExhaustionSiegmund
import Mathlib.Tactic

/-! The exact Appendix 6 scale-speed interchange and the actual natural-end
Siegmund identity in the two-natural-end configuration. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions

/-- The left quantity `N(l)` from Appendix 6. -/
abbrev scalarFellerLowerN (a b : ℝ → ℝ) (I : Set ℝ) (c k x : ℝ) : ℝ≥0∞ :=
  scalarFellerN a b c k x (I ∩ Iic x)

/-- The corresponding right quantity `N(r)`. -/
def scalarFellerUpperN (a b : ℝ → ℝ) (I : Set ℝ) (c k x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in I ∩ Ici x, ENNReal.ofReal (scalarSpeedDensity a b c k y *
    (scalarScalePrimitive a b c k y - scalarScalePrimitive a b c k x))

namespace ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

theorem dual_fellerLowerSigma_eq_lowerN {c k x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hx : x ∈ I) :
    scalarFellerLowerSigma a (fun z => deriv a z - b z) I c (1 / (a c * k)) x =
      scalarFellerLowerN a b I c k x :=
  R.dual_fellerSigma hc hk hx (R.isOpen.measurableSet.inter measurableSet_Iic) inter_subset_left

theorem dual_fellerUpperSigma_eq_upperN {c k x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hx : x ∈ I) :
    scalarFellerUpperSigma a (fun z => deriv a z - b z) I c (1 / (a c * k)) x =
      scalarFellerUpperN a b I c k x := by
  unfold scalarFellerUpperSigma scalarFellerUpperN
  exact setLIntegral_congr_fun (R.isOpen.measurableSet.inter measurableSet_Ici) fun z hz => by
    simp only [scalarFellerIntegrand, R.dual_scaleDensity hc hz.1 hk,
      R.dual_speedPrimitive hc hz.1 hk, R.dual_speedPrimitive hc hx hk]

theorem dual_fellerLowerN_eq_lowerSigma {c k x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hx : x ∈ I) :
    scalarFellerLowerN a (fun z => deriv a z - b z) I c (1 / (a c * k)) x =
      scalarFellerLowerSigma a b I c k x :=
  R.dual_fellerN hc hk hx (R.isOpen.measurableSet.inter measurableSet_Iic) inter_subset_left

theorem dual_fellerUpperN_eq_upperSigma {c k x : ℝ} (hc : c ∈ I) (hk : 0 < k) (hx : x ∈ I) :
    scalarFellerUpperN a (fun z => deriv a z - b z) I c (1 / (a c * k)) x =
      scalarFellerUpperSigma a b I c k x := by
  unfold scalarFellerUpperSigma scalarFellerUpperN
  exact setLIntegral_congr_fun (R.isOpen.measurableSet.inter measurableSet_Ici) fun z hz => by
    simp only [scalarFellerIntegrand, R.dual_speedDensity hc hz.1 hk,
      R.dual_scalePrimitive hc hz.1 hk, R.dual_scalePrimitive hc hx hk]

end ScalarDiffusionRegularOn

namespace Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

/-- The natural/natural source case of Lemma 2.2 for the two actual
open-interval laws. Both physical ends are natural in the Appendix 6
integral sense, and the source scale-speed swap supplies dual nonarrival. -/
theorem lifetime_siegmund_of_natural_feller_ends
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {k q : ℝ} (hk : 0 < k) (hq : q ∈ I)
    (hL : scalarFellerLowerSigma a b I c k q = ⊤) (hU : scalarFellerUpperSigma a b I c k q = ⊤)
    (hNL : scalarFellerLowerN a b I c k q = ⊤) (hNU : scalarFellerUpperN a b I c k q = ⊤)
    (x y : I) (t : ℝ≥0) :
    (F.kernel R (x,t)).real (Iic y.val) = (G.kernel R.dual (y,t)).real (Ici x.val) := by
  have hLdual := (R.dual_fellerLowerSigma_eq_lowerN hc hk hq).trans hNL
  have hUdual := (R.dual_fellerUpperSigma_eq_upperN hc hk hq).trans hNU
  exact lifetime_siegmund_of_nonarrival F G R hc hnull x y
    ((F.interior x).lifetime_eq_top_ae_of_both_fellerSigma_eq_top R hc hk hq hL hU)
    ((G.interior y).lifetime_eq_top_ae_of_both_fellerSigma_eq_top R.dual hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) hq hLdual hUdual) t

end Stochastic.ScalarStartLaw
end InterlacingDiffusions
