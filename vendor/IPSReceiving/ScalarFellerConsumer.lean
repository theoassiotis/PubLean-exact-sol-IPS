import ExactSolIPS.CompactStoppedDynkinBridge
import CompactFamilyConsumer
import ExactSolIPS.ReflectedBiorthogonality
import InterlacingDiffusions.Stochastic.FellerNonarrival

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology Interval

noncomputable section

/-- The exact polynomial coefficients satisfy the regularity used in the
upstream scalar existence and nonarrival results. -/
theorem scalarRegularOfPositive (I : Interval) (C : Coefficients)
    (h : ∀ y ∈ I.carrier, 0 < C.a y) : ScalarDiffusionRegularOn C.a C.b I.carrier := by
  refine ⟨I.isOpen_carrier, ⟨?_⟩, ?_, h, ?_⟩
  · intro a ha b hb z hz
    exact ⟨ha.1.trans_le (by exact_mod_cast hz.1), lt_of_le_of_lt (by exact_mod_cast hz.2) hb.2⟩
  · exact (((contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)).add
      contDiff_const).contDiffOn
  · exact ((continuous_const.mul continuous_id).add continuous_const).continuousOn

private theorem scale_at_one (C : Coefficients) (c : ℝ) :
    scalarScaleDensity C.a C.b c 1 = scaleDensity C c := by
  funext z
  simp [scalarScaleDensity, scaleDensity]

private theorem speed_at_one (C : Coefficients) (c : ℝ) :
    scalarSpeedDensity C.a C.b c 1 = speedDensity C c := by
  funext z
  simp only [scalarSpeedDensity, speedDensity, scale_at_one]

private theorem speed_nonnegative (I : Interval) (C : Coefficients) {c q : ℝ}
    (h : ∀ y ∈ I.carrier, 0 < C.a y) (hq : q ∈ I.carrier) : 0 ≤ speedDensity C c q :=
  div_nonneg zero_le_one (mul_nonneg (h q hq).le (Real.exp_pos _).le)

/-- Lower Feller Σ with the paper's normalization equals upstream Σ at
normalization one and the same point for the scale and splitting anchor. -/
theorem lowerSigma_eq_paper (I : Interval) (C : Coefficients) {c : ℝ}
    (h : ∀ y ∈ I.carrier, 0 < C.a y) (hc : c ∈ I.carrier) :
    scalarFellerLowerSigma C.a C.b I.carrier c 1 c = fellerSigma I C c End.lower := by
  unfold scalarFellerLowerSigma scalarFellerSigma fellerSigma End.side
  apply setLIntegral_congr_fun (I.measurableSet_carrier.inter measurableSet_Iic)
  intro z hz
  have hnonpos : (∫ y in c..z, speedDensity C c y) ≤ 0 := by
    rw [intervalIntegral.integral_symm]
    exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hz.2 fun y hy =>
      speed_nonnegative I C h ((scalarRegularOfPositive I C h).ordConnected.out hz.1 hc hy))
  simp only [scalarSpeedPrimitive, scale_at_one, speed_at_one, intervalIntegral.integral_same,
    zero_sub, abs_of_nonpos hnonpos]
  rw [mul_comm]

/-- Upper Feller Σ is the upper-side signed speed increment, which is
nonnegative there. This check includes unbounded physical intervals. -/
theorem upperSigma_eq_paper (I : Interval) (C : Coefficients) {c : ℝ}
    (h : ∀ y ∈ I.carrier, 0 < C.a y) (hc : c ∈ I.carrier) :
    scalarFellerUpperSigma C.a C.b I.carrier c 1 c = fellerSigma I C c End.upper := by
  unfold scalarFellerUpperSigma fellerSigma End.side
  apply setLIntegral_congr_fun (I.measurableSet_carrier.inter measurableSet_Ici)
  intro z hz
  have hnonneg : 0 ≤ ∫ y in c..z, speedDensity C c y :=
    intervalIntegral.integral_nonneg hz.2 fun y hy =>
      speed_nonnegative I C h ((scalarRegularOfPositive I C h).ordConnected.out hc hz.1 hy)
  simp only [scalarFellerIntegrand, scalarSpeedPrimitive, scale_at_one, speed_at_one,
    intervalIntegral.integral_same, sub_zero, abs_of_nonneg hnonneg]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {C : Coefficients} {I : Interval} {N : ℕ} {x : ℝ} {E : ScalarInteriorExhaustion I.carrier x}

/-- Both branches (natural and entrance) of Definition 1.1 imply the two
upper/lower Σ divergences for the actual level drift. -/
theorem levelLifetime_eq_top_of_standing (h : Standing I C N) (i : Fin N)
    (S : ScalarInteriorFamily μ B hB F hBa hind (C.atLevel N (i.val + 1)).a
      (C.atLevel N (i.val + 1)).b E) :
    ∀ᵐ ω ∂μ, S.lifetime ω = ⊤ := by
  let D := C.atLevel N (i.val + 1)
  have hD : ∀ y ∈ I.carrier, 0 < D.a y := h.1
  obtain ⟨c, hc, hs⟩ := h.2
  have hSigma : ∀ e : End, fellerSigma I D c e = ⊤ := by
    intro e
    rcases hs i e with hNat | hEnt
    · exact hNat.1
    · exact hEnt.1
  exact S.lifetime_eq_top_ae_of_both_fellerSigma_eq_top (scalarRegularOfPositive I D hD)
    hc (by norm_num : (0 : ℝ) < 1) hc
    ((lowerSigma_eq_paper I D hD hc).trans (hSigma End.lower))
    ((upperSigma_eq_paper I D hD hc).trans (hSigma End.upper))

#print axioms levelLifetime_eq_top_of_standing
