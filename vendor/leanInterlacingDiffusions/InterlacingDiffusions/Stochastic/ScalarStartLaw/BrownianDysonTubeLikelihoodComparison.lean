module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonCanonicalTerminalReference
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianEulerOpenComparison
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity

/-! A lower bound for the Brownian likelihood on paths that stay in the
Dyson tube, with a terminal test allowed to dominate the Vandermonde weight
only where it will be used. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

local notation:max "ΩB" n:max => ConstructedBrownianDriverSpace (Fin n)
local notation:max "PB" n:max => constructedBrownianDriverMeasure (Fin n)
local notation:max "BB" n:max => constructedBrownianDriver (Fin n)
local notation:max "ℱB" n:max => constructedBrownianDriverFiltration (Fin n)

/-- A path that stays in the common coordinate tube has terminal increments
bounded by its diameter, using tube membership at both endpoint times. -/
theorem canonicalBrownianDysonPrefixTube_driver_displacement {N : ℕ}
    (y : StrictY (N+1)) (c : ℝ) {r : ℝ} (hr : 0 < r) (T : ℝ≥0) {ω : ΩB (N+1)}
    (hω : ω ∈ brownianDysonPrefixTube (canonicalBrownianDysonRawPath y) c r T)
    (i : Fin (N+1)) :
    |BB (N+1) i T ω - BB (N+1) i 0 ω| ≤ 2*r := by
  have hT := (dist_pi_lt_iff hr).1 (hω T le_rfl) i
  have h0 := (dist_pi_lt_iff hr).1 (hω 0 zero_le) i
  rw [Real.dist_eq] at hT h0
  let a := canonicalBrownianDysonRawPath y T ω i
  let b := canonicalBrownianDysonRawPath y 0 ω i
  have heq : BB (N+1) i T ω - BB (N+1) i 0 ω = a-b := by
    dsimp [a,b,canonicalBrownianDysonRawPath]
    ring
  rw [heq]
  have hab := abs_sub_le a c b
  rw [abs_sub_comm c b] at hab
  change |a-c| < r at hT
  change |b-c| < r at h0
  linarith only [hab,hT,h0]

/-- The Euler Brownian open-prefix law dominates the Dyson tube terminal law,
tested on those terminal points where the test dominates the supplied
multiple of the Vandermonde weight. -/
theorem canonicalBrownianDysonTubeTerminalMeasure_mul_le_lintegral_openSurvival
    {N : ℕ} (y : StrictY (N+1)) (c : ℝ) {r : ℝ} (hr : 0 < r) (T L M : ℝ≥0)
    {pl pu : ℝ} (hchart : Ioo (c-r) (c+r) ⊆ Ioo pl pu)
    {A : Set (Fin (N+1) → ℝ)} (hA : MeasurableSet A)
    {G : (Fin (N+1) → ℝ) → ℝ≥0∞} (hG : Measurable G) (η : ℝ≥0∞)
    (hweight : ∀ z ∈ A, z ∈ Metric.ball (fun _ => c) r → StrictMono z →
      η * ENNReal.ofReal (vandermonde z / vandermonde y.val) ≤ G z) :
    η * ENNReal.ofReal (Real.exp (((N+1 : ℕ) : ℝ) *
      (-(M : ℝ)*(2*r)-(L : ℝ)*(T : ℝ)-(M : ℝ)^2/2*(T : ℝ)))) *
        canonicalBrownianDysonTubeTerminalMeasure y c r T A ≤
      ∫⁻ z, G z ∂openSurvivalTerminalMeasure (PB (N+1))
        (fun u ω i => y.val i + BB (N+1) i u ω - BB (N+1) i 0 ω)
        (interiorStrictChamber (Ioo pl pu) (N+1)) T
        (fun ω => ∏ i, brownianReferenceLikelihood L M T (BB (N+1) i) ω) := by
  let n := N+1
  let X := canonicalBrownianDysonRawPath y
  let Z (u : ℝ≥0) (ω : ΩB n) (i : Fin n) := y.val i + BB n i u ω - BB n i 0 ω
  let U := interiorStrictChamber (Ioo pl pu) n
  let W (ω : ΩB n) := ∏ i, brownianReferenceLikelihood L M T (BB n i) ω
  let C := ENNReal.ofReal (Real.exp ((n : ℝ) *
    (-(M : ℝ)*(2*r)-(L : ℝ)*(T : ℝ)-(M : ℝ)^2/2*(T : ℝ))))
  let w := canonicalBrownianDysonTerminalWeight y T
  let S := (X T ⁻¹' A) ∩ brownianDysonPrefixTube X c r T
  have hS : MeasurableSet S :=
    ((canonicalBrownianDysonRawPath_measurable y T) hA).inter
      (measurableSet_canonicalBrownianDysonPrefixTube y c r T)
  obtain ⟨hB,hBa,_,_,_,_⟩ := constructedBrownianDrivers_contract (Fin n)
  have hBm (i : Fin n) (u : ℝ≥0) : Measurable (BB n i u) :=
    ((hBa i u).mono ((ℱB n).le u)).measurable
  have hZM (u : ℝ≥0) : AEMeasurable (Z u) (PB n) :=
    (Measurable.of_eval fun i => (measurable_const.add (hBm i u)).sub (hBm i 0)).aemeasurable
  have hZ : ∀ᵐ ω ∂PB n, Continuous (fun u => Z u ω) :=
    (ae_all_iff.mpr (fun i => (hB i).cont)).mono fun _ h =>
      continuous_pi fun i => (continuous_const.add (h i)).sub continuous_const
  have hWM : Measurable W := by
    apply Finset.univ.measurable_prod
    intro i _
    unfold brownianReferenceLikelihood
    fun_prop (disch := assumption)
  have hZX : ∀ᵐ ω ∂PB n, ∀ u, Z u ω = X u ω := by
    filter_upwards [ae_all_iff.mpr (fun i => (hB i).eval_zero_ae_eq_zero)] with ω hω u
    refine funext fun i => ?_
    change y.val i + BB n i u ω - BB n i 0 ω = y.val i + BB n i u ω
    rw [hω i,sub_zero]
  have hU : IsOpen U := isOpen_interiorStrictChamber isOpen_Ioo n
  change η * C * canonicalBrownianDysonTubeTerminalMeasure y c r T A ≤
    ∫⁻ z, G z ∂openSurvivalTerminalMeasure (PB n) Z U T W
  rw [canonicalBrownianDysonTubeTerminalMeasure_apply y c r T hA,
    lintegral_openSurvivalTerminalMeasure (PB n) Z T hZM hZ hU W hWM.aemeasurable G hG]
  change η * C * (∫⁻ ω in S, w ω ∂PB n) ≤ _
  rw [← lintegral_indicator hS w,
    ← lintegral_const_mul (η * C) ((measurable_canonicalBrownianDysonTerminalWeight y T).indicator hS)]
  apply lintegral_mono_ae
  filter_upwards [hZX] with ω hω
  by_cases hs : ω ∈ S
  · have ⟨ha,htube⟩ := hs
    by_cases hAalive : ω ∈ canonicalBrownianDysonSurvival y T
    · have hInside : ω ∈ ({ω | ∀ u ≤ T, Z u ω ∈ U} : Set (ΩB n)) := by
        intro u hu
        rw [hω u]
        refine ⟨hAalive u hu,fun i => hchart ?_⟩
        have hi := (dist_pi_lt_iff hr).1 (htube u hu) i
        rw [Real.dist_eq,abs_lt] at hi
        exact ⟨by linarith only [hi.1],by linarith only [hi.2]⟩
      have hWt := hweight (X T ω) ha (htube T le_rfl) (hAalive T le_rfl)
      have hC : C ≤ W ω := prod_brownianReferenceLikelihood_lower _ L M T ω (2*r)
        (canonicalBrownianDysonPrefixTube_driver_displacement y c hr T htube)
      rw [indicator_of_mem hs,indicator_of_mem hInside,hω T]
      unfold canonicalBrownianDysonTerminalWeight
      rw [indicator_of_mem hAalive]
      calc
        _ = C * (η * ENNReal.ofReal (vandermonde (X T ω) / vandermonde y.val)) := by ac_rfl
        _ ≤ W ω * G (X T ω) := mul_le_mul' hC hWt
    · rw [indicator_of_mem hs]
      unfold canonicalBrownianDysonTerminalWeight
      rw [indicator_of_notMem hAalive,mul_zero]
      exact zero_le
  · rw [indicator_of_notMem hs,mul_zero]
    exact zero_le

end InterlacingDiffusions.Stochastic.ScalarStartLaw
