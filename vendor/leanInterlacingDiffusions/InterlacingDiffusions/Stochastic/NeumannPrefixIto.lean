module

public import InterlacingDiffusions.Stochastic.ScalarItoFiniteVariationLocal
public import InterlacingDiffusions.Stochastic.C12ReflectedPrefixData
public import InterlacingDiffusions.Analysis.ScalarResolventPrimitive

/-! Prefix-local Itô representation for a test whose derivative vanishes at
the actual reflecting contacts. The terminal integral keeps its explicit
clipped noise so it can be compared with a common lifetime integral. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ReflectedPrefixEquation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : Ω → C(ℝ≥0, ℝ)} {τ : Ω → ℝ≥0}
  (S : ReflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b l u τ)

def clippedTestNoise (f : ℝ → ℝ) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => realAmplitudeClip n (deriv f (S.auxiliaryPath t ω) * S.noise t ω)

theorem clippedTestNoise_regular (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (n : ℕ) :
    StronglyAdapted ℱ (S.clippedTestNoise f n) ∧
    (∀ᵐ ω ∂P, Continuous (fun t => S.clippedTestNoise f n t ω)) ∧
    (∀ᵐ ω ∂P, ∀ t, ‖S.clippedTestNoise f n t ω‖ ≤ ((n : ℝ≥0) : ℝ)) := by
  have hf' : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  refine ⟨?_,?_,Eventually.of_forall fun ω t => realAmplitudeClip_bound n _⟩
  · intro t
    exact (realAmplitudeClip_continuous n).comp_stronglyMeasurable
      ((hf'.comp_stronglyMeasurable (S.auxiliaryPath_adapted t)).mul (S.noise_adapted t))
  · filter_upwards [S.auxiliaryPath_continuous,S.noise_continuous] with ω hX hN
    exact (realAmplitudeClip_continuous n).comp ((hf'.comp hX).mul hN)

theorem clippedTestNoise_eq_prefix (f : ℝ → ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ≤ τ ω,
      S.clippedTestNoise f n t ω =
        realAmplitudeClip n (deriv f (S.path t ω) * Real.sqrt (2 * a (S.path t ω))) := by
  filter_upwards [S.auxiliaryPath_prefix,S.noise_prefix] with ω hX hN t ht
  change ∀ t ≤ τ ω, S.auxiliaryPath t ω = S.path t ω at hX
  rw [clippedTestNoise,hX t ht,hN t ht]

theorem exists_neumann_test_ito (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (n : ℕ)
    (ha : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, 0 ≤ a (S.path t ω))
    (hCap : ∀ᵐ ω ∂P, ∀ t ≤ τ ω,
      ‖deriv f (S.path t ω) * Real.sqrt (2 * a (S.path t ω))‖ ≤ (n : ℝ))
    (hL : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, S.path t ω = l ω t → deriv f (S.path t ω) = 0)
    (hU : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, S.path t ω = u ω t → deriv f (S.path t ω) = 0) :
    ∃ N : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, Continuous (fun t => N t ω)) ∧
      (∀ t, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (S.clippedTestNoise f n) t ∧
        N t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
      ∀ᵐ ω ∂P, ∀ t ≤ τ ω, f (S.path t ω) - f (S.path 0 ω) = N t ω +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator a b f (S.path r.toNNReal ω) := by
  let X := S.auxiliaryPath
  obtain ⟨J,_,_,⟨N,hN,hJN⟩,hIto⟩ := scalar_ito_C2_finiteVariation_continuous
    hB ℱ hBa hind X S.drift S.noise S.auxiliaryPath_adapted S.auxiliaryPath_continuous S.drift_integrable
    S.noise_adapted S.noise_continuous S.lowerPush S.upperPush S.continuous_lower S.continuous_upper
    S.lower_zero S.upper_zero S.regulator_adapted S.toPrefixSolution.integral_equation f hf
  have hf' : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hf'' := hf.continuous_iteratedDeriv' 2
  refine ⟨N n,(hN n).2.2.1,(hN n).2.2.2.2,?_⟩
  filter_upwards [hIto,hJN,S.auxiliaryPath_prefix,S.auxiliaryPath_continuous,S.noise_prefix,
    S.drift_prefix,S.noise_continuous,S.drift_continuous,ha,hCap,S.toPrefixSolution.lower_contact,S.toPrefixSolution.upper_contact,hL,hU]
    with ω hIto hJN hX hXc hσ hb hσc hbc ha hCap hCL hCU hL hU t ht
  change ∀ s ≤ τ ω, X s ω = S.path s ω at hX
  have hJL : J t ω = N n t ω := by
    apply hJN t n _ t le_rfl
    intro s hs
    rw [hX s (hs.trans ht),hσ s (hs.trans ht)]
    exact hCap s (hs.trans ht)
  have hL0 : (∫ r in Icc (0 : ℝ≥0) t, deriv f (X r ω) ∂(S.lowerPush ω).measure) = 0 := by
    apply Reflection.integral_Icc_eq_zero_of_prefix_contact _
      (fun s => X s ω) (fun s => l ω s) (fun s => deriv f (X s ω)) t t le_rfl
      (ae_mono (Measure.restrict_mono (Iic_subset_Iic.mpr ht) le_rfl) hCL)
    intro s hs hEq
    rw [hX s (hs.trans ht)] at hEq ⊢
    exact hL s (hs.trans ht) hEq
  have hU0 : (∫ r in Icc (0 : ℝ≥0) t, deriv f (X r ω) ∂(S.upperPush ω).measure) = 0 := by
    apply Reflection.integral_Icc_eq_zero_of_prefix_contact _
      (fun s => X s ω) (fun s => u ω s) (fun s => deriv f (X s ω)) t t le_rfl
      (ae_mono (Measure.restrict_mono (Iic_subset_Iic.mpr ht) le_rfl) hCU)
    intro s hs hEq
    rw [hX s (hs.trans ht)] at hEq ⊢
    exact hU s (hs.trans ht) hEq
  let d (r : ℝ) := deriv f (X r.toNNReal ω) * S.drift r.toNNReal ω
  let q (r : ℝ) := iteratedDeriv 2 f (X r.toNNReal ω) * S.noise r.toNNReal ω ^ 2
  have hd : IntegrableOn d (Ioc (0 : ℝ) (t : ℝ)) volume :=
    ((((hf'.comp hXc).mul hbc).comp continuous_real_toNNReal).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hq : IntegrableOn q (Ioc (0 : ℝ) (t : ℝ)) volume :=
    ((((hf''.comp hXc).mul (hσc.pow 2)).comp continuous_real_toNNReal).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hDQ : (∫ r in Ioc (0 : ℝ) (t : ℝ), d r) + (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (t : ℝ), q r) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator a b f (S.path r.toNNReal ω) := by
    rw [← integral_const_mul, ← integral_add hd (hq.const_mul _)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrt : r.toNNReal ≤ τ ω := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    have ha2 : 0 ≤ 2 * a (S.path r.toNNReal ω) := mul_nonneg (by norm_num) (ha _ hrt)
    simp only [d,q,hX _ hrt,hσ _ hrt,hb _ hrt,Real.sq_sqrt ha2,show (2 : ℕ) = 1+1 from rfl,
      iteratedDeriv_succ,iteratedDeriv_zero,scalarDiffusionGenerator]
    ring
  have h := hIto t
  rw [hL0,hU0,sub_self,add_zero,hJL,hX _ ht,hX 0 bot_le] at h
  change f (S.path t ω) - f (S.path 0 ω) = N n t ω + (∫ r in Ioc (0 : ℝ) (t : ℝ), d r) +
    (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (t : ℝ), q r) at h
  linarith only [h,hDQ]

end InterlacingDiffusions.Stochastic.ReflectedPrefixEquation
