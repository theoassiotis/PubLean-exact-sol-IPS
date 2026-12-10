module

public import InterlacingDiffusions.Stochastic.StoppedCanonicalLocalIto
public import InterlacingDiffusions.Stochastic.C12ReflectedPrefixData
public import InterlacingDiffusions.Stochastic.ScalarItoFiniteVariationLocal
import InterlacingDiffusions.Reflection.StieltjesMesh
public import InterlacingDiffusions.Analysis.ScalarDiffusionC2Extension
public import InterlacingDiffusions.Analysis.ScalarResolventPrimitive

/-! A scalar stopped Dynkin bound on an actual reflected prefix. Vanishing
contact derivatives remove only the Stieltjes terms. The generator need
only have an upper bound, and all coefficient estimates are local. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ}
  {lower upper : Ω → C(ℝ≥0, ℝ)} {cutoff : Ω → ℝ≥0}
  (S : ReflectedPrefixEquation P B hB ℱ hBa hind (fun r => Real.sqrt (2*a r)) b
    lower upper cutoff) (R : ScalarDiffusionRegularOn a b I)

include R in
set_option maxHeartbeats 1500000 in
/-- The exact generator mean through a common reflected cutoff. The
two contact assumptions are used only against the actual pushes. -/
theorem ReflectedPrefixEquation.multilevel_random_closed_exit_dynkin_mean
    {l u : ℝ} {x₀ : Ω → ℝ} (hlu : l ≤ u) (hseg : Icc l u ⊆ I)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f I)
    (hinit : ∀ᵐ ω ∂P, S.path 0 ω = x₀ ω)
    (hInitial : Integrable (fun ω => f (x₀ ω)) P)
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T t : ℝ≥0) (ht : t ≤ T)
    (hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q T ω) ≤ cutoff ω)
    (htrace : ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime q T ω), S.path s ω ∈ Icc l u)
    (hL : ∀ᵐ ω ∂P, 0 < min t (boundedClosedExitTime q T ω) →
      ∀ s ≤ min t (boundedClosedExitTime q T ω), S.path s ω = lower ω s → deriv f (S.path s ω) = 0)
    (hU : ∀ᵐ ω ∂P, 0 < min t (boundedClosedExitTime q T ω) →
      ∀ s ≤ min t (boundedClosedExitTime q T ω), S.path s ω = upper ω s → deriv f (S.path s ω) = 0) :
    let ρ (ω : Ω) := min t (boundedClosedExitTime q T ω)
    let G (ω : Ω) := ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), scalarDiffusionGenerator a b f (S.path r.toNNReal ω)
    Integrable (fun ω => f (S.path (ρ ω) ω)) P ∧ Integrable G P ∧
      (∫ ω, f (S.path (ρ ω) ω) ∂P) - (∫ ω, f (x₀ ω) ∂P) = ∫ ω, G ω ∂P := by
  intro ρ G
  obtain ⟨g,hgc,_,⟨C₁,C₂,hg₁,hg₂⟩,heq⟩ := exists_scalar_C2_segment_extension R.isOpen hf hlu hseg
  let X := S.auxiliaryPath
  have hXc := S.auxiliaryPath_continuous
  have hXa := S.auxiliaryPath_adapted
  have hgd : Continuous (deriv g) := by
    simpa only [iteratedDeriv_one] using hgc.continuous_iteratedDeriv 1 (by norm_num)
  have hgdd : Continuous (iteratedDeriv 2 g) := hgc.continuous_iteratedDeriv' 2
  let W (s : ℝ≥0) (ω : Ω) := deriv g (X s ω) * S.noise s ω
  have hWa : StronglyAdapted ℱ W := fun s =>
    (hgd.comp_stronglyMeasurable (hXa s)).mul (S.noise_adapted s)
  have hWc : ∀ᵐ ω ∂P, Continuous (W · ω) := by
    filter_upwards [hXc,S.noise_continuous] with ω hx hn
    exact (hgd.comp hx).mul hn
  obtain ⟨J,hJa,hJc,hJs,hIto⟩ := scalar_ito_C2_finiteVariation_continuous hB ℱ hBa hind
    X S.drift S.noise hXa hXc S.drift_integrable S.noise_adapted S.noise_continuous
    S.lowerPush S.upperPush S.continuous_lower S.continuous_upper S.lower_zero S.upper_zero
    S.regulator_adapted S.toPrefixSolution.integral_equation g hgc
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul R.diffusion.continuousOn)).mono hseg)
  have hWb : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ‖W s ω‖ ≤ (C₁ * (N.toNNReal) : ℝ≥0) := by
    filter_upwards [S.noise_prefix,hcut,htrace] with ω hn hc htr s hs
    have hnoise : ‖S.noise s ω‖ ≤ (N.toNNReal : ℝ) := by
      rw [hn s (hs.trans hc)]
      exact (hN _ (htr s hs)).trans (Real.le_coe_toNNReal N)
    simpa only [W,norm_mul,NNReal.coe_mul] using
      mul_le_mul (hg₁ (X s ω)) hnoise (norm_nonneg _) C₁.coe_nonneg
  have hM := canonicalLocalItoSpec_closed_exit_prefix_mean hB ℱ hBa hind
    W hWa hWc J ⟨hJa,hJc,hJs⟩ q hqa hqc T t ht (C₁*N.toNNReal) hWb
  let V (s : ℝ≥0) (ω : Ω) : Fin 1 → ℝ := fun _ => S.path s ω
  have hVa : StronglyAdapted ℱ V := by
    intro s
    let : MeasurableSpace Ω := ℱ s
    exact (Measurable.of_eval (fun _ => (S.adapted s).measurable)).stronglyMeasurable
  have hVc : ∀ᵐ ω ∂P, Continuous (V · ω) :=
    S.continuous_path.mono (fun ω hc => continuous_pi (fun _ => hc))
  have hXρ : AEStronglyMeasurable (fun ω => S.path (ρ ω) ω) P :=
    (continuous_apply (0 : Fin 1)).comp_aestronglyMeasurable
      (closed_exit_stopped_vector_aestronglyMeasurable ℱ q hqa hqc 1 V hVa hVc T t)
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn.mono hseg)
  have hρf : (fun ω => f (S.path (ρ ω) ω)) =ᵐ[P] (fun ω => g (S.path (ρ ω) ω)) :=
    htrace.mono (fun ω htr => (heq _ (htr (ρ ω) le_rfl)).self_of_nhds.symm)
  have hFi : Integrable (fun ω => f (S.path (ρ ω) ω)) P :=
    Integrable.of_bound ((hgc.continuous.comp_aestronglyMeasurable hXρ).congr hρf.symm) D
      (htrace.mono (fun ω htr => hD _ (htr (ρ ω) le_rfl)))
  let A (ω : Ω) (r : ℝ) := deriv g (X r.toNNReal ω) * S.drift r.toNNReal ω
  let Q (ω : Ω) (r : ℝ) := iteratedDeriv 2 g (X r.toNNReal ω) * S.noise r.toNNReal ω^2
  have h₂ : iteratedDeriv 2 g = deriv (deriv g) := by
    rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
  have hpt : ∀ᵐ ω ∂P, f (S.path (ρ ω) ω) - f (x₀ ω) - J (ρ ω) ω = G ω := by
    filter_upwards [hIto,S.auxiliaryPath_prefix,S.noise_prefix,S.drift_prefix,S.drift_continuous,
      S.noise_continuous,hXc,S.toPrefixSolution.lower_contact,S.toPrefixSolution.upper_contact,
      hinit,hcut,htrace,hL,hU] with ω hIt hX hn hb hbc hnc hxc hcL hcU hi hc htr hNL hNU
    change ∀ s ≤ cutoff ω, X s ω = S.path s ω at hX
    have hde (s : ℝ≥0) (hs : s ≤ ρ ω) :
        deriv g (X s ω) = deriv f (S.path s ω) := by
      rw [hX s (hs.trans hc),(heq _ (htr s hs)).deriv_eq]
    have zeroContact (k : StieltjesFunction ℝ≥0) (wall : ℝ≥0 → ℝ)
        (hC : ∀ᵐ s ∂k.measure.restrict (Iic (cutoff ω)), X s ω = wall s)
        (hN : 0 < ρ ω → ∀ s ≤ ρ ω, S.path s ω = wall s → deriv f (S.path s ω) = 0) :
        (∫ s in Icc 0 (ρ ω), deriv g (X s ω) ∂k.measure) = 0 := by
      rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ ρ ω) with hzero | hpos
      · rw [← hzero]
        change (∫ s in Icc (0 : ℝ≥0) 0, deriv g (X s ω) ∂k.measure) = 0
        rw [Icc_self, Measure.restrict_eq_zero.mpr (Reflection.stieltjes_measure_singleton_zero k),
          integral_zero_measure]
      · exact Reflection.integral_Icc_eq_zero_of_prefix_contact k.measure (X · ω) wall
          (fun s => deriv g (X s ω)) (ρ ω) (ρ ω) le_rfl
          (ae_restrict_of_ae_restrict_of_subset (fun _ hs => hs.trans hc) hC)
          (fun s hs hw => by
            rw [hde s hs]
            exact hN hpos s hs ((hX s (hs.trans hc)).symm.trans hw))
    have hL0 := zeroContact (S.lowerPush ω) (lower ω) hcL hNL
    have hU0 := zeroContact (S.upperPush ω) (upper ω) hcU hNU
    have h0 : x₀ ω ∈ Icc l u := hi ▸ htr 0 bot_le
    have hF := hIt (ρ ω)
    rw [hL0,hU0,sub_self,add_zero,hX (ρ ω) hc,hX 0 bot_le,hi,
      (heq _ (htr (ρ ω) le_rfl)).self_of_nhds,
      (heq _ h0).self_of_nhds] at hF
    have hA : Continuous (A ω) := ((hgd.comp hxc).mul hbc).comp continuous_real_toNNReal
    have hQ : Continuous (Q ω) := ((hgdd.comp hxc).mul (hnc.pow 2)).comp continuous_real_toNNReal
    have hAi : IntegrableOn (A ω) (Ioc (0 : ℝ) (ρ ω : ℝ)) volume :=
      hA.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hQi : IntegrableOn (Q ω) (Ioc (0 : ℝ) (ρ ω : ℝ)) volume :=
      hQ.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hg (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (ρ ω : ℝ)) :
        A ω r + (1/2 : ℝ)*Q ω r = scalarDiffusionGenerator a b f (S.path r.toNNReal ω) := by
      have hs : r.toNNReal ≤ ρ ω := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hs' := hs.trans hc
      have hx := htr r.toNNReal hs
      have hapos : 0 ≤ 2*a (S.path r.toNNReal ω) :=
        mul_nonneg (by norm_num) (R.positive _ (hseg hx)).le
      simp only [A,Q,hX _ hs',hn _ hs',hb _ hs',h₂,(heq _ hx).deriv_eq,
        (heq _ hx).deriv.deriv_eq,Real.sq_sqrt hapos,scalarDiffusionGenerator]
      ring
    have hMeanG : G ω = (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), A ω r) +
        (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), Q ω r) := by
      change (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) = _
      rw [← integral_const_mul, ← integral_add hAi (hQi.const_mul (1/2 : ℝ))]
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr => (hg r hr).symm
    dsimp only [A,Q] at hMeanG
    linarith only [hF,hMeanG]
  have hmi : Integrable (fun ω => f (S.path (ρ ω) ω) - f (x₀ ω) - J (ρ ω) ω) P :=
    (hFi.sub hInitial).sub hM.1
  have h := integral_congr_ae hpt
  rw [integral_sub (f := fun ω => f (S.path (ρ ω) ω) - f (x₀ ω)) (g := fun ω => J (ρ ω) ω)
      (hFi.sub hInitial) hM.1,
    integral_sub (f := fun ω => f (S.path (ρ ω) ω)) (g := fun ω => f (x₀ ω)) hFi hInitial,
    hM.2,sub_zero] at h
  exact ⟨hFi,hmi.congr hpt,h⟩


include R in
set_option maxHeartbeats 1500000 in
/-- The expectation of an actual scalar reflected test at the raw compact
closed exit is bounded by its initial value plus a generator-rate bound.
The reflection terms vanish by contact, with no assertion about pushes
outside the prefix. -/
theorem ReflectedPrefixEquation.multilevel_random_closed_exit_lyapunov_mean
    {l u : ℝ} {x₀ : Ω → ℝ} (hlu : l ≤ u) (hseg : Icc l u ⊆ I)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f I) (C : ℝ≥0)
    (hgen : ∀ x ∈ Icc l u, scalarDiffusionGenerator a b f x ≤ (C : ℝ))
    (hinit : ∀ᵐ ω ∂P, S.path 0 ω = x₀ ω)
    (hInitial : Integrable (fun ω => f (x₀ ω)) P)
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T t : ℝ≥0) (ht : t ≤ T)
    (hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q T ω) ≤ cutoff ω)
    (htrace : ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime q T ω), S.path s ω ∈ Icc l u)
    (hL : ∀ᵐ ω ∂P, 0 < min t (boundedClosedExitTime q T ω) →
      ∀ s ≤ min t (boundedClosedExitTime q T ω), S.path s ω = lower ω s → deriv f (S.path s ω) = 0)
    (hU : ∀ᵐ ω ∂P, 0 < min t (boundedClosedExitTime q T ω) →
      ∀ s ≤ min t (boundedClosedExitTime q T ω), S.path s ω = upper ω s → deriv f (S.path s ω) = 0) :
    let ρ (ω : Ω) := min t (boundedClosedExitTime q T ω)
    Integrable (fun ω => f (S.path (ρ ω) ω)) P ∧
      (∫ ω, f (S.path (ρ ω) ω) ∂P) ≤ (∫ ω, f (x₀ ω) ∂P) + (C : ℝ)*(t : ℝ) := by
  intro ρ
  let G (ω : Ω) := ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
    scalarDiffusionGenerator a b f (S.path r.toNNReal ω)
  obtain ⟨hFi,hGi,hMean⟩ := S.multilevel_random_closed_exit_dynkin_mean R hlu hseg f hf
    hinit hInitial q hqa hqc T t ht hcut htrace hL hU
  have hD₁ : ContinuousOn (deriv f) I :=
    (hf.derivWithin R.isOpen.uniqueDiffOn (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn.congr
      (fun x hx => (derivWithin_of_isOpen R.isOpen hx).symm)
  have hD₂ : ContinuousOn (deriv (deriv f)) I := by
    have hDf : ContDiffOn ℝ 1 (deriv f) I :=
      (hf.derivWithin R.isOpen.uniqueDiffOn (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).congr
        (fun x hx => (derivWithin_of_isOpen R.isOpen hx).symm)
    exact (hDf.derivWithin R.isOpen.uniqueDiffOn (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.congr
      (fun x hx => (derivWithin_of_isOpen R.isOpen hx).symm)
  have hcG : ContinuousOn (scalarDiffusionGenerator a b f) I :=
    (R.diffusion.continuousOn.mul hD₂).add (R.drift.mul hD₁)
  have hUpper : ∀ᵐ ω ∂P, G ω ≤ (C : ℝ)*(t : ℝ) := by
    filter_upwards [htrace,S.continuous_path] with ω hw hc
    have hR : MapsTo (fun r : ℝ => S.path r.toNNReal ω) (Icc (0 : ℝ) (ρ ω : ℝ)) I :=
      fun _ hr => hseg (hw _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))
    have hi : IntegrableOn (fun r : ℝ => scalarDiffusionGenerator a b f (S.path r.toNNReal ω))
        (Ioc (0 : ℝ) (ρ ω : ℝ)) volume :=
      ((hcG.comp (hc.comp continuous_real_toNNReal).continuousOn hR).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have hm := setIntegral_mono_on hi (integrableOn_const (measure_Ioc_lt_top.ne)) measurableSet_Ioc
      (fun r hr => hgen _ (hw _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)))
    have hρ : (ρ ω : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (min_le_left ..)
    have hCρ : G ω ≤ (C : ℝ)*(ρ ω : ℝ) := by
      simpa only [G,integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
        sub_zero,ENNReal.toReal_ofReal (ρ ω).coe_nonneg,smul_eq_mul,mul_comm] using hm
    exact hCρ.trans (mul_le_mul_of_nonneg_left hρ C.coe_nonneg)
  have hbound := integral_mono_ae hGi (integrable_const _) hUpper
  rw [integral_const,probReal_univ,one_smul] at hbound
  exact ⟨hFi,by linarith only [hMean,hbound]⟩

end InterlacingDiffusions.Stochastic
