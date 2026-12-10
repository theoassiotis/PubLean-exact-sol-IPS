module

public import InterlacingDiffusions.Stochastic.ScalarItoFiniteVariationLocal
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixExtension
public import InterlacingDiffusions.Analysis.ScalarResolventPrimitive
public import InterlacingDiffusions.Stochastic.C12ReflectedPrefixData
public import LaguerreEvolution.Internal.CountableStoppingApproximation

/-! The actual bounded-stopping Dynkin mean for a generator-one C² test
whose derivative vanishes on reflecting contacts. -/

@[expose] public section
noncomputable section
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

theorem stopped_unit_generator_mean
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    {T : ℝ≥0} (hT : ∀ ω, ρ ω ≤ T) (hcut : ∀ᵐ ω ∂P, ρ ω ≤ τ ω)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (D : Set ℝ) (hD : IsCompact D) (hTrace : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, S.path t ω ∈ D)
    (hA : ContinuousOn a D) (hpos : ∀ z ∈ D, 0 ≤ a z)
    (hgen : ∀ z ∈ D, scalarDiffusionGenerator a b g z = 1)
    (hL : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, S.path t ω = l ω t → deriv g (S.path t ω) = 0)
    (hU : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, S.path t ω = u ω t → deriv g (S.path t ω) = 0) :
    Integrable (fun ω => g (S.path (ρ ω) ω) - g (S.path 0 ω) - (ρ ω : ℝ)) P ∧
      (∫ ω, (g (S.path (ρ ω) ω) - g (S.path 0 ω) - (ρ ω : ℝ)) ∂P) = 0 := by
  let X := S.auxiliaryPath
  obtain ⟨J,_,_,⟨G,hG,hJG⟩,hIto⟩ := scalar_ito_C2_finiteVariation_continuous
    hB ℱ hBa hind X S.drift S.noise S.auxiliaryPath_adapted S.auxiliaryPath_continuous S.drift_integrable
    S.noise_adapted S.noise_continuous S.lowerPush S.upperPush S.continuous_lower S.continuous_upper
    S.lower_zero S.upper_zero S.regulator_adapted S.toPrefixSolution.integral_equation g hg
  have hD₁ : Continuous (deriv g) := by
    simpa only [iteratedDeriv_one] using hg.continuous_iteratedDeriv 1 (by norm_num)
  have hD₂ := hg.continuous_iteratedDeriv' 2
  have hBoundCont : ContinuousOn (fun z => deriv g z * Real.sqrt (2 * a z)) D :=
    hD₁.continuousOn.mul (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hA))
  obtain ⟨C,hC⟩ := hD.exists_bound_of_continuousOn hBoundCont
  obtain ⟨n,hn⟩ := exists_nat_ge C
  have hEqJG : ∀ᵐ ω ∂P, J (ρ ω) ω = G n (ρ ω) ω := by
    filter_upwards [hJG, S.auxiliaryPath_prefix, S.noise_prefix, hTrace,hcut] with ω hJ hX hN hTrace hcut
    change ∀ t ≤ τ ω, X t ω = S.path t ω at hX
    apply hJ (ρ ω) n _ (ρ ω) le_rfl
    intro t ht
    rw [hX t (ht.trans hcut), hN t (ht.trans hcut)]
    exact (hC _ (hTrace t ht)).trans hn
  have hStoch := continuous_martingale_bounded_stopping_mean ℱ (G n) (hG n).2.1 (hG n).2.2.1
    ρ hρ T hT
  have hGZero : G n 0 =ᵐ[P] 0 := by
    obtain ⟨H,hH,hI⟩ := (hG n).2.2.2.2 0
    exact hI.trans (ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind _ H hH)
  have hMeanG : (∫ ω, G n (ρ ω) ω ∂P) = 0 := by
    rw [hStoch.2.2, integral_congr_ae hGZero]
    simp only [Pi.zero_apply, integral_zero]
  have hDiff :
      (fun ω => g (S.path (ρ ω) ω) - g (S.path 0 ω) - (ρ ω : ℝ)) =ᵐ[P] fun ω => G n (ρ ω) ω := by
    filter_upwards [hEqJG,hIto,S.auxiliaryPath_prefix,S.auxiliaryPath_continuous,S.noise_prefix,
      S.drift_prefix,S.noise_continuous,S.drift_continuous,hcut,hTrace,
      S.toPrefixSolution.lower_contact,S.toPrefixSolution.upper_contact,hL,hU]
      with ω hEqJG hIto hX hContin hN hB hNc hBc hCut hTr hCL hCU hL hU
    change ∀ t ≤ τ ω, X t ω = S.path t ω at hX
    have hL0 : (∫ r in Icc (0 : ℝ≥0) (ρ ω), deriv g (X r ω) ∂(S.lowerPush ω).measure) = 0 := by
      apply Reflection.integral_Icc_eq_zero_of_prefix_contact _
        (fun t => X t ω) (fun t => l ω t) (fun t => deriv g (X t ω)) (ρ ω) (ρ ω) le_rfl
        (ae_mono (Measure.restrict_mono (Iic_subset_Iic.mpr hCut) le_rfl) hCL)
      intro t ht he
      rw [hX t (ht.trans hCut)] at he ⊢
      exact hL t ht he
    have hU0 : (∫ r in Icc (0 : ℝ≥0) (ρ ω), deriv g (X r ω) ∂(S.upperPush ω).measure) = 0 := by
      apply Reflection.integral_Icc_eq_zero_of_prefix_contact _
        (fun t => X t ω) (fun t => u ω t) (fun t => deriv g (X t ω)) (ρ ω) (ρ ω) le_rfl
        (ae_mono (Measure.restrict_mono (Iic_subset_Iic.mpr hCut) le_rfl) hCU)
      intro t ht he
      rw [hX t (ht.trans hCut)] at he ⊢
      exact hU t ht he
    let d (r : ℝ) := deriv g (X r.toNNReal ω) * S.drift r.toNNReal ω
    let q (r : ℝ) := iteratedDeriv 2 g (X r.toNNReal ω) * S.noise r.toNNReal ω ^ 2
    have hd : IntegrableOn d (Ioc (0 : ℝ) (ρ ω : ℝ)) volume :=
      ((((hD₁.comp hContin).mul hBc).comp continuous_real_toNNReal).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hq : IntegrableOn q (Ioc (0 : ℝ) (ρ ω : ℝ)) volume :=
      ((((hD₂.comp hContin).mul (hNc.pow 2)).comp continuous_real_toNNReal).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have hDQ : (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), d r) +
        (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), q r) = (ρ ω : ℝ) := by
      rw [← integral_const_mul, ← integral_add hd (hq.const_mul _)]
      calc
        _ = ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), (1 : ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro r hr
          have ht : r.toNNReal ≤ ρ ω := Real.toNNReal_le_iff_le_coe.mpr hr.2
          have htc := ht.trans hCut
          have ha2 : 0 ≤ 2 * a (S.path r.toNNReal ω) :=
            mul_nonneg (by norm_num) (hpos _ (hTr r.toNNReal ht))
          calc
            _ = scalarDiffusionGenerator a b g (S.path r.toNNReal ω) := by
              simp only [d,q,hX _ htc,hN _ htc,hB _ htc,Real.sq_sqrt ha2,
                show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero,scalarDiffusionGenerator]
              ring
            _ = 1 := hgen _ (hTr r.toNNReal ht)
        _ = _ := by simp [Real.volume_real_Ioc_of_le (ρ ω).coe_nonneg]
    have h := hIto (ρ ω)
    rw [hL0,hU0,sub_self,add_zero,hEqJG,hX _ hCut,hX 0 bot_le] at h
    change g (S.path (ρ ω) ω) - g (S.path 0 ω) = G n (ρ ω) ω + (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), d r) +
      (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), q r) at h
    linarith only [h,hDQ]
  exact ⟨hStoch.1.congr hDiff.symm, (integral_congr_ae hDiff).trans hMeanG⟩

end InterlacingDiffusions.Stochastic.ReflectedPrefixEquation
