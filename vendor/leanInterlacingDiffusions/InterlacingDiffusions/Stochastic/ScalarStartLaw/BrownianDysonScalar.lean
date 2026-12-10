module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomPhysicalNonregular
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerUnequalKernelIntertwining
public import InterlacingDiffusions.Kernel.GaussianSemigroup
public import MatrixBougerol.CanonicalItoLeftSum

/-! The actual lifetime scalar and killed determinant rows on the
whole line for the coefficients of standard Brownian motion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis MatrixBougerol.InitiallyKnownItoReversal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The diffusion coefficient for standard Brownian motion in the convention (L). -/
def fullLineBrownianA : ℝ → ℝ := fun _ => 1 / 2

/-- The drift of standard Brownian motion. -/
def fullLineBrownianB : ℝ → ℝ := fun _ => 0

theorem fullLineBrownianR : ScalarDiffusionRegularOn fullLineBrownianA fullLineBrownianB univ :=
  ⟨isOpen_univ,ordConnected_univ,contDiffOn_const,fun _ _ => by norm_num [fullLineBrownianA],
    continuousOn_const⟩

theorem fullLineBrownian_dualDrift :
    (fun r => deriv fullLineBrownianA r - fullLineBrownianB r) = fullLineBrownianB := by
  funext r
  change deriv (fun _ : ℝ => (1 / 2 : ℝ)) r - 0 = 0
  simp

@[simp] theorem fullLineBrownian_scaleDensity (x : ℝ) :
    scalarScaleDensity fullLineBrownianA fullLineBrownianB 0 1 x = 1 := by
  simp [scalarScaleDensity,fullLineBrownianB]

@[simp] theorem fullLineBrownian_speedDensity (x : ℝ) :
    scalarSpeedDensity fullLineBrownianA fullLineBrownianB 0 1 x = 2 := by
  norm_num [scalarSpeedDensity,fullLineBrownianA]

@[simp] theorem fullLineBrownian_scalePrimitive (x : ℝ) :
    scalarScalePrimitive fullLineBrownianA fullLineBrownianB 0 1 x = x := by
  simp [scalarScalePrimitive,intervalIntegral.integral_const]

@[simp] theorem fullLineBrownian_speedPrimitive (x : ℝ) :
    scalarSpeedPrimitive fullLineBrownianA fullLineBrownianB 0 1 x = x * 2 := by
  simp [scalarSpeedPrimitive,intervalIntegral.integral_const,smul_eq_mul]

theorem fullLineBrownian_lowerSigma :
    scalarFellerLowerSigma fullLineBrownianA fullLineBrownianB univ 0 1 0 = ⊤ := by
  simp only [scalarFellerLowerSigma,scalarFellerSigma,univ_inter,
    fullLineBrownian_speedPrimitive,fullLineBrownian_scaleDensity,zero_mul,mul_one]
  apply top_unique
  calc
    ⊤ = ∫⁻ x in Iic (-1 : ℝ), (1 : ℝ≥0∞) := by simp
    _ ≤ ∫⁻ x in Iic (-1 : ℝ), ENNReal.ofReal (0 - x * 2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Iic] with x hx
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [show x ≤ -1 from hx])
    _ ≤ ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (0 - x * 2) :=
      lintegral_mono' (Measure.restrict_mono (Iic_subset_Iic.mpr (by norm_num)) le_rfl) le_rfl

theorem fullLineBrownian_upperSigma :
    scalarFellerUpperSigma fullLineBrownianA fullLineBrownianB univ 0 1 0 = ⊤ := by
  simp only [scalarFellerUpperSigma,scalarFellerIntegrand,univ_inter,
    fullLineBrownian_scaleDensity,fullLineBrownian_speedPrimitive,zero_mul,sub_zero,one_mul]
  apply top_unique
  calc
    ⊤ = ∫⁻ x in Ici (1 : ℝ), (1 : ℝ≥0∞) := by simp
    _ ≤ ∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (x * 2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with x hx
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [show 1 ≤ x from hx])
    _ ≤ ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (x * 2) :=
      lintegral_mono' (Measure.restrict_mono (Ici_subset_Ici.mpr (by norm_num)) le_rfl) le_rfl

section BrownianBasis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}

private theorem continuousLocalIto_one (t : ℝ≥0) :
    continuousLocalIto hB ℱ hBa hind (fun _ _ => 1) (by intro r; exact stronglyMeasurable_const)
      (Eventually.of_forall fun _ => continuous_const) t =ᵐ[P] fun ω => B t ω - B 0 ω := by
  have h := MatrixBougerol.CanonicalItoLeftSum.continuousLocalIto_leftSum_tendstoInMeasure
    hB ℱ hBa hind (fun _ _ => 1) (by intro r; exact stronglyMeasurable_const)
    (Eventually.of_forall fun _ => continuous_const) t
  have hSum (j : ℕ) : randomLeftSum B (fun _ _ => 1) t j = fun ω => B t ω-B 0 ω := by
    funext ω
    simp only [randomLeftSum,simpleItoSum,one_mul]
    rw [Finset.sum_range_sub (fun i => B (uniformItoTime t j i) ω),uniformItoTime_last,uniformItoTime_zero]
  rw [show randomLeftSum B (fun _ _ => 1) t =
      fun (_ : ℕ) ω => B t ω-B 0 ω from funext hSum] at h
  apply tendstoInMeasure_ae_unique h
  apply tendstoInMeasure_of_tendsto_ae
  · intro j
    exact ((((hBa t).mono (ℱ.le t)).sub ((hBa 0).mono (ℱ.le 0)))).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => tendsto_const_nhds

variable {E : ScalarInteriorExhaustion univ 0} {b : ℝ → ℝ}
  (F : LifetimeScalarKernelFamily fullLineBrownianA b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn fullLineBrownianA b univ)
  (hb : b = fullLineBrownianB)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

include hb hNull in
set_option maxHeartbeats 1600000 in
/-- The actual scalar lifetime kernel is the Gaussian law of variance
equal to elapsed time. The original scalar prefix equation fixes the law. -/
theorem fullLineBrownian_scalarKernel (x : ↑(univ : Set ℝ)) (t : ℝ≥0) :
    F.kernel R (x,t) = gaussianReal x.val t := by
  subst b
  let hc : (0 : ℝ) ∈ (univ : Set ℝ) := mem_univ _
  let hMass := bottomInteriorTransition_mass_one_of_both_inaccessible
    F R hc one_pos hc fullLineBrownian_lowerSigma fullLineBrownian_upperSigma
  let Z := (exists_randomInitialBottomLifetime F R (fun N _ => hNull N)
    (fun _ => x) measurable_const).some
  obtain ⟨S,hS⟩ := Z.exists_livePrefix hMass x t
  let U : ℝ≥0 → Ω → ℝ := fun _ _ => 1
  have hUa : StronglyAdapted ℱ U := fun _ => stronglyMeasurable_const
  have hUc : ∀ᵐ ω ∂P, Continuous (fun r => U r ω) :=
    Eventually.of_forall fun _ => continuous_const
  have hLoc := MatrixBougerol.ContinuousLocalItoLocality.continuousLocalIto_prefix_locality
    hB ℱ hBa hind S.noise U S.noise_adapted hUa S.noise_continuous hUc
  have hGaussian : Z.path t =ᵐ[P] fun ω => x.val + B t ω := by
    filter_upwards [S.integral_equation,S.noise_prefix,S.drift_prefix,hLoc,
      continuousLocalIto_one (hB := hB) (hBa := hBa) (hind := hind) t,
      hB.eval_zero_ae_eq_zero] with ω hEq hn hd hl hI hB₀
    have he := hEq t le_rfl
    have hIto := hl t (fun r hr => by
      norm_num [hn r hr,fullLineBrownianA,U]) t le_rfl
    have hD : (∫ r in Ioc (0 : ℝ) (t : ℝ), S.drift r.toNNReal ω) = 0 := by
      calc
        _ = ∫ r in Ioc (0 : ℝ) (t : ℝ), (0 : ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro r hr
          exact hd r.toNNReal (by simpa using Real.toNNReal_mono hr.2)
        _ = 0 := integral_zero _ _
    rw [hIto,show continuousLocalIto hB ℱ hBa hind U hUa hUc t ω = B t ω - B 0 ω from hI,
      hB₀,hD,hS,Z.initial ω] at he
    linarith
  have hL := Z.observation_restart x hMass 0 t (A := univ) MeasurableSet.univ
  simp only [zero_add,Measure.restrict_univ] at hL
  have hInitial : Z.observation x 0 = fun _ => x :=
    funext (Z.observation_zero x)
  rw [hInitial] at hL
  have he : P.map (Z.observation x t) = F.interiorTransition R t x := by
    simpa [Measure.map_const,Measure.dirac_bind (F.interiorTransition R t).measurable] using hL
  have hObs : Subtype.val ∘ Z.observation x t =ᵐ[P] Z.path t :=
    (Z.ae_observation_coe x hMass).mono fun _ h => h t
  rw [← F.interiorTransition_map R x t, ← he, Measure.map_map measurable_subtype_coe
    (((Z.observation_adapted x t).mono (ℱ.le t)).measurable),
    Measure.map_congr hObs, Measure.map_congr hGaussian]
  have ham : Measurable (x.val + ·) := by fun_prop
  change P.map ((x.val + ·) ∘ B t) = _
  rw [← Measure.map_map ham (((hBa t).mono (ℱ.le t)).measurable),
    (hB.hasLaw_eval t).map_eq, gaussianReal_map_const_add,zero_add]

include hb in
set_option maxHeartbeats 1000000 in
/-- The canonical actual scalar density agrees pointwise with the
standard Gaussian density at every positive elapsed time. -/
theorem fullLineBrownian_scalarDensity (k : ℝ) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t)
    (x : ℝ) :
    actualLifetimeRegularDensity F R hNull (mem_univ 0) hk t x = gaussianPDFReal x t := by
  let p := actualLifetimeRegularDensity F R hNull (mem_univ 0) hk t x
  let ξ : ↑(univ : Set ℝ) := ⟨x,mem_univ _⟩
  let hp := actualLifetimeRegularDensity_properties F R hNull (mem_univ 0) hk ht
  have hpc : Continuous p :=
    (actualLifetimeRegularDensity_continuous F R hNull (mem_univ 0) hk).comp
      (continuous_const.prodMk (continuous_id.subtype_mk fun y => mem_univ y) :
        Continuous (fun y : ℝ => ((ξ,(⟨t,ht⟩ : ScalarPositiveTime)),(⟨y,mem_univ y⟩ : ↑(univ : Set ℝ)))))
  have hgc : Continuous (gaussianPDFReal x t) := by
    unfold gaussianPDFReal
    fun_prop
  have hLaw : volume.withDensity (fun y => ENNReal.ofReal (p y)) =
      volume.withDensity (gaussianPDF x t) :=
    (hp.1 ξ).2.symm.trans ((fullLineBrownian_scalarKernel F R hb hNull ξ t).trans
      (gaussianReal_of_var_ne_zero _ ht.ne'))
  apply (Continuous.ae_eq_iff_eq volume hpc hgc).mp
  have hAE := (withDensity_eq_iff_of_sigmaFinite
    ((ENNReal.measurable_ofReal.comp hpc.measurable).aemeasurable)
    ((measurable_gaussianPDF x t).aemeasurable)).mp hLaw
  filter_upwards [hAE] with y hy
  exact (ENNReal.ofReal_eq_ofReal_iff (hp.2.1 ξ y) (gaussianPDFReal_nonneg x t y)).mp hy

end BrownianBasis

end InterlacingDiffusions.Stochastic.ScalarStartLaw
