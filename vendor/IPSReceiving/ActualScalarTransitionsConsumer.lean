import ActualScalarDynamicsConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarJointSmooth

/-! Exact receiving transition kernels and Markov laws on the actual common
Brownian sample space. Transport to the fixed `ScalarSample` carrier is separate. -/

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal Topology BigOperators Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {N : ℕ} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}
  (h : Standing I C N) (i : Fin N)
  (H : LifetimeScalarKernelFamily (C.atLevel N (i.val+1)).a
    (C.atLevel N (i.val+1)).b E hB F hBa hind)

private def scalarEmbed (y : ℝ) : Fin 1 → ℝ := fun _ => y
private theorem scalarEmbed_measurable : Measurable scalarEmbed := by unfold scalarEmbed; fun_prop

                                                                           
                                          
def actualScalarTransitionKernel (t : ℝ≥0) : Kernel (Fin 1 → ℝ) (Fin 1 → ℝ) :=
  ((H.realStartKernel (scalarRegularOfPositive I (C.atLevel N (i.val+1)) h.1)).comap
    (fun z => (z 0,t)) ((measurable_pi_apply 0).prodMk measurable_const)).map scalarEmbed

theorem actualScalarTransitionKernel_apply (t : ℝ≥0) (z : Fin 1 → ℝ) :
    actualScalarTransitionKernel h i H t z =
      (H.realStartKernel (scalarRegularOfPositive I (C.atLevel N (i.val+1)) h.1) (z 0,t)).map scalarEmbed := by
  rw [actualScalarTransitionKernel,Kernel.map_apply _ scalarEmbed_measurable,Kernel.comap_apply]

theorem actualScalarTransitionKernel_probability (t : ℝ≥0) (x : I.carrier) :
    IsProbabilityMeasure (actualScalarTransitionKernel h i H t (fun _ => x.val)) := by
  rw [actualScalarTransitionKernel_apply,H.realStartKernel_apply_of_mem _ (_,_) x.property]
  have hSurvive : ∀ᵐ ω ∂μ, ω ∈ {ω | (t:WithTop ℝ≥0) < (H.interior x).lifetime ω} := by
    filter_upwards [levelLifetime_eq_top_of_standing h i (H.interior x)] with ω hω
    simp only [hω,WithTop.coe_lt_top]
  rw [ScalarInteriorFamily.killedLaw,Measure.restrict_eq_self_of_ae_mem hSurvive]
  infer_instance

set_option maxHeartbeats 1200000 in
                                                                      
                                                                                
theorem actualScalar_hasTransitions
    (hNull : ∀ A : Set Ω, MeasurableSet A → μ A = 0 → MeasurableSet[F 0] A)
    (x : I.carrier) :
    let P := nonarrivingFamilyProcess (H.interior x) (levelLifetime_eq_top_of_standing h i (H.interior x))
    HasTransitions P (fun t z => actualScalarTransitionKernel h i H t z) := by
  intro P s t A hA
  let R := scalarRegularOfPositive I (C.atLevel N (i.val+1)) h.1
  let S := H.interior x
  let D := scalarEmbed ⁻¹' A
  have hD : MeasurableSet D := scalarEmbed_measurable hA
  let K : Kernel ℝ ℝ := (H.realStartKernel R).comap (fun z => (z,t)) (measurable_id.prodMk measurable_const)
  have hK (z : ℝ) : K z = H.realStartKernel R (z,t) := rfl
  let g : Ω → ℝ := fun ω => (K (S.path s ω) D).toReal
  have hGa : StronglyMeasurable[F s] g :=
    (((K.measurable_coe hD).comp (S.path_adapted s).measurable).ennreal_toReal).stronglyMeasurable
  have hBound (ω : Ω) : ‖g ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono (by norm_num) ((measure_mono (subset_univ D)).trans
      (H.realStartKernel_mass_le_one R (S.path s ω,t)))).trans_eq (by norm_num)
  have hInt : Integrable g μ := (integrable_const (1:ℝ)).mono' (hGa.mono (F.le s)).aestronglyMeasurable (Eventually.of_forall hBound)
  have hTarget : (fun ω => ((actualScalarTransitionKernel h i H t (P.path s ω)) A).toReal) = g := by
    funext ω
    rw [actualScalarTransitionKernel_apply,Measure.map_apply scalarEmbed_measurable hA]
    rfl
  rw [hTarget]
  apply (ae_eq_condExp_of_forall_setIntegral_eq (F.le s)
    ((integrable_const (1:ℝ)).indicator (((P.adapted (s+t)).mono (F.le (s+t))).measurable hA))
    (fun _ _ _ => hInt.integrableOn) ?_ hGa.aestronglyMeasurable).symm
  intro U hU _
  have hUm : MeasurableSet U := F.le s _ hU
  have hSurvive (u : ℝ≥0) : ∀ᵐ ω ∂μ, ω ∈ {ω | (u:WithTop ℝ≥0) < S.lifetime ω} := by
    filter_upwards [levelLifetime_eq_top_of_standing h i S] with ω hω
    simp only [hω,WithTop.coe_lt_top]
  have hFree (u : ℝ≥0) : μ.restrict (U ∩ {ω | (u:WithTop ℝ≥0) < S.lifetime ω}) = μ.restrict U := by
    rw [inter_comm,← Measure.restrict_restrict (F.le u _ (S.survival_measurableSet u))]
    exact Measure.restrict_eq_self_of_ae_mem (ae_restrict_of_ae (hSurvive u))
  have hRestart := H.restart_of_regular R hNull x s t hU
  dsimp only at hRestart
  rw [hFree,hFree] at hRestart
  have hLaw : μ.restrict U (S.path (s+t) ⁻¹' D) =
      ∫⁻ ω, K (S.path s ω) D ∂μ.restrict U := by
    have he := congrArg (fun ν : Measure ℝ => ν D) hRestart
    rw [Measure.map_apply ((S.path_adapted (s+t)).mono (F.le (s+t))).measurable hD] at he
    change μ.restrict U (S.path (s+t) ⁻¹' D) = (Measure.bind (Measure.map (S.path s) (μ.restrict U)) K) D at he
    rw [Measure.bind_apply hD K.measurable.aemeasurable,lintegral_map (K.measurable_coe hD)
        (((S.path_adapted s).mono (F.le s)).measurable)] at he
    exact he
  calc
    (∫ ω in U, g ω ∂μ) = (∫⁻ ω, K (S.path s ω) D ∂μ.restrict U).toReal := by
      exact integral_toReal (((K.measurable_coe hD).comp ((S.path_adapted s).mono (F.le s)).measurable).aemeasurable)
        (Eventually.of_forall fun ω => (lt_of_le_of_lt ((measure_mono (subset_univ D)).trans
          (H.realStartKernel_mass_le_one R (S.path s ω,t))) (by norm_num)))
    _ = (μ.restrict U (S.path (s+t) ⁻¹' D)).toReal := congrArg ENNReal.toReal hLaw.symm
    _ = ∫ ω in U, A.indicator (fun _ => (1:ℝ)) (P.path (s+t) ω) ∂μ := by
      have he : (fun ω => A.indicator (fun _ => (1:ℝ)) (P.path (s+t) ω)) =
          (S.path (s+t) ⁻¹' D).indicator (fun _ => (1:ℝ)) := by
        funext ω
        rfl
      rw [he,integral_indicator_const 1 (((S.path_adapted (s+t)).mono (F.le (s+t))).measurable hD),smul_eq_mul,mul_one]
      rfl

/-- The time-zero row is exactly the deterministic initial state. -/
theorem actualScalarTransitionKernel_zero (x : I.carrier) :
    actualScalarTransitionKernel h i H 0 (fun _ => x.val) = Measure.dirac (fun _ => x.val) := by
  rw [actualScalarTransitionKernel_apply,H.realStartKernel_apply_of_mem _ (_,_) x.property,
    ScalarInteriorFamily.killedLaw_zero]
  exact Measure.map_dirac' scalarEmbed_measurable x.val

                                                                            
theorem actualScalarTransitionKernel_coordinate (t : ℝ≥0) (x : ℝ) :
    Measure.map (fun z : Fin 1 → ℝ => z 0) (actualScalarTransitionKernel h i H t (fun _ => x)) =
      H.realStartKernel (scalarRegularOfPositive I (C.atLevel N (i.val+1)) h.1) (x,t) := by
  rw [actualScalarTransitionKernel_apply,Measure.map_map (measurable_pi_apply 0) scalarEmbed_measurable]
  change Measure.map id _ = _
  exact Measure.map_id

                                                                            
                                                                            
def actualScalarDensity
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) (t x y : ℝ) : ℝ :=
  actualLifetimeRegularDensity H (scalarRegularOfPositive I (C.atLevel N (i.val+1)) h.1)
    hNull hc hk t.toNNReal x y

/-- The exact restricted-Lebesgue density convention of `ScalarTransitions`. -/
theorem actualScalarTransitionKernel_densityFormula
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) (x : I.carrier) :
    Measure.map (fun z : Fin 1 → ℝ => z 0) (actualScalarTransitionKernel h i H t (fun _ => x.val)) =
      (volume.restrict I.carrier).withDensity (fun y => ENNReal.ofReal (actualScalarDensity h i H hNull hc hk t x y)) := by
  let R := scalarRegularOfPositive I (C.atLevel N (i.val+1)) h.1
  let S := H.interior x
  have hSurvive : ∀ᵐ ω ∂μ, ω ∈ {ω | (t:WithTop ℝ≥0) < S.lifetime ω} := by
    filter_upwards [levelLifetime_eq_top_of_standing h i S] with ω hω
    simp only [hω,WithTop.coe_lt_top]
  have hLaw : H.kernel R (x,t) = μ.map (S.path t) := by
    change S.killedLaw t = _
    rw [ScalarInteriorFamily.killedLaw,Measure.restrict_eq_self_of_ae_mem hSurvive]
  have hSupport : ∀ᵐ y ∂H.kernel R (x,t), y ∈ I.carrier := by
    rw [hLaw]
    apply (ae_map_iff ((S.path_adapted t).mono (F.le t)).measurable.aemeasurable I.measurableSet_carrier).2
    filter_upwards [S.path_mem_before_lifetime,hSurvive] with ω hMem hLive
    exact hMem t hLive
  have hDensity := ((actualLifetimeRegularDensity_properties H R hNull hc hk ht).1 x).2
  rw [actualScalarTransitionKernel_coordinate,H.realStartKernel_apply_of_mem _ (_,_) x.property]
  change H.kernel R (x,t) = _
  calc
    H.kernel R (x,t) = (H.kernel R (x,t)).restrict I.carrier := (Measure.restrict_eq_self_of_ae_mem hSupport).symm
    _ = _ := by
      rw [hDensity,restrict_withDensity I.measurableSet_carrier]
      simp only [actualScalarDensity,Real.toNNReal_coe]

/-- Canonical density nonnegativity is inherited pointwise, without changing
its selected smooth version. -/
theorem actualScalarDensity_nonnegative
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : 0 < t)
    (x y : I.carrier) : 0 ≤ actualScalarDensity h i H hNull hc hk t x y := by
  exact (actualLifetimeRegularDensity_properties H
    (scalarRegularOfPositive I (C.atLevel N (i.val+1)) h.1) hNull hc hk (Real.toNNReal_pos.mpr ht)).2.1 x y

                                                                          
                                                                           
theorem actualScalarDensity_smooth
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ × ℝ => actualScalarDensity h i H hNull hc hk t z.1 z.2)
      (I.carrier ×ˢ I.carrier) := by
  have ha : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (C.atLevel N (i.val+1)).a := by unfold Coefficients.a; fun_prop
  have hb : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (C.atLevel N (i.val+1)).b := by unfold Coefficients.b; fun_prop
  exact actualLifetimeRegularDensity_contDiffOn_pair_of_smooth H
    (scalarRegularOfPositive I (C.atLevel N (i.val+1)) h.1) hNull hc hk ha.contDiffOn hb.contDiffOn
    (Real.toNNReal_pos.mpr ht)

#print axioms actualScalarTransitionKernel_densityFormula
#print axioms actualScalarDensity_nonnegative
#print axioms actualScalarDensity_smooth
#print axioms actualScalarTransitionKernel_probability
#print axioms actualScalar_hasTransitions

end ExactSolIPS
