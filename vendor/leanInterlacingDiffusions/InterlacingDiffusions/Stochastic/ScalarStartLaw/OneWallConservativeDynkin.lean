module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeDynkin
public import InterlacingDiffusions.Analysis.ScalarDiffusionSmoothStep

/-! Bounded tests constant near the endpoints satisfy Dynkin's formula
for the actual conservative one-wall reflecting diffusion. This includes
the lower primitives of compact interior tests required for tail flux. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarOneWallFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall x : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall}
  (X : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b W (fun _ => x))
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)

include R D in
/-- A test constant outside a compact interior interval has an exact
actual-law Dynkin formula when the opposite endpoint is inaccessible. -/
theorem map_path_dynkin_of_conservative
    (hAlive : ∀ᵐ ω ∂P, X.lifetime ω = ⊤)
    {l u : ℝ} (hlu : l ≤ u) (hI : Icc l u ⊆ I)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hf₁ : ∀ y ∉ Icc l u, deriv f y = 0)
    (hf₂ : ∀ y ∉ Icc l u, iteratedDeriv 2 f y = 0)
    (T : ℝ≥0) :
    (∫ z, f z ∂P.map (X.path T)) - f x =
      ∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∫ z, scalarDiffusionGenerator a b f z ∂P.map (X.path r.toNNReal) := by
  obtain ⟨_,_,_,_,H,g,hH,hg,CH,Cg,hHB,hgB,hHe,hge⟩ :=
    R.exists_global_bounded_generator_test l u hlu hI f hf hf₁ hf₂
  have hWall : wall ∉ Icc l u := fun h => D.endpoint_outside (hI h)
  have hfWall := hf₁ wall hWall
  obtain ⟨M,_,hMm,hMc,_,_,hEq⟩ :=
    X.exists_neumann_test_representation R D f hf hfWall H g hH CH hHB hHe hge T
  have hM0 : M 0 =ᵐ[P] fun _ => 0 := by
    filter_upwards [hEq] with ω hω
    have hh := hω 0 bot_le (by simpa only [WithTop.coe_zero] using X.lifetime_pos ω)
    simp only [X.path_initial,NNReal.coe_zero,Ioc_eq_empty_of_le le_rfl,Measure.restrict_empty,
      integral_zero_measure,add_zero] at hh
    exact add_left_cancel (hh.symm.trans (add_zero (f x)).symm)
  have hMean := continuous_martingale_bounded_stopped_mean ℱ M hMm hMc
    (fun _ => (T : WithTop ℝ≥0)) (isStoppingTime_const ℱ T) T (fun _ => le_rfl)
  have hMT : (∫ ω, M T ω ∂P) = 0 := by
    simpa only [stoppedValue,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe,
      integral_congr_ae hM0,integral_zero] using hMean.2
  let V (ω : Ω) := ∫ r in Ioc (0 : ℝ) (T : ℝ),
    scalarLifetimeCutoff X.lifetime X.path g r.toNNReal ω
  have hV : Integrable V P := by
    let μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
    let _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hm := measurable_occupation_integrand X.path_joint_measurable X.lifetime_isStoppingTime.measurable' hg.measurable
    have hi : Integrable (fun z : ℝ × Ω => scalarLifetimeCutoff X.lifetime X.path g z.1.toNNReal z.2) (μ.prod P) :=
      Integrable.of_bound hm.aestronglyMeasurable Cg (ae_of_all _ fun z => by
        unfold scalarLifetimeCutoff
        split_ifs
        · exact hgB _
        · simpa only [norm_zero] using Cg.coe_nonneg)
    exact hi.integral_prod_right
  have hPath (t : ℝ≥0) : Measurable (X.path t) := ((X.path_adapted t).mono (ℱ.le t)).measurable
  have hTerminal : (fun ω => f (X.path T ω)) =ᵐ[P] fun ω => (f x + V ω) + M T ω := by
    filter_upwards [hEq,hAlive] with ω he ha
    exact he T le_rfl (ha ▸ WithTop.coe_lt_top T)
  have hLaw : (∫ z, f z ∂P.map (X.path T)) - f x = ∫ ω, V ω ∂P := by
    rw [integral_map (hPath T).aemeasurable hf.continuous.aestronglyMeasurable,
      integral_congr_ae hTerminal]
    rw [integral_add (f := fun ω => f x + V ω) (g := M T)
      ((integrable_const _).add hV) (hMm.integrable T),
      integral_add (f := fun _ : Ω => f x) (g := V) (integrable_const _) hV,
      integral_const,probReal_univ,one_smul,hMT]
    ring
  simp_rw [← hge]
  rw [hLaw]
  rw [show (∫ ω, V ω ∂P) = ∫ r in Ioc (0 : ℝ) (T : ℝ),
    ∫ ω, scalarLifetimeCutoff X.lifetime X.path g r.toNNReal ω ∂P from
      integral_bounded_occupation_swap X.path_joint_measurable X.lifetime_isStoppingTime.measurable' hg.measurable Cg hgB T]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  change (∫ ω, scalarLifetimeCutoff X.lifetime X.path g r.toNNReal ω ∂P) =
    ∫ z, g z ∂P.map (X.path r.toNNReal)
  rw [integral_map (hPath r.toNNReal).aemeasurable hg.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hAlive] with ω ha
  simp only [scalarLifetimeCutoff,ha,WithTop.coe_lt_top,ite_true]

end InterlacingDiffusions.Stochastic.ScalarOneWallFamily
