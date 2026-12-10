module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeDynkin
public import InterlacingDiffusions.Analysis.ScalarDiffusionSmoothStep

/-! Dynkin's identity for bounded tests of the actual conservative
interior diffusion. A test can be constant with unequal values near the
two ends, which is needed for thresholds. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
    (X : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- A conservative lifetime diffusion has Dynkin evolution even when a
bounded test is nonzero at infinity. Its generator may be given by a
bounded measurable extension of the generator on the scalar interval. -/
theorem killedLaw_dynkin_of_conservative (R : ScalarDiffusionRegularOn a b I)
    (hAlive : ∀ᵐ ω ∂P, X.lifetime ω = ⊤)
    (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : Measurable g)
    (Cf Cg : ℝ≥0) (hfB : ∀ x, ‖f x‖ ≤ (Cf : ℝ)) (hgB : ∀ x, ‖g x‖ ≤ (Cg : ℝ))
    (hGenerator : EqOn g (scalarDiffusionGenerator a b f) I) (t : ℝ≥0) :
    (∫ z, f z ∂X.killedLaw t) - f x =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ z, g z ∂X.killedLaw r.toNNReal := by
  let T (n : ℕ) := ∫ ω, f ((X.prefix_data n).path (min t (X.clock n ω)) ω) ∂P
  let τ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := X.clock n ω
  let V (n : ℕ) := ∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ ω,
    scalarLifetimeCutoff (τ n) X.path g r.toNNReal ω ∂P
  have hτ (n : ℕ) : Measurable (τ n) := (X.clock_isStoppingTime n).measurable'
  have hCover (s : ℝ≥0) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, s < X.clock n ω := by
    filter_upwards [X.consistency_event,hAlive] with ω hC hA
    obtain ⟨N,hN⟩ := (X.clock_lt_lifetime_coverage ω s).mp (hA ▸ WithTop.coe_lt_top s)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans_le (hC N n hn).1
  have hLaw (s : ℝ≥0) : X.killedLaw s = Measure.map (X.path s) P := by
    unfold killedLaw
    rw [Measure.restrict_eq_self_of_ae_mem]
    filter_upwards [hAlive] with ω h
    change (s : WithTop ℝ≥0) < X.lifetime ω
    rw [h]
    exact WithTop.coe_lt_top s
  have hPass : ∀ᶠ n : ℕ in atTop, T n - f x = V n := by
    obtain ⟨M,hM⟩ := scalarInteriorHorizon_covers t
    filter_upwards [eventually_ge_atTop M] with n hn
    have hTn := hM.trans_le (scalarInteriorHorizon_monotone hn)
    let S := X.prefix_data n
    have hOcc : V n = ∫ ω, (∫ r in Ioc (0 : ℝ) ((min t (X.clock n ω) : ℝ≥0) : ℝ),
        scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) ∂P := by
      change (∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ ω, scalarLifetimeCutoff (τ n) X.path g r.toNNReal ω ∂P) = _
      rw [← integral_bounded_occupation_swap X.path_joint_measurable (hτ n) hg Cg hgB t]
      apply integral_congr_ae
      filter_upwards [X.path_prefix] with ω hω
      simp only [scalarLifetimeCutoff,τ,WithTop.coe_lt_coe]
      refine (integral_strict_occupation_eq_stopped (fun v => X.path v ω) g t (X.clock n ω)).trans ?_
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hrc : r.toNNReal ≤ X.clock n ω :=
        (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right _ _)
      change g (X.path r.toNNReal ω) = scalarDiffusionGenerator a b f (S.path r.toNNReal ω)
      rw [hω n r.toNNReal hrc,hGenerator (E.inside n (S.prefix_bounds (scalarInteriorHorizon_pos n)
        (E.lower_initial n) (E.upper_initial n) ω hrc))]
    rw [hOcc]
    exact (S.prefix_dynkin_local (X.noise_cap n) (X.noise_bound n) (scalarInteriorHorizon_pos n)
      (E.lower_initial n) (E.upper_initial n) (fun y hy => (R.positive y (E.inside n hy)).le)
      R.isOpen f hf.contDiffOn (E.inside n) t hTn.le).2.2
  have hXm (s : ℝ≥0) : Measurable (X.path s) :=
    ((X.path_adapted s).mono (ℱ.le s)).measurable
  have hT : Tendsto T atTop (𝓝 (∫ z, f z ∂X.killedLaw t)) := by
    rw [hLaw,integral_map (hXm t).aemeasurable hf.continuous.aestronglyMeasurable]
    apply tendsto_integral_of_dominated_convergence (fun _ => (Cf : ℝ))
    · intro n
      have hClock : Measurable (X.clock n) := by
        apply measurable_of_Iic
        intro s
        have hs := ℱ.le s _ (X.clock_isStoppingTime n s)
        have he : (X.clock n) ⁻¹' Iic s =
            {ω | (X.clock n ω : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} := by
          ext ω
          simp only [mem_preimage,mem_Iic,mem_ofPred_eq,WithTop.coe_le_coe]
        rw [he]
        exact hs
      let S := X.prefix_data n
      have hPath : Measurable (Function.uncurry S.path) :=
        measurable_uncurry_of_continuous_of_measurable S.continuous_path
          (fun t => ((S.adapted t).mono (ℱ.le t)).measurable)
      exact (hf.continuous.measurable.comp
        (hPath.comp ((measurable_const.min hClock).prodMk measurable_id))).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => ae_of_all _ fun _ => hfB _
    · filter_upwards [hCover t,X.path_prefix] with ω hSurv hp
      apply tendsto_const_nhds.congr'
      filter_upwards [hSurv] with n hn
      rw [min_eq_left hn.le,hp n t hn.le]
  have hPointwise (r : ℝ) : Tendsto
      (fun n => ∫ ω, scalarLifetimeCutoff (τ n) X.path g r.toNNReal ω ∂P) atTop
      (𝓝 (∫ z, g z ∂X.killedLaw r.toNNReal)) := by
    rw [hLaw,integral_map (hXm _).aemeasurable hg.aestronglyMeasurable]
    apply tendsto_integral_of_dominated_convergence (fun _ => (Cg : ℝ))
    · intro n
      apply Measurable.aestronglyMeasurable
      unfold scalarLifetimeCutoff
      exact Measurable.ite (measurableSet_lt measurable_const (hτ n))
        (hg.comp (hXm _)) measurable_const
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun ω => by
        unfold scalarLifetimeCutoff
        split_ifs
        · exact hgB _
        · simpa only [norm_zero] using Cg.coe_nonneg
    · filter_upwards [hCover r.toNNReal] with ω h
      exact tendsto_const_nhds.congr' (h.mono fun _ hn => by
        simp only [scalarLifetimeCutoff,τ,WithTop.coe_lt_coe,hn,ite_true])
  have hV : Tendsto V atTop (𝓝 (∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ z, g z ∂X.killedLaw r.toNNReal)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (Cg : ℝ))
    · intro n
      have hm := measurable_occupation_integrand X.path_joint_measurable (hτ n) hg
      exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · intro n
      apply ae_of_all _
      intro r
      change ‖∫ ω, scalarLifetimeCutoff (τ n) X.path g r.toNNReal ω ∂P‖ ≤ (Cg : ℝ)
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω => by
        unfold scalarLifetimeCutoff
        split_ifs
        · exact hgB _
        · simpa only [norm_zero] using Cg.coe_nonneg)).trans (by rw [probReal_univ,mul_one])
    · exact ae_of_all _ hPointwise
  exact tendsto_nhds_unique ((hT.sub_const _).congr' hPass) hV

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
