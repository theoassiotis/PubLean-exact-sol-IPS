module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarMomentsPolynomial
import Mathlib.Tactic

/-! Lyapunov moments for the actual strict-survival lifetime scalar law.
The passage from compact prefixes uses the literal common glued path. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}

/-- A uniform actual-prefix nonnegative integral bound passes to the actual
lifetime killed law. Neither probability mass one nor conservativity is used. -/
theorem ScalarInteriorFamily.lintegral_killedLaw_le_of_prefix_bound
    (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (t : ℝ≥0) (D : ℝ≥0∞)
    (hbound : ∀n, ∫⁻z, f z ∂(F.prefix_data n).killedLaw t ≤ D) :
    ∫⁻z, f z ∂F.killedLaw t ≤ D := by
  classical
  let s : ℕ → Set Ω := fun n => {ω | t<F.clock n ω}
  let survival : Set Ω := {ω | (t : WithTop ℝ≥0)<F.lifetime ω}
  let g : ℕ → Ω → ℝ≥0∞ := fun n => (s n).indicator (fun ω => f (F.path t ω))
  let target : Ω → ℝ≥0∞ := survival.indicator (fun ω => f (F.path t ω))
  have hp : Measurable (F.path t) := ((F.path_adapted t).mono (ℱ.le t)).measurable
  have hs (n) : MeasurableSet (s n) := by
    apply ℱ.le t
    simpa only [s,WithTop.coe_le_coe,compl_ofPred,not_le] using (F.clock_isStoppingTime n t).compl
  have hsurvival : MeasurableSet survival := by
    apply ℱ.le t
    exact F.survival_measurableSet t
  have hm (n) : Measurable (g n) := (hf.comp hp).indicator (hs n)
  have he (n) : ∫⁻ω, g n ω ∂P = ∫⁻z, f z ∂(F.prefix_data n).killedLaw t := by
    rw [F.prefix_killedLaw_eq_glued n t,lintegral_map hf hp,← lintegral_indicator (hs n)]
  have hetarget : ∫⁻ω, target ω ∂P = ∫⁻z, f z ∂F.killedLaw t := by
    rw [ScalarInteriorFamily.killedLaw,lintegral_map hf hp,← lintegral_indicator hsurvival]
  have hlim : ∀ᵐω ∂P,Tendsto (fun n => g n ω) atTop (𝓝 (target ω)) := by
    filter_upwards [F.consistency_event] with ω hω
    apply tendsto_const_nhds.congr'
    by_cases hωlife : (t : WithTop ℝ≥0)<F.lifetime ω
    · obtain ⟨n,hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp hωlife
      filter_upwards [eventually_ge_atTop n] with m hm
      change survival.indicator _ ω = (s m).indicator _ ω
      rw [Set.indicator_of_mem (show ω∈survival from hωlife),
        Set.indicator_of_mem (show ω∈s m from hn.trans_le (hω n m hm).1)]
    · apply Eventually.of_forall
      intro n
      have hn : ¬t<F.clock n ω := fun hh => hωlife ((F.clock_lt_lifetime_coverage ω t).mpr ⟨n,hh⟩)
      change survival.indicator _ ω = (s n).indicator _ ω
      rw [Set.indicator_of_notMem (show ω∉survival from hωlife),
        Set.indicator_of_notMem (show ω∉s n from hn)]
  calc
    _ = ∫⁻ω,target ω ∂P := hetarget.symm
    _ = ∫⁻ω,liminf (fun n => g n ω) atTop ∂P :=
      lintegral_congr_ae (hlim.mono fun _ hh => hh.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ω,g n ω ∂P) atTop := lintegral_liminf_le hm
    _ ≤ D := liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun n => (he n).trans_le (hbound n)))

namespace ScalarStoppedPrefixSDE

variable {l u : ℝ} {T : ℝ≥0}
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x T)

/-- The killed moment is dominated by the genuine compact-stopped moment. -/
theorem lintegral_killedLaw_le_stopped (hT : 0<T) (hlx : l<x) (hxu : x<u)
    (f : ℝ → ℝ) (hf : Continuous f) (hfn : ∀z,0≤f z) (t : ℝ≥0) :
    ∫⁻z, ENNReal.ofReal (f z) ∂S.killedLaw t ≤
      ENNReal.ofReal (∫ω,f (S.compactStoppedPath t ω) ∂P) := by
  have hp : Measurable (S.path t) := ((S.adapted t).mono (ℱ.le t)).measurable
  rw [killedLaw,lintegral_map hf.measurable.ennreal_ofReal hp]
  calc
    _ = ∫⁻ω in {ω | t<scalarInteriorExit S.path l u T ω},
        ENNReal.ofReal (f (S.compactStoppedPath t ω)) ∂P := by
      apply lintegral_congr_ae
      have hs : MeasurableSet {ω | t<scalarInteriorExit S.path l u T ω} := by
        apply ℱ.le t
        simpa only [WithTop.coe_le_coe,compl_ofPred,not_le] using (S.exit_isStoppingTime t).compl
      filter_upwards [ae_restrict_mem hs] with ω hω
      simp only [compactStoppedPath,min_eq_left hω.le]
    _ ≤ ∫⁻ω,ENNReal.ofReal (f (S.compactStoppedPath t ω)) ∂P := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
    _ = _ := (ofReal_integral_eq_lintegral_ofReal
      (S.integrable_prefix_test hT hlx hxu f hf t) (Eventually.of_forall fun ω => hfn _)).symm

end ScalarStoppedPrefixSDE

/-- Uniform compact Lyapunov constants give actual finite lifetime moments.
The law is the literal strict-survival subprobability, including lost mass. -/
theorem ScalarInteriorFamily.lintegral_lyapunov_bound
    (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (R : ScalarDiffusionRegularOn a b I)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hfn : ∀z,0≤f z)
    (K : ℝ) (hK : 0≤K)
    (hgen : ∀z∈I,scalarDiffusionGenerator a b f z≤K*f z) (t : ℝ≥0) :
    ∫⁻z,ENNReal.ofReal (f z) ∂F.killedLaw t ≤ ENNReal.ofReal (f x*Real.exp (K*t)) := by
  apply F.lintegral_killedLaw_le_of_prefix_bound _ hf.continuous.measurable.ennreal_ofReal
  intro n
  let S := F.prefix_data n
  change (∫⁻z,ENNReal.ofReal (f z) ∂S.killedLaw t) ≤ _
  by_cases ht : t≤scalarInteriorHorizon n
  · exact (S.lintegral_killedLaw_le_stopped (scalarInteriorHorizon_pos n)
      (E.lower_initial n) (E.upper_initial n) f hf.continuous hfn t).trans
        (ENNReal.ofReal_le_ofReal (S.compact_lyapunov_moment_bound (F.noise_cap n)
          (F.noise_bound n) (scalarInteriorHorizon_pos n) (E.lower_initial n) (E.upper_initial n)
          (R.diffusion.continuousOn.mono (E.inside n)) (R.drift.mono (E.inside n))
          (fun z hz => (R.positive z (E.inside n hz)).le) f hf (fun z _ => hfn z) K hK
          (fun z hz => hgen z (E.inside n hz)) t ht))
  · have hs : {ω | t<scalarInteriorExit S.path (E.lower n) (E.upper n) (scalarInteriorHorizon n) ω} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      exact ht (hω.le.trans (boundedClosedExitTime_le _ _ ω))
    simp only [ScalarStoppedPrefixSDE.killedLaw,hs,Measure.restrict_empty,Measure.map_zero,lintegral_zero_measure]
    exact bot_le

theorem ScalarInteriorFamily.integrable_killedLaw_lyapunov
    (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (R : ScalarDiffusionRegularOn a b I)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hfn : ∀z,0≤f z)
    (K : ℝ) (hK : 0≤K)
    (hgen : ∀z∈I,scalarDiffusionGenerator a b f z≤K*f z) (t : ℝ≥0) :
    Integrable f (F.killedLaw t) := by
  apply (lintegral_ofReal_ne_top_iff_integrable hf.continuous.aestronglyMeasurable
    (Eventually.of_forall hfn)).mp
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (F.lintegral_lyapunov_bound R f hf hfn K hK hgen t)

theorem ScalarInteriorFamily.integral_killedLaw_lyapunov_bound
    (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (R : ScalarDiffusionRegularOn a b I)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hfn : ∀z,0≤f z)
    (K : ℝ) (hK : 0≤K)
    (hgen : ∀z∈I,scalarDiffusionGenerator a b f z≤K*f z) (t : ℝ≥0) :
    (∫z,f z ∂F.killedLaw t) ≤ f x*Real.exp (K*t) := by
  have hi := F.integrable_killedLaw_lyapunov R f hf hfn K hK hgen t
  have hh := F.lintegral_lyapunov_bound R f hf hfn K hK hgen t
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hfn)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hfn x) (Real.exp_pos _).le)).mp hh

end InterlacingDiffusions.Stochastic
