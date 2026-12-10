module

public import InterlacingDiffusions.Stochastic.CompactExitMoments
public import InterlacingDiffusions.Stochastic.OneWallGrowthGronwall
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling
import Mathlib.Tactic

/-! Spatial-cutoff-independent Lyapunov moment estimates for actual scalar
compact stopped prefixes. All generator growth assumptions are explicit. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}
  (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x T)

/-- The actual stopped Dynkin inequality with a spatially uniform Lyapunov
constant. Expectation and time integration are interchanged by compactness. -/
theorem compact_lyapunov_volterra (C : ℝ≥0)
    (hC : ∀ᵐω ∂P, ∀t, ‖S.noise t ω‖≤(C:ℝ))
    (hT : 0<T) (hlx : l<x) (hxu : x<u)
    (hac : ContinuousOn a (Icc l u)) (hbc : ContinuousOn b (Icc l u))
    (ha : ∀z∈Icc l u,0≤a z)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hfn : ∀z∈Icc l u,0≤f z) (K : ℝ) (hK : 0≤K)
    (hgen : ∀z∈Icc l u,scalarDiffusionGenerator a b f z ≤ K*f z)
    (t : ℝ≥0) (ht : t≤T) :
    (∫ω, f (S.compactStoppedPath t ω) ∂P) ≤
      f x + K * ∫r in Ioc (0:ℝ) (t:ℝ), ∫ω, f (S.compactStoppedPath r.toNNReal ω) ∂P := by
  let τ := scalarInteriorExit S.path l u T
  obtain ⟨hfi,hLi,he⟩ := S.prefix_dynkin_local C hC hT hlx hxu ha
    isOpen_univ f hf.contDiffOn (subset_univ _) t ht
  obtain ⟨hgi,hge⟩ := S.compactStoppedPath_test hT hlx hxu f hf.continuous |>.2.2 t
  have hpoint (ω : Ω) :
      (∫r in Ioc (0:ℝ) (min t (τ ω):ℝ), scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) ≤
        K * ∫r in Ioc (0:ℝ) (t:ℝ), f (S.compactStoppedPath r.toNNReal ω) := by
    have hZc := S.compactStoppedPath_continuous ω
    have hZb := S.compactStoppedPath_mem hT hlx hxu
    have hf1 : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
    have hf2 : Continuous (deriv (deriv f)) :=
      by simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hf.continuous_iteratedDeriv' 2
    have hLc : Continuous (fun r : ℝ => scalarDiffusionGenerator a b f (S.compactStoppedPath r.toNNReal ω)) :=
      (((hac.comp_continuous hZc (fun s => hZb s ω)).mul (hf2.comp hZc)).add
        ((hbc.comp_continuous hZc (fun s => hZb s ω)).mul (hf1.comp hZc))).comp continuous_real_toNNReal
    have hPc : Continuous (fun r : ℝ => f (S.compactStoppedPath r.toNNReal ω)) :=
      (hf.continuous.comp hZc).comp continuous_real_toNNReal
    have heq : (∫r in Ioc (0:ℝ) (min t (τ ω):ℝ), scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) =
      ∫r in Ioc (0:ℝ) (min t (τ ω):ℝ), scalarDiffusionGenerator a b f (S.compactStoppedPath r.toNNReal ω) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      dsimp [compactStoppedPath]
      rw [min_eq_left ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right _ _))]
    rw [heq]
    calc
      _ ≤ ∫r in Ioc (0:ℝ) (min t (τ ω):ℝ), K*f (S.compactStoppedPath r.toNNReal ω) := by
        apply setIntegral_mono_on
          (hLc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          ((continuous_const.mul hPc).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          measurableSet_Ioc
        intro r _
        exact hgen _ (hZb _ ω)
      _ = K * ∫r in Ioc (0:ℝ) (min t (τ ω):ℝ), f (S.compactStoppedPath r.toNNReal ω) := integral_const_mul _ _
      _ ≤ K * ∫r in Ioc (0:ℝ) (t:ℝ), f (S.compactStoppedPath r.toNNReal ω) := by
        apply mul_le_mul_of_nonneg_left _ hK
        apply setIntegral_mono_set (hPc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (Eventually.of_forall fun r => hfn _ (hZb _ ω))
        exact Eventually.of_forall fun r hr => ⟨hr.1,hr.2.trans (by exact_mod_cast min_le_left t (τ ω))⟩
  have hle := integral_mono_ae hLi (hgi.const_mul K) (Eventually.of_forall hpoint)
  rw [integral_const_mul,hge] at hle
  change (∫ω, f (S.compactStoppedPath t ω) ∂P) - f x = _ at he
  linarith only [he,hle]

/-- Actual stopped Lyapunov moment bound, independent of the compact spatial
cutoff and of its noise cap, whenever the generator constant is uniform. -/
theorem compact_lyapunov_moment_bound (C : ℝ≥0)
    (hC : ∀ᵐω ∂P, ∀t, ‖S.noise t ω‖≤(C:ℝ))
    (hT : 0<T) (hlx : l<x) (hxu : x<u)
    (hac : ContinuousOn a (Icc l u)) (hbc : ContinuousOn b (Icc l u))
    (ha : ∀z∈Icc l u,0≤a z)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hfn : ∀z∈Icc l u,0≤f z) (K : ℝ) (hK : 0≤K)
    (hgen : ∀z∈Icc l u,scalarDiffusionGenerator a b f z ≤ K*f z)
    (t : ℝ≥0) (ht : t≤T) :
    (∫ω, f (S.compactStoppedPath t ω) ∂P) ≤ f x * Real.exp (K*t) := by
  let m : ℝ → ℝ := fun r => ∫ω, f (S.compactStoppedPath r.toNNReal ω) ∂P
  have hmc : Continuous m :=
    (S.compactStoppedPath_test hT hlx hxu f hf.continuous).2.1.comp continuous_real_toNNReal
  have hmn (r : ℝ) : 0≤m r :=
    integral_nonneg fun ω => hfn _ (S.compactStoppedPath_mem hT hlx hxu _ ω)
  have hv : ∀ r ∈ Icc (0:ℝ) (T:ℝ), m r ≤ f x + K * ∫s in (0:ℝ)..r,m s := by
    intro r hr
    have hh := S.compact_lyapunov_volterra C hC hT hlx hxu hac hbc ha f hf hfn K hK hgen
      r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    simpa only [Real.coe_toNNReal r hr.1,intervalIntegral.integral_of_le hr.1,m] using hh
  have hg := continuous_volterra_le_exp m hmc (f x) K T (hfn x ⟨hlx.le,hxu.le⟩)
    hK (fun r _ => hmn r) hv
  simpa only [m,Real.toNNReal_coe] using hg t ⟨t.coe_nonneg,NNReal.coe_le_coe.mpr ht⟩

end InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE
