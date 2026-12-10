module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomLiveLaw
public import InterlacingDiffusions.Stochastic.RandomInitialDualFiltration

/-! The actual bottom solution on every closed finite prefix after
conservativity. The selected source equations on the countable chart
cover identify the canonical noise integral of the glued physical path. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.ContinuousLocalItoLocality

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.RandomInitialBottomLifetime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind}
  {R : ScalarDiffusionRegularOn a b I} {ξ : Ω → I}
  (X : RandomInitialBottomLifetime F R ξ)
  (hOne : ∀ t x, F.interiorTransition R t x univ = 1)

include hOne in
/-- Once its scalar lifetime is infinite, the physical path solves the
original, untransformed scalar SDE through every deterministic horizon. -/
theorem exists_livePrefix (z₀ : I) (T : ℝ≥0) :
    ∃ U : UnreflectedPrefixEquation P B hB ℱ hBa hind
      (fun z => Real.sqrt (2*a z)) b (fun _ => T), U.path = X.path := by
  let σ : ℝ → ℝ := fun z => Real.sqrt (2*a z)
  let K : ℝ≥0 → Ω → ℝ := fun t ω => σ ((X.observation z₀ t ω).val)
  let D : ℝ≥0 → Ω → ℝ := fun t ω => b ((X.observation z₀ t ω).val)
  have hσ : ContinuousOn σ I := (continuousOn_const.mul R.diffusion.continuousOn).sqrt
  have hb : ContinuousOn b I := R.drift
  have hKa : StronglyAdapted ℱ K := fun t =>
    (continuousOn_iff_continuous_domRestrict.mp hσ).comp_stronglyMeasurable (X.observation_adapted z₀ t)
  have hDa : StronglyAdapted ℱ D := fun t =>
    (continuousOn_iff_continuous_domRestrict.mp hb).comp_stronglyMeasurable (X.observation_adapted z₀ t)
  have hPhys := X.ae_observation_coe z₀ hOne
  have hGeo := X.ae_live_geometry hOne
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := by
    filter_upwards [hGeo,hPhys] with ω hg hp
    have he : (fun t => K t ω) = σ ∘ fun t => X.path t ω := funext fun t => congrArg σ (hp t)
    rw [he]
    exact hσ.comp_continuous hg.1 hg.2
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := by
    filter_upwards [hGeo,hPhys] with ω hg hp
    have he : (fun t => D t ω) = b ∘ fun t => X.path t ω := funext fun t => congrArg b (hp t)
    rw [he]
    exact hb.comp_continuous hg.1 hg.2
  refine ⟨{
    path := X.path
    noise := K
    drift := D
    adapted := X.adapted
    continuous_path := hGeo.mono fun _ h => h.1
    noise_adapted := hKa
    noise_continuous := hKc
    drift_adapted := hDa
    drift_continuous := hDc
    drift_integrable := hDc.mono fun _ h r t =>
      (h.comp continuous_real_toNNReal).intervalIntegrable r t
    noise_prefix := hPhys.mono fun _ hp t _ => congrArg σ (hp t)
    drift_prefix := hPhys.mono fun _ hp t _ => congrArg b (hp t)
    integral_equation := ?_ },rfl⟩
  have hLoc (j : ℕ) := continuousLocalIto_prefix_locality_imp (hB := hB) (hBa := hBa) (hind := hind)
    (X.equation j).noise K (X.equation j).noise_adapted hKa (X.equation j).noise_continuous hKc
  filter_upwards [X.ae_lifetime_eq_top hOne,hPhys,X.equation_path,ae_all_iff.mpr hLoc,
    ae_all_iff.mpr (fun j => (X.equation j).integral_equation),
    ae_all_iff.mpr (fun j => (X.equation j).noise_prefix),
    ae_all_iff.mpr (fun j => (X.equation j).drift_prefix)]
      with ω hLife hObs hp hL hEq hN hD t _
  obtain ⟨j,hj⟩ := X.cover ω t (hLife ▸ WithTop.coe_lt_top t)
  have he := hEq j t hj.le
  have hIto := hL j t (fun r hr => by
    rw [hN j r (hr.trans hj.le),hp j r (hr.trans hj.le)]
    exact (congrArg σ (hObs r)).symm) t le_rfl
  have hInt :
      (∫ r in Ioc (0 : ℝ) (t : ℝ), (X.equation j).drift r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrt : r.toNNReal ≤ t := by simpa using Real.toNNReal_mono hr.2
    change (X.equation j).drift r.toNNReal ω = D r.toNNReal ω
    rw [hD j r.toNNReal (hrt.trans hj.le),hp j r.toNNReal (hrt.trans hj.le)]
    exact (congrArg b (hObs r.toNNReal)).symm
  rw [hp j t hj.le,hp j 0 bot_le,hInt,hIto] at he
  exact he

end InterlacingDiffusions.Stochastic.ScalarStartLaw.RandomInitialBottomLifetime
