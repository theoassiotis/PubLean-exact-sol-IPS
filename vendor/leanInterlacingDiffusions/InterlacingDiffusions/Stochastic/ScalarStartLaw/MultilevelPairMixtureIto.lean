module

public import MatrixBougerol.CanonicalItoLeftSum
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixExtension
public import InterlacingDiffusions.Kernel.MarkovInitialMixture
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The original local Itô equation passes to the fibres of a path-law
mixture on which the same driver is Brownian for the same filtration. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal MatrixBougerol.CanonicalItoLeftSum MatrixBougerol.InitiallyKnownItoReversal

namespace InterlacingDiffusions.Stochastic

/-- Conditional path laws need not be absolutely continuous with respect
to their mixture. A common subsequence of the original left sums instead
identifies the original equation on almost every fibre that has the
required Brownian and adaptedness data. -/
theorem continuousLocalIto_eq_ae_of_initialMixture
    {X Ω : Type*} [MeasurableSpace X] {mΩ : MeasurableSpace Ω}
    (ν : Measure X) [IsProbabilityMeasure ν]
    (C : Kernel X Ω) [IsMarkovKernel C]
    {P : Measure Ω} [IsProbabilityMeasure P] (hMix : P = C ∘ₘ ν)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (D : ℝ≥0 → Ω → ℝ)
    (hD : ∀ᵐ ω ∂P, ∀ t,
      D t ω = continuousLocalIto hB ℱ hBa hind K hKa hKc t ω) :
    ∀ᵐ x ∂ν, ∀ (hBx : IsBrownianReal B (C x))
      (hxInd : ∀ s t, s ≤ t → Indep
        (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) (C x))
      (hKcx : ∀ᵐ ω ∂C x, Continuous (fun t => K t ω)),
      ∀ᵐ ω ∂C x, ∀ t, D t ω = continuousLocalIto hBx ℱ hBa hxInd K hKa hKcx t ω := by
  have hTime (t : ℝ≥0) :
      ∀ᵐ x ∂ν, ∀ (hBx : IsBrownianReal B (C x))
        (hxInd : ∀ s r, s ≤ r → Indep
          (MeasurableSpace.comap (fun ω => B r ω-B s ω) inferInstance) (ℱ s) (C x))
        (hKcx : ∀ᵐ ω ∂C x, Continuous (fun t => K t ω)),
        D t =ᵐ[C x] continuousLocalIto hBx ℱ hBa hxInd K hKa hKcx t := by
    have he : continuousLocalIto hB ℱ hBa hind K hKa hKc t =ᵐ[P] D t :=
      hD.mono fun _ hd => (hd t).symm
    have hL := TendstoInMeasure.congr_right he
      (continuousLocalIto_leftSum_tendstoInMeasure hB ℱ hBa hind K hKa hKc t)
    obtain ⟨ns,hns,hLim⟩ := hL.exists_seq_tendsto_ae
    rw [hMix] at hLim
    filter_upwards [Measure.ae_ae_of_ae_comp hLim] with x hx hBx hxInd hKcx
    have hFine := TendstoInMeasure.comp
      (continuousLocalIto_leftSum_tendstoInMeasure hBx ℱ hBa hxInd K hKa hKcx t) hns.tendsto_atTop
    have hCoarse : TendstoInMeasure (C x) ((randomLeftSum B K t) ∘ ns) atTop (D t) :=
      tendstoInMeasure_of_tendsto_ae
        (fun j => (randomLeftSum_measurable ℱ hBa K hKa t (ns j)).aestronglyMeasurable) hx
    exact tendstoInMeasure_ae_unique hCoarse hFine
  let q := denseSeq ℝ≥0
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := by
    filter_upwards [hD,(continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1] with ω hEq hCont
    exact hCont.congr (fun t => (hEq t).symm)
  rw [hMix] at hDc
  filter_upwards [ae_all_iff.mpr (fun j : ℕ => hTime (q j)),Measure.ae_ae_of_ae_comp hDc]
    with x hx hDx hBx hxInd hKcx
  have hNodes := ae_all_iff.mpr (fun j : ℕ => hx j hBx hxInd hKcx)
  filter_upwards [hNodes,hDx,(continuousLocalIto_spec hBx ℱ hBa hxInd K hKa hKcx).2.1]
    with ω hEq hd hI
  have he := (denseRange_denseSeq ℝ≥0).equalizer hd hI (funext hEq)
  exact fun t => congrFun he t

/-- Keep the actual paths, individual regulators, and coefficient
processes when reading a reflected prefix equation on a conditional
Brownian fibre. The stopped equation uses the same original cutoff. -/
theorem ReflectedPrefixEquation.exists_on_initialMixture_fibre
    {X Ω : Type*} [MeasurableSpace X] {mΩ : MeasurableSpace Ω}
    (ν : Measure X) [IsProbabilityMeasure ν]
    (C : Kernel X Ω) [IsMarkovKernel C]
    {P : Measure Ω} [IsProbabilityMeasure P] (hMix : P = C ∘ₘ ν)
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
    {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
    {σ b : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0,ℝ)} {cutoff : Ω → ℝ≥0}
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper cutoff) :
    ∀ᵐ x ∂ν, ∀ (hBx : IsBrownianReal B (C x))
      (hxInd : ∀ s t, s ≤ t → Indep
        (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) (C x)),
      ∃ T : ReflectedPrefixEquation (C x) B hBx ℱ hBa hxInd σ b lower upper cutoff,
        T.path = S.path ∧ T.lowerPush = S.lowerPush ∧ T.upperPush = S.upperPush ∧
          T.noise = S.noise ∧ T.drift = S.drift := by
  let D := continuousLocalIto hB ℱ hBa hind S.noise S.noise_adapted S.noise_continuous
  have hD : ∀ᵐ ω ∂P, ∀ t, D t ω =
      continuousLocalIto hB ℱ hBa hind S.noise S.noise_adapted S.noise_continuous t ω :=
    Eventually.of_forall fun _ _ => rfl
  have hIto := continuousLocalIto_eq_ae_of_initialMixture ν C hMix hB ℱ hBa hind
    S.noise S.noise_adapted S.noise_continuous D hD
  have lift {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ x ∂ν, ∀ᵐ ω ∂C x, p ω :=
    Measure.ae_ae_of_ae_comp (hMix ▸ hp)
  filter_upwards [hIto,lift S.continuous_path,lift S.continuous_lower,lift S.continuous_upper,
    lift S.lower_zero,lift S.upper_zero,lift S.lower_bound,lift S.upper_bound,
    lift S.lower_contact,lift S.upper_contact,lift S.noise_continuous,lift S.drift_continuous,
    lift S.drift_integrable,lift S.noise_prefix,lift S.drift_prefix,lift S.integral_equation]
    with x hIx hPath hLC hUC hL0 hU0 hLb hUb hLcontact hUcontact hNoise hDrift hDriftInt hNP hDP hEq hBx hxInd
  let T : ReflectedPrefixEquation (C x) B hBx ℱ hBa hxInd σ b lower upper cutoff := {
    path := S.path
    noise := S.noise
    drift := S.drift
    lowerPush := S.lowerPush
    upperPush := S.upperPush
    adapted := S.adapted
    continuous_path := hPath
    continuous_lower := hLC
    continuous_upper := hUC
    lower_zero := hL0
    upper_zero := hU0
    regulator_adapted := S.regulator_adapted
    lower_bound := hLb
    upper_bound := hUb
    lower_contact := hLcontact
    upper_contact := hUcontact
    noise_adapted := S.noise_adapted
    noise_continuous := hNoise
    drift_adapted := S.drift_adapted
    drift_continuous := hDrift
    drift_integrable := hDriftInt
    noise_prefix := hNP
    drift_prefix := hDP
    integral_equation := by
      filter_upwards [hEq,hIx hBx hxInd hNoise] with ω hp hi t ht
      exact (hp t ht).trans (hi t) }
  exact ⟨T,rfl,rfl,rfl,rfl,rfl⟩

end InterlacingDiffusions.Stochastic
