module

public import MatrixBougerol.CanonicalItoLawTransport
public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.PathExitStop

/-! Local Itô equations involving observed paths transfer through equality
of finite-window laws. The proof uses the literal left sums on that window. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.InitiallyKnownItoReversal MatrixBougerol.CanonicalItoLeftSum
open MatrixBougerol.JointInMeasureConvergence

namespace InterlacingDiffusions.Stochastic

private theorem randomLeftSum_eq_of_prefix
    {Ω Ω' : Type*} (B K : ℝ≥0 → Ω → ℝ) (B' K' : ℝ≥0 → Ω' → ℝ)
    (t : ℝ≥0) (ω : Ω) (ω' : Ω')
    (hB : ∀ s ≤ t, B s ω = B' s ω') (hK : ∀ s ≤ t, K s ω = K' s ω') (j : ℕ) :
    randomLeftSum B K t j ω = randomLeftSum B' K' t j ω' := by
  simp only [randomLeftSum,simpleItoSum]
  apply Finset.sum_congr rfl
  intro l hl
  have hn := Finset.mem_range.mp hl
  have hL := uniformItoTime_le t j l hn.le
  have hR := uniformItoTime_le t j (l+1) hn
  rw [hK _ hL,hB _ hL,hB _ hR]

/-- A measurable path functional which equals a canonical Itô integral in
one model equals the corresponding integral in any other Brownian model
with the same window law of the integrand, driver and functional. Times
after the observed horizon play no role in this transfer. -/
theorem continuousLocalIto_eq_of_window_identDistrib
    {Ω Ω' A : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    [MeasurableSpace A] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {BP KP : ℝ≥0 → Ω → ℝ} {BQ KQ : ℝ≥0 → Ω' → ℝ}
    (hBP : IsBrownianReal BP P) (hBQ : IsBrownianReal BQ Q)
    (ℱ : Filtration ℝ≥0 mΩ) (𝒢 : Filtration ℝ≥0 mΩ')
    (hBPa : StronglyAdapted ℱ BP) (hBQa : StronglyAdapted 𝒢 BQ)
    (hindP : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => BP t ω-BP s ω) inferInstance) (ℱ s) P)
    (hindQ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => BQ t ω-BQ s ω) inferInstance) (𝒢 s) Q)
    (hKPa : StronglyAdapted ℱ KP) (hKQa : StronglyAdapted 𝒢 KQ)
    (hKPc : ∀ᵐ ω ∂P, Continuous (fun t => KP t ω))
    (hKQc : ∀ᵐ ω ∂Q, Continuous (fun t => KQ t ω))
    (zP : Ω → A) (zQ : Ω' → A) (hZ : IdentDistrib zP zQ P Q)
    (B K : ℝ≥0 → A → ℝ) (hBm : ∀ s, Measurable (B s)) (hKm : ∀ s, Measurable (K s))
    (t : ℝ≥0) (d : A → ℝ) (hd : Measurable d)
    (hP : ∀ᵐ ω ∂P, ∀ s ≤ t, B s (zP ω) = BP s ω ∧ K s (zP ω) = KP s ω)
    (hQ : ∀ᵐ ω ∂Q, ∀ s ≤ t, B s (zQ ω) = BQ s ω ∧ K s (zQ ω) = KQ s ω)
    (hEq : (d ∘ zP) =ᵐ[P] continuousLocalIto hBP ℱ hBPa hindP KP hKPa hKPc t) :
    (d ∘ zQ) =ᵐ[Q] continuousLocalIto hBQ 𝒢 hBQa hindQ KQ hKQa hKQc t := by
  let IP := continuousLocalIto hBP ℱ hBPa hindP KP hKPa hKPc t
  let IQ := continuousLocalIto hBQ 𝒢 hBQa hindQ KQ hKQa hKQc t
  let fP (j : ℕ) (ω : Ω) := (d (zP ω),randomLeftSum BP KP t j ω)
  let fQ (j : ℕ) (ω : Ω') := (d (zQ ω),randomLeftSum BQ KQ t j ω)
  have hLaw (j : ℕ) : IdentDistrib (fP j) (fQ j) P Q := by
    let f (z : A) := (d z,randomLeftSum B K t j z)
    have hf : Measurable f := hd.prodMk (by
      simp only [randomLeftSum,simpleItoSum]
      exact Finset.measurable_sum _ fun l _ => (hKm _).mul ((hBm _).sub (hBm _)))
    refine ScalarWeakLaw.identDistrib_congr (hZ.comp hf) ?_ ?_
    · filter_upwards [hP] with ω h
      exact Prod.ext rfl (randomLeftSum_eq_of_prefix B K BP KP t (zP ω) ω
        (fun s hs => (h s hs).1) (fun s hs => (h s hs).2) j)
    · filter_upwards [hQ] with ω h
      exact Prod.ext rfl (randomLeftSum_eq_of_prefix B K BQ KQ t (zQ ω) ω
        (fun s hs => (h s hs).1) (fun s hs => (h s hs).2) j)
  have hp : TendstoInMeasure P fP atTop (fun ω => (d (zP ω),IP ω)) :=
    prod_tendstoInMeasure (fun _ => d ∘ zP) (d ∘ zP) (randomLeftSum BP KP t) IP
      (fun _ => (hd.comp_aemeasurable hZ.aemeasurable_fst).aestronglyMeasurable)
      (fun j => (randomLeftSum_measurable ℱ hBPa KP hKPa t j).aestronglyMeasurable)
      (tendstoInMeasure_of_tendsto_ae
        (fun _ => (hd.comp_aemeasurable hZ.aemeasurable_fst).aestronglyMeasurable)
        (Eventually.of_forall fun _ => tendsto_const_nhds))
      (continuousLocalIto_leftSum_tendstoInMeasure hBP ℱ hBPa hindP KP hKPa hKPc t)
  have hq : TendstoInMeasure Q fQ atTop (fun ω => (d (zQ ω),IQ ω)) :=
    prod_tendstoInMeasure (fun _ => d ∘ zQ) (d ∘ zQ) (randomLeftSum BQ KQ t) IQ
      (fun _ => (hd.comp_aemeasurable hZ.aemeasurable_snd).aestronglyMeasurable)
      (fun j => (randomLeftSum_measurable 𝒢 hBQa KQ hKQa t j).aestronglyMeasurable)
      (tendstoInMeasure_of_tendsto_ae
        (fun _ => (hd.comp_aemeasurable hZ.aemeasurable_snd).aestronglyMeasurable)
        (Eventually.of_forall fun _ => tendsto_const_nhds))
      (continuousLocalIto_leftSum_tendstoInMeasure hBQ 𝒢 hBQa hindQ KQ hKQa hKQc t)
  have hL := MatrixBougerol.IdentDistribInMeasureLimit.identDistrib_of_tendstoInMeasure
    _ _ _ _ hLaw hp hq
  let D : Set (ℝ × ℝ) := {v | v.1 = v.2}
  have hDm : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hFull : ∀ᵐ v ∂(P.map (fun ω => (d (zP ω),IP ω))), v ∈ D :=
    (ae_map_iff hL.aemeasurable_fst hDm).mpr hEq
  rw [hL.map_eq] at hFull
  exact (ae_map_iff hL.aemeasurable_snd hDm).mp hFull

end InterlacingDiffusions.Stochastic
