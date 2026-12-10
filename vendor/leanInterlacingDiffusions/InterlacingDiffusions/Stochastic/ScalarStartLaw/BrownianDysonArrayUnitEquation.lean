module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArray

/-! The actual whole-line Brownian array equations in their additive
pathwise form, retaining the same individual regulators. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.InitiallyKnownItoReversal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

section Scalar

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}

local notation "U" => (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ))

private theorem continuousLocalIto_unit_array :
    ∀ᵐ ω ∂P, ∀ t,
      continuousLocalIto hB ℱ hBa hind U (by intro s; exact stronglyMeasurable_const)
        (Eventually.of_forall fun _ => continuous_const) t ω = B t ω - B 0 ω := by
  let hUa : StronglyAdapted ℱ U := by intro t; exact stronglyMeasurable_const
  let hUc : ∀ᵐ ω ∂P, Continuous (fun r => U r ω) := Eventually.of_forall fun _ => continuous_const
  let J := continuousLocalIto hB ℱ hBa hind U hUa hUc
  have hFixed (t : ℝ≥0) : J t =ᵐ[P] fun ω => B t ω - B 0 ω := by
    have h := MatrixBougerol.CanonicalItoLeftSum.continuousLocalIto_leftSum_tendstoInMeasure
      hB ℱ hBa hind U hUa hUc t
    have hSum (j : ℕ) : randomLeftSum B U t j = fun ω => B t ω-B 0 ω := by
      funext ω
      simp only [randomLeftSum,simpleItoSum,one_mul]
      rw [Finset.sum_range_sub (fun i => B (uniformItoTime t j i) ω),uniformItoTime_last,uniformItoTime_zero]
    rw [show randomLeftSum B U t = fun (_ : ℕ) ω => B t ω - B 0 ω from funext hSum] at h
    apply tendstoInMeasure_ae_unique h
    apply tendstoInMeasure_of_tendsto_ae
    · intro j
      exact (((hBa t).mono (ℱ.le t)).sub ((hBa 0).mono (ℱ.le 0))).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => tendsto_const_nhds
  obtain ⟨d,hd⟩ := exists_dense_seq ℝ≥0
  filter_upwards [ae_all_iff.mpr (fun n => hFixed (d n)),hB.cont,
    (continuousLocalIto_spec hB ℱ hBa hind U hUa hUc).2.1] with ω hs hc hJ t
  have he : range d ⊆ {r | J r ω = B r ω - B 0 ω} := by
    rintro _ ⟨j,rfl⟩
    exact hs j
  exact closure_minimal he (isClosed_eq hJ (hc.sub continuous_const)) (hd t)

private theorem unit_noise_zero_drift_on_prefix
    (F G : ℝ≥0 → Ω → ℝ) (hFa : StronglyAdapted ℱ F)
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω))
    (T : ℝ≥0)
    (hF : ∀ᵐ ω ∂P, ∀ t ≤ T, F t ω = 1)
    (hG : ∀ᵐ ω ∂P, ∀ t ≤ T, G t ω = 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      continuousLocalIto hB ℱ hBa hind F hFa hFc t ω = B t ω ∧
      (∫ r in Ioc (0 : ℝ) (t : ℝ), G r.toNNReal ω) = 0 := by
  let hUa : StronglyAdapted ℱ U := by intro t; exact stronglyMeasurable_const
  let hUc : ∀ᵐ ω ∂P, Continuous (fun r => U r ω) := Eventually.of_forall fun _ => continuous_const
  have hLoc := MatrixBougerol.ContinuousLocalItoLocality.continuousLocalIto_prefix_locality
    hB ℱ hBa hind F U hFa hUa hFc hUc
  filter_upwards [hF,hG,hLoc,continuousLocalIto_unit_array (hB := hB) (hBa := hBa) (hind := hind),
    hB.eval_zero_ae_eq_zero] with ω hf hg hL hI h₀ t ht
  refine ⟨(hL T hf t ht).trans (by simp only [hI t,h₀,sub_zero]),?_⟩
  calc
    _ = ∫ r in Ioc (0 : ℝ) (t : ℝ), (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hh : r.toNNReal ≤ t := by simpa using Real.toNNReal_mono hr.2
      exact hg _ (hh.trans ht)
    _ = 0 := integral_zero _ _

/-- The literal unreflected Brownian equation on its actual prefix. -/
theorem UnreflectedPrefixEquation.ae_unit_brownian_eq
    {σ : ℝ → ℝ} {T : ℝ≥0}
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind σ fullLineBrownianB (fun _ => T))
    (hσ : ∀ x, σ x = 1) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, S.path t ω = S.path 0 ω + B t ω := by
  have h := unit_noise_zero_drift_on_prefix (hB := hB) (hBa := hBa) (hind := hind)
    S.noise S.drift S.noise_adapted S.noise_continuous T
    (S.noise_prefix.mono fun _ h t ht => (h t ht).trans (hσ _)) S.drift_prefix
  filter_upwards [h,S.integral_equation] with ω hh he t ht
  have e := he t ht
  rw [(hh t ht).1,(hh t ht).2] at e
  linarith

/-- The literal reflected Brownian equation on its actual prefix,
with the original increasing positive regulator terms. -/
theorem ReflectedPrefixEquation.ae_unit_brownian_eq
    {σ : ℝ → ℝ} {l u : Ω → C(ℝ≥0,ℝ)} {T : ℝ≥0}
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ fullLineBrownianB l u (fun _ => T))
    (hσ : ∀ x, σ x = 1) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      S.path t ω = S.path 0 ω + B t ω + S.lowerPush ω t - S.upperPush ω t := by
  have h := unit_noise_zero_drift_on_prefix (hB := hB) (hBa := hBa) (hind := hind)
    S.noise S.drift S.noise_adapted S.noise_continuous T
    (S.noise_prefix.mono fun _ h t ht => (h t ht).trans (hσ _)) S.drift_prefix
  filter_upwards [h,S.integral_equation] with ω hh he t ht
  have e := he t ht
  rw [(hh t ht).1,(hh t ht).2] at e
  linarith

end Scalar

section Array

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ} {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω-B n i s ω) inferInstance) (ℱ s) μ}
  {ξ : ∀ n, Ω → GTInteriorRow (univ : Set ℝ) n}
  {N : ℕ} {ν : Measure (GTInteriorRow (univ : Set ℝ) N)}

/-- Actual reference positions driven by the original Brownian values
and the very same regulator processes throughout each physical row. -/
theorem BrownianGTArrayOnBasis.ae_unit_path_equation
    (G : BrownianGTArrayOnBasis (B := B) hB hBa hind ξ N ν) (n : ℕ) (hn : n ≤ N) :
    ∀ᵐ ω ∂μ, ∀ t i,
      (G.ref n).path t ω i = (ξ n ω).val i + B n i t ω +
        (G.ref n).lowerPush t ω i - (G.ref n).upperPush t ω i := by
  classical
  cases n with
  | zero =>
    choose U hU using fun m : ℕ => G.bottom_equation (m : ℝ≥0)
    have hS (m : ℕ) := UnreflectedPrefixEquation.ae_unit_brownian_eq (U m)
      (by intro x; norm_num [fullLineBrownianA])
    filter_upwards [ae_all_iff.mpr hS,G.initial 0 hn] with ω hh hi t i
    have hei : i = 0 := Fin.ext (by have h := i.isLt; omega)
    subst i
    obtain ⟨m,hm⟩ := exists_nat_ge t
    have he := hh m t hm
    rw [hU m] at he
    change (G.ref 0).path t ω 0 = (G.ref 0).path 0 ω 0 + B 0 0 t ω at he
    rw [hi] at he
    simpa [G.lowerPush_zero,G.upperPush_zero] using he
  | succ k =>
    have hlt : k < N := Nat.lt_of_succ_le hn
    let U (m : ℕ) := (G.upper_equation k hlt (m : ℝ≥0)).some
    have hS (m : ℕ) : ∀ᵐ ω ∂μ, ∀ i t, t ≤ (m : ℝ≥0) →
        ((U m).equation i).path t ω = ((U m).equation i).path 0 ω + B (k+1) i t ω +
          ((U m).equation i).lowerPush ω t - ((U m).equation i).upperPush ω t :=
      ae_all_iff.mpr fun i => ReflectedPrefixEquation.ae_unit_brownian_eq ((U m).equation i)
        (by intro x; norm_num [brownianGTCoefficients,fullLineBrownianA])
    have hR (m : ℕ) := (U m).readout
    filter_upwards [ae_all_iff.mpr hS,ae_all_iff.mpr hR,G.initial (k+1) hn] with ω hh hr hi t i
    obtain ⟨m,hm⟩ := exists_nat_ge t
    have h₀ := (hr m 0 bot_le i).1
    obtain ⟨ht,hL,hU⟩ := hr m t hm i
    simpa only [ht,h₀,hL,hU,hi] using hh m i t hm

end Array

end InterlacingDiffusions.Stochastic.ScalarStartLaw
