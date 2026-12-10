module

public import InterlacingDiffusions.Stochastic.FellerReflectedCutoffNonarrival
public import InterlacingDiffusions.Stochastic.MultilevelRandomUnequalLyapunov

/-! Uniform Feller test means along an arbitrary sequence of actual
compact reflected prefixes. The localization horizon and balance between
physical and collision clocks may vary with the exhaustion index. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

private theorem multilevel_random_deriv_fellerCutoffTest_eq_zero {a b : ℝ → ℝ} {c k v p q z : ℝ}
    (hpq : p < q) (lowerSide : Bool) (hz : if lowerSide then q < z else z < p) :
    deriv (fellerCutoffTest a b c k v p q lowerSide) z = 0 := by
  cases lowerSide
  · exact deriv_scalarUpperFellerLyapunov_eq_zero hpq hz
  · exact deriv_scalarLowerFellerLyapunov_eq_zero hpq hz

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ}
  {lower upper : ℕ → Ω → C(ℝ≥0, ℝ)} {cutoff : ℕ → Ω → ℝ≥0}
  (S : ∀ n, ReflectedPrefixEquation P B hB ℱ hBa hind (fun r => Real.sqrt (2*a r)) b
    (lower n) (upper n) (cutoff n)) (R : ScalarDiffusionRegularOn a b I)

include R in
/-- The stopped Feller tests have a common generator-rate bound even when
initial values vary by compact stage. At any active wall, the test is flat on the appropriate side
of the interpolation interval. All other walls may be avoided on the prefix. -/
theorem exists_multilevel_random_fellerCutoffTest_mean
    {c k v p q : ℝ} {x₀ : ℕ → Ω → ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q) (lowerSide : Bool)
    (l u : ℕ → ℝ) (hlu : ∀ n, l n ≤ u n) (hseg : ∀ n, Icc (l n) (u n) ⊆ I)
    (hinit : ∀ n, ∀ᵐ ω ∂P, (S n).path 0 ω = x₀ n ω)
    (hInitial : ∀ n, Integrable (fun ω => fellerCutoffTest a b c k v p q lowerSide (x₀ n ω)) P)
    (sensor : ℕ → ℝ≥0 → Ω → ℝ) (ha : ∀ n, StronglyAdapted ℱ (sensor n))
    (hcont : ∀ n, ∀ᵐ ω ∂P, Continuous (fun s => sensor n s ω))
    (T t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ T n)
    (hcut : ∀ n, ∀ᵐ ω ∂P, min (t n) (boundedClosedExitTime (sensor n) (T n) ω) ≤ cutoff n ω)
    (htrace : ∀ n, ∀ᵐ ω ∂P, ∀ s ≤ min (t n) (boundedClosedExitTime (sensor n) (T n) ω),
      (S n).path s ω ∈ Icc (l n) (u n))
    (hcontact : ∀ n, ∀ᵐ ω ∂P, 0 < min (t n) (boundedClosedExitTime (sensor n) (T n) ω) →
      ∀ s ≤ min (t n) (boundedClosedExitTime (sensor n) (T n) ω), ((S n).path s ω = lower n ω s ∨ (S n).path s ω = upper n ω s) →
        if lowerSide then q < (S n).path s ω else (S n).path s ω < p) :
    let f := fellerCutoffTest a b c k v p q lowerSide
    let Z (n : ℕ) (ω : Ω) := (S n).path (min (t n) (boundedClosedExitTime (sensor n) (T n) ω)) ω
    ∃ C : ℝ≥0, ∀ n, Integrable (fun ω => f (Z n ω)) P ∧
      (∫ ω, f (Z n ω) ∂P) ≤ (∫ ω, f (x₀ n ω) ∂P) + (C : ℝ) * (t n : ℝ) := by
  let f := fellerCutoffTest a b c k v p q lowerSide
  have hf : ContDiffOn ℝ 2 f I := by
    cases lowerSide
    · exact (R.fellerLyapunov_contDiffOn hc hk hv).2
    · exact (R.fellerLyapunov_contDiffOn hc hk hv).1
  obtain ⟨C,hC⟩ := R.fellerLyapunov_generator_bounded hc hk hv hp hq hpq
  have hgen (x : ℝ) (hx : x ∈ I) : scalarDiffusionGenerator a b f x ≤ (C : ℝ) := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    cases lowerSide
    · exact (hC x hx).2
    · exact (hC x hx).1
  refine ⟨C,fun n => ?_⟩
  have hL : ∀ᵐ ω ∂P, 0 < min (t n) (boundedClosedExitTime (sensor n) (T n) ω) →
      ∀ s ≤ min (t n) (boundedClosedExitTime (sensor n) (T n) ω), (S n).path s ω = lower n ω s → deriv f ((S n).path s ω) = 0 :=
    (hcontact n).mono (fun _ h hp s hs hwall => multilevel_random_deriv_fellerCutoffTest_eq_zero hpq lowerSide (h hp s hs (Or.inl hwall)))
  have hU : ∀ᵐ ω ∂P, 0 < min (t n) (boundedClosedExitTime (sensor n) (T n) ω) →
      ∀ s ≤ min (t n) (boundedClosedExitTime (sensor n) (T n) ω), (S n).path s ω = upper n ω s → deriv f ((S n).path s ω) = 0 :=
    (hcontact n).mono (fun _ h hp s hs hwall => multilevel_random_deriv_fellerCutoffTest_eq_zero hpq lowerSide (h hp s hs (Or.inr hwall)))
  have hm := (S n).multilevel_random_closed_exit_lyapunov_mean R (hlu n) (hseg n) f hf C
    (fun x hx => hgen x (hseg n hx)) (hinit n) (hInitial n) (sensor n) (ha n) (hcont n)
    (T n) (t n) (ht n) (hcut n) (htrace n) hL hU
  exact hm

include R in
/-- The actual Feller test at every stopped compact prefix has one uniform
mean bound. At any active wall, the test is flat on the appropriate side
of the interpolation interval. All other walls may be avoided on the prefix. -/
theorem exists_uniform_multilevel_random_fellerCutoffTest_mean
    {c k v p q : ℝ} {x₀ : Ω → ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q) (lowerSide : Bool)
    (l u : ℕ → ℝ) (hlu : ∀ n, l n ≤ u n) (hseg : ∀ n, Icc (l n) (u n) ⊆ I)
    (hinit : ∀ n, ∀ᵐ ω ∂P, (S n).path 0 ω = x₀ ω)
    (hInitial : Integrable (fun ω => fellerCutoffTest a b c k v p q lowerSide (x₀ ω)) P)
    (sensor : ℕ → ℝ≥0 → Ω → ℝ) (ha : ∀ n, StronglyAdapted ℱ (sensor n))
    (hcont : ∀ n, ∀ᵐ ω ∂P, Continuous (fun s => sensor n s ω))
    (T t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ T n) (H : ℝ≥0) (hH : ∀ n, t n ≤ H)
    (hcut : ∀ n, ∀ᵐ ω ∂P, min (t n) (boundedClosedExitTime (sensor n) (T n) ω) ≤ cutoff n ω)
    (htrace : ∀ n, ∀ᵐ ω ∂P, ∀ s ≤ min (t n) (boundedClosedExitTime (sensor n) (T n) ω),
      (S n).path s ω ∈ Icc (l n) (u n))
    (hcontact : ∀ n, ∀ᵐ ω ∂P, ∀ s ≤ min (t n) (boundedClosedExitTime (sensor n) (T n) ω),
      ((S n).path s ω = lower n ω s ∨ (S n).path s ω = upper n ω s) →
        if lowerSide then q < (S n).path s ω else (S n).path s ω < p) :
    let f := fellerCutoffTest a b c k v p q lowerSide
    let Z (n : ℕ) (ω : Ω) := (S n).path (min (t n) (boundedClosedExitTime (sensor n) (T n) ω)) ω
    ∃ K : ℝ, ∀ n, Integrable (fun ω => f (Z n ω)) P ∧ (∫ ω, f (Z n ω) ∂P) ≤ K := by
  let f := fellerCutoffTest a b c k v p q lowerSide
  obtain ⟨C,hC⟩ := exists_multilevel_random_fellerCutoffTest_mean S R
    hc hk hv hp hq hpq lowerSide l u hlu hseg (x₀ := fun _ => x₀)
    hinit (fun _ => hInitial) sensor ha hcont T t ht hcut htrace
    (fun n => (hcontact n).mono fun _ h _ => h)
  refine ⟨(∫ ω, f (x₀ ω) ∂P)+(C : ℝ)*(H : ℝ),fun n => ⟨(hC n).1,?_⟩⟩
  exact (hC n).2.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hH n)) C.coe_nonneg) _)

end InterlacingDiffusions.Stochastic
