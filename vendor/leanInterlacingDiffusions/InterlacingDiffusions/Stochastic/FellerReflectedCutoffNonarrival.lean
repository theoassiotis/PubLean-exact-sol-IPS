module

public import InterlacingDiffusions.Stochastic.FellerReflectedLyapunov

/-! Cutoff-limit nonarrival from bounded means of the actual one-sided
Feller barriers. The cutoff responsible for an exit can change with the
exhaustion index. Each compact localization is treated on one full event. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BigOperators

namespace InterlacingDiffusions.Stochastic

/-- `true` selects the lower spatial cutoff and `false` the upper. -/
def fellerCutoffEnd {I : Set ℝ} {x : ℝ} (E : ScalarInteriorExhaustion I x)
    (lowerSide : Bool) (n : ℕ) : ℝ :=
  if lowerSide then E.lower n else E.upper n

/-- The actual one-sided Feller test whose growing tail matches
`fellerCutoffEnd`. -/
def fellerCutoffTest (a b : ℝ → ℝ) (c k v p q : ℝ) (lowerSide : Bool) (z : ℝ) : ℝ :=
  if lowerSide then scalarLowerFellerLyapunov a b c k v p q z
  else scalarUpperFellerLyapunov a b c k v p q z

theorem fellerCutoffTest_nonneg {a b : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I) {c k v p q z : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I) (hz : z ∈ I) (lowerSide : Bool) :
    0 ≤ fellerCutoffTest a b c k v p q lowerSide z := by
  cases lowerSide
  · exact (R.fellerLyapunov_nonneg hc hk hv hz).2
  · exact (R.fellerLyapunov_nonneg hc hk hv hz).1

theorem fellerCutoffTest_tendsto {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (E : ScalarInteriorExhaustion I x) (R : ScalarDiffusionRegularOn a b I)
    {c k v p q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q) (lowerSide : Bool)
    (hSigma : (if lowerSide then scalarFellerLowerSigma a b I c k v
      else scalarFellerUpperSigma a b I c k v) = ⊤) :
    Tendsto (fun n => fellerCutoffTest a b c k v p q lowerSide (fellerCutoffEnd E lowerSide n))
      atTop atTop := by
  cases lowerSide
  · exact E.fellerLyapunov_upper_tendsto_of_upperSigma_eq_top R hc hk hv hpq hq hSigma
  · exact E.fellerLyapunov_lower_tendsto_of_lowerSigma_eq_top R hc hk hv hpq hp hSigma

section Fatou

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

/-- A finite family of nonnegative cutoff tests with uniformly bounded
individual expectations cannot hit any of its divergent thresholds
at every late cutoff. The responsible coordinate may vary. -/
theorem ae_not_eventually_one_cutoff_of_bounded_test_means
    (Z : ι → ℕ → Ω → ℝ) (d : ι → ℕ → ℝ)
    (hMean : ∀ i, ∃ K : ℝ, ∀ n, Integrable (Z i n) P ∧ (∫ ω, Z i n ω ∂P) ≤ K)
    (hPos : ∀ i n, 0 ≤ᵐ[P] Z i n)
    (hDiv : ∀ i, Tendsto (d i) atTop atTop) :
    ∀ᵐ ω ∂P, ¬ ∀ᶠ n in atTop, ∃ i, d i n ≤ Z i n ω := by
  classical
  choose K hK using hMean
  let W (n : ℕ) (ω : Ω) := ∑ i, Z i n ω
  have hInt (n : ℕ) : Integrable (W n) P := integrable_finsetSum _ (fun i _ => (hK i n).1)
  have hBound (n : ℕ) : (∫ ω, W n ω ∂P) ≤ ∑ i, K i := by
    simp only [W,integral_finsetSum _ (fun i _ => (hK i n).1)]
    exact Finset.sum_le_sum (fun i _ => (hK i n).2)
  have hNonneg (n : ℕ) : 0 ≤ᵐ[P] W n := by
    filter_upwards [ae_all_iff.mpr (fun i => hPos i n)] with ω hZ
    exact Finset.sum_nonneg (fun i _ => hZ i)
  have hFatou := ae_not_tendsto_atTop_of_nonnegative_bounded_means W hInt hNonneg
    (∑ i, K i) hBound
  filter_upwards [hFatou,ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun i => hPos i n))]
    with ω hNo hZ hExit
  apply hNo
  apply tendsto_atTop.mpr
  intro r
  have hEvery : ∀ᶠ n : ℕ in atTop, ∀ i, r ≤ d i n :=
    eventually_all.mpr (fun i => tendsto_atTop.mp (hDiv i) r)
  filter_upwards [hExit,hEvery] with n hE hD
  obtain ⟨i,hi⟩ := hE
  exact ((hD i).trans hi).trans
    (Finset.single_le_sum (fun j _ => hZ n j) (Finset.mem_univ i))

/-- The actual Feller barriers rule out a late physical cutoff at every
exhaustion index. The terminal values can come from any consistent family
of compact stopped SDER prefixes. -/
theorem ae_not_eventually_feller_cutoff
    {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} (E : ScalarInteriorExhaustion I x)
    (R : ScalarDiffusionRegularOn a b I) {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (lowerSide : ι → Bool) (p q : ι → ℝ)
    (hp : ∀ i, p i ∈ I) (hq : ∀ i, q i ∈ I) (hpq : ∀ i, p i < q i)
    (hSigma : ∀ i, (if lowerSide i then scalarFellerLowerSigma a b I c k v
      else scalarFellerUpperSigma a b I c k v) = ⊤)
    (X : ι → ℕ → Ω → ℝ) (hX : ∀ i n, ∀ᵐ ω ∂P, X i n ω ∈ I)
    (hMean : ∀ i, ∃ K : ℝ, ∀ n,
      Integrable (fun ω => fellerCutoffTest a b c k v (p i) (q i) (lowerSide i) (X i n ω)) P ∧
        (∫ ω, fellerCutoffTest a b c k v (p i) (q i) (lowerSide i) (X i n ω) ∂P) ≤ K) :
    ∀ᵐ ω ∂P, ¬ ∀ᶠ n in atTop, ∃ i, X i n ω = fellerCutoffEnd E (lowerSide i) n := by
  let Z (i : ι) (n : ℕ) (ω : Ω) := fellerCutoffTest a b c k v (p i) (q i) (lowerSide i) (X i n ω)
  let d (i : ι) (n : ℕ) := fellerCutoffTest a b c k v (p i) (q i) (lowerSide i)
    (fellerCutoffEnd E (lowerSide i) n)
  have hPos (i : ι) (n : ℕ) : 0 ≤ᵐ[P] Z i n :=
    (hX i n).mono (fun _ h => fellerCutoffTest_nonneg R hc hk hv h (lowerSide i))
  have hDiv (i : ι) : Tendsto (d i) atTop atTop :=
    fellerCutoffTest_tendsto E R hc hk hv (hp i) (hq i) (hpq i) (lowerSide i) (hSigma i)
  filter_upwards [ae_not_eventually_one_cutoff_of_bounded_test_means Z d hMean hPos hDiv]
    with ω hNo hExit
  apply hNo
  filter_upwards [hExit] with n hn
  obtain ⟨i,hi⟩ := hn
  exact ⟨i,(congrArg (fellerCutoffTest a b c k v (p i) (q i) (lowerSide i)) hi).ge⟩

end Fatou

/-- Compare arbitrary common cutoffs to a second lifetime exhausted by
countably many compact clearance clocks. If the common limit were earlier
than one clearance clock then the localized cutoff values would come from
a physical exit at every late index, which the Feller bounds exclude.
For equal-size interlacing use one upper test. For unequal-size interlacing
use one lower and one upper test. -/
theorem ae_le_iSup_common_cutoff_of_feller
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} (E : ScalarInteriorExhaustion I x)
    (R : ScalarDiffusionRegularOn a b I) {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (lowerSide : ι → Bool) (p q : ℕ → ι → ℝ)
    (hp : ∀ j i, p j i ∈ I) (hq : ∀ j i, q j i ∈ I) (hpq : ∀ j i, p j i < q j i)
    (hSigma : ∀ i, (if lowerSide i then scalarFellerLowerSigma a b I c k v
      else scalarFellerUpperSigma a b I c k v) = ⊤)
    (X : ℕ → ι → ℕ → Ω → ℝ) (hX : ∀ j i n, ∀ᵐ ω ∂P, X j i n ω ∈ I)
    (hMean : ∀ j i, ∃ K : ℝ, ∀ n,
      Integrable (fun ω => fellerCutoffTest a b c k v (p j i) (q j i) (lowerSide i) (X j i n ω)) P ∧
        (∫ ω, fellerCutoffTest a b c k v (p j i) (q j i) (lowerSide i) (X j i n ω) ∂P) ≤ K)
    (κ υ : ℕ → Ω → ℝ≥0)
    (hExit : ∀ j, ∀ᵐ ω ∂P, (∀ n, κ n ω < υ j ω) →
      ∀ᶠ n in atTop, ∃ i, X j i n ω = fellerCutoffEnd E (lowerSide i) n)
    (τ : Ω → WithTop ℝ≥0)
    (hCovers : ∀ᵐ ω ∂P, τ ω ≤ ⨆ j, (υ j ω : WithTop ℝ≥0)) :
    ∀ᵐ ω ∂P, τ ω ≤ ⨆ n, (κ n ω : WithTop ℝ≥0) := by
  have hNo (j : ℕ) :=
    ae_not_eventually_feller_cutoff E R hc hk hv lowerSide (p j) (q j) (hp j)
      (hq j) (hpq j) hSigma (X j) (hX j) (hMean j)
  filter_upwards [ae_all_iff.mpr hNo,ae_all_iff.mpr hExit,hCovers] with ω hN hE hC
  apply hC.trans
  apply iSup_le
  intro j
  by_contra! hEarly
  apply hN j
  apply hE j
  intro n
  exact WithTop.coe_lt_coe.mp ((le_iSup (fun r => (κ r ω : WithTop ℝ≥0)) n).trans_lt hEarly)

end InterlacingDiffusions.Stochastic
