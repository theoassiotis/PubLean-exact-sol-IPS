module

public import InterlacingDiffusions.Stochastic.FellerReflectedCutoffMean
public import InterlacingDiffusions.Stochastic.FellerOneWallChart
public import InterlacingDiffusions.Stochastic.PrefixCoefficientCongruence
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixRestriction
public import InterlacingDiffusions.Stochastic.MultilevelRandomUnequalLyapunov

/-! The source Feller test for the opposite end is already zero near the
regular reflecting wall. Its stopped mean therefore admits the same
uniform bound when the compact stages actually include that wall. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

private def oppositeFellerFlatSet (reflectLower : Bool) (p q : ℝ) : Set ℝ :=
  if reflectLower then Iio p else Ioi q

private theorem isOpen_oppositeFellerFlatSet (reflectLower : Bool) (p q : ℝ) :
    IsOpen (oppositeFellerFlatSet reflectLower p q) := by
  cases reflectLower
  · exact isOpen_Ioi
  · exact isOpen_Iio

private theorem oppositeFellerFlatSet_iff {reflectLower : Bool} {p q z : ℝ} :
    z ∈ oppositeFellerFlatSet reflectLower p q ↔ (if reflectLower then z < p else q < z) := by
  cases reflectLower <;> rfl

private theorem fellerCutoffTest_zero_on_oppositeFellerFlatSet
    {a b : ℝ → ℝ} {c k v p q z : ℝ} {reflectLower : Bool}
    (hpq : p < q) (hz : z ∈ oppositeFellerFlatSet reflectLower p q) :
    fellerCutoffTest a b c k v p q (!reflectLower) z = 0 := by
  cases reflectLower
  · exact scalarLowerFellerLyapunov_eq_zero hpq (show q < z from hz).le
  · exact scalarUpperFellerLyapunov_eq_zero hpq (show z < p from hz).le

/-- The same opposite-side Feller test is nonnegative when the genuine
wall, at which it vanishes, is added to the interior state space. -/
theorem fellerCutoffTest_nonneg_on_regularWall_state
    {a b : ℝ → ℝ} {I : Set ℝ} {reflectLower : Bool} {wall c k v p q z : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hpq : p < q) (hWall : if reflectLower then wall < p else q < wall)
    (hz : z ∈ insert wall I) : 0 ≤ fellerCutoffTest a b c k v p q (!reflectLower) z := by
  rcases hz with he | hz
  · rw [he,fellerCutoffTest_zero_on_oppositeFellerFlatSet hpq (oppositeFellerFlatSet_iff.mpr hWall)]
  · exact fellerCutoffTest_nonneg R hc hk hv hz (!reflectLower)

/-- The opposite-end Feller test is smooth on an open neighbourhood of
the physical state space, including the regular reflecting endpoint. -/
theorem fellerCutoffTest_contDiffOn_regularWall_open
    {a b : ℝ → ℝ} {I : Set ℝ} {reflectLower : Bool} {wall c k v p q : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hpq : p < q) (hWall : if reflectLower then wall < p else q < wall) :
    ∃ U : Set ℝ, IsOpen U ∧ insert wall I ⊆ U ∧
      ContDiffOn ℝ 2 (fellerCutoffTest a b c k v p q (!reflectLower)) U := by
  let U := oppositeFellerFlatSet reflectLower p q
  have hU := isOpen_oppositeFellerFlatSet reflectLower p q
  have hI : ContDiffOn ℝ 2 (fellerCutoffTest a b c k v p q (!reflectLower)) I := by
    obtain ⟨hl,hu⟩ := R.fellerLyapunov_contDiffOn hc hk hv (p := p) (q := q)
    cases reflectLower
    · exact hl
    · exact hu
  refine ⟨I ∪ U,R.isOpen.union hU,?_,hI.union_of_isOpen ?_ R.isOpen hU⟩
  · rintro z (rfl | hz)
    · exact Or.inr (oppositeFellerFlatSet_iff.mpr hWall)
    · exact Or.inl hz
  · exact contDiffOn_const.congr (fun _ hz => fellerCutoffTest_zero_on_oppositeFellerFlatSet hpq hz)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {reflectLower : Bool} {wall : ℝ}
  {lower upper : ℕ → Ω → C(ℝ≥0,ℝ)} {cutoff : ℕ → Ω → ℝ≥0}
  (S : ∀ n, ReflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b
    (lower n) (upper n) (cutoff n))
  (E : ScalarOneWallExhaustion I reflectLower wall)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)

include R D in
set_option maxHeartbeats 1400000 in
/-- Uniform stopped means of the original Feller test on actual charts
including the reflecting endpoint. The compact coefficient extension is
used only on the stopped prefix and retains the path and both pushes. -/
theorem exists_random_fellerCutoffTest_mean_on_regularWall_charts
    {c k v p q : ℝ} {x₀ : ℕ → Ω → ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q) (hWall : if reflectLower then wall < p else q < wall)
    (hinit : ∀ n, ∀ᵐ ω ∂P, (S n).path 0 ω = x₀ n ω)
    (hInitial : ∀ n, Integrable (fun ω => fellerCutoffTest a b c k v p q (!reflectLower) (x₀ n ω)) P)
    (sensor : ℕ → ℝ≥0 → Ω → ℝ) (ha : ∀ n, StronglyAdapted ℱ (sensor n))
    (hcont : ∀ n, ∀ᵐ ω ∂P, Continuous (fun s => sensor n s ω))
    (T t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ T n)
    (hcut : ∀ n, ∀ᵐ ω ∂P, min (t n) (boundedClosedExitTime (sensor n) (T n) ω) ≤ cutoff n ω)
    (htrace : ∀ n, ∀ᵐ ω ∂P, ∀ s ≤ min (t n) (boundedClosedExitTime (sensor n) (T n) ω),
      (S n).path s ω ∈ Icc (E.lower n) (E.upper n))
    (hcontact : ∀ n, ∀ᵐ ω ∂P, 0 < min (t n) (boundedClosedExitTime (sensor n) (T n) ω) →
      ∀ s ≤ min (t n) (boundedClosedExitTime (sensor n) (T n) ω),
      ((S n).path s ω = lower n ω s ∨ (S n).path s ω = upper n ω s) →
        if reflectLower then (S n).path s ω < p else q < (S n).path s ω) :
    let f := fellerCutoffTest a b c k v p q (!reflectLower)
    let Z (n : ℕ) (ω : Ω) := (S n).path (min (t n) (boundedClosedExitTime (sensor n) (T n) ω)) ω
    ∃ C : ℝ≥0, ∀ n, Integrable (fun ω => f (Z n ω)) P ∧
      (∫ ω, f (Z n ω) ∂P) ≤ (∫ ω, f (x₀ n ω) ∂P) + (C : ℝ) * (t n : ℝ) := by
  let f := fellerCutoffTest a b c k v p q (!reflectLower)
  let U := oppositeFellerFlatSet reflectLower p q
  have hU : IsOpen U := isOpen_oppositeFellerFlatSet reflectLower p q
  have hWallU : wall ∈ U := oppositeFellerFlatSet_iff.mpr hWall
  have hf₀ (z : ℝ) (hz : z ∈ U) : f z = 0 := fellerCutoffTest_zero_on_oppositeFellerFlatSet hpq hz
  have hUpper (h : reflectLower = true) : f = scalarUpperFellerLyapunov a b c k v p q := by
    funext z
    simp [f,fellerCutoffTest,h]
  have hLower (h : reflectLower ≠ true) : f = scalarLowerFellerLyapunov a b c k v p q := by
    funext z
    simp [f,fellerCutoffTest,Bool.eq_false_of_ne_true h]
  have hfI : ContDiffOn ℝ 2 f I := by
    rcases R.fellerLyapunov_contDiffOn hc hk hv (p := p) (q := q) with ⟨hl,hu⟩
    by_cases h : reflectLower = true
    · rw [hUpper h]
      exact hu
    · rw [hLower h]
      exact hl
  have hfU : ContDiffOn ℝ 2 f U := contDiffOn_const.congr hf₀
  have hf : ContDiffOn ℝ 2 f (I ∪ U) := hfI.union_of_isOpen hfU R.isOpen hU
  obtain ⟨C,hC⟩ := R.fellerLyapunov_generator_bounded hc hk hv hp hq hpq
  have hGen (z : ℝ) (hz : z ∈ I ∪ U) : scalarDiffusionGenerator a b f z ≤ (C : ℝ) := by
    rcases hz with hz | hz
    · by_cases h : reflectLower = true
      · rw [hUpper h]
        exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (hC z hz).2)
      · rw [hLower h]
        exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (hC z hz).1)
    · have hfz : f =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hU.mem_nhds hz] with w hw
        exact hf₀ w hw
      have hD0 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
        funext w
        exact deriv_const w 0
      rw [scalarDiffusionGenerator,hfz.deriv_eq,hfz.deriv.deriv_eq,hD0,deriv_const,mul_zero,mul_zero,add_zero]
      exact C.coe_nonneg
  refine ⟨C,fun n => ?_⟩
  let η := fun ω => min (t n) (boundedClosedExitTime (sensor n) (T n) ω)
  have hseg : Icc (E.lower n) (E.upper n) ⊆ I ∪ U := by
    intro z hz
    rcases E.chart_subset_state n hz with he | hI
    · exact Or.inr (he.symm ▸ hWallU)
    · exact Or.inl hI
  obtain ⟨g,hg,_,_,hgEq⟩ := exists_scalar_C2_segment_extension (R.isOpen.union hU) hf
    (E.lower_lt_upper n).le hseg
  obtain ⟨A⟩ := E.exists_twoRegularExtension_of_bcPlus R D n
  let V := (S n).restrictPrefix η (hcut n) (lower n) (upper n)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  have hPath : V.path = (S n).path := rfl
  let Q := V.congrCoefficients (fun z => Real.sqrt (2*A.diffusion z)) A.drift
    ((htrace n).mono fun ω h s hs => by rw [hPath,A.diffusion_eq (h s hs)])
    ((htrace n).mono fun ω h s hs => (A.drift_eq (h s hs)).symm)
  have hQ : Q.path = (S n).path := hPath
  have hGenQ (z : ℝ) (hz : z ∈ Icc (E.lower n) (E.upper n)) :
      scalarDiffusionGenerator A.diffusion A.drift g z ≤ (C : ℝ) := by
    rw [scalarDiffusionGenerator,A.diffusion_eq hz,A.drift_eq hz,(hgEq z hz).deriv_eq,(hgEq z hz).deriv.deriv_eq]
    exact hGen z (hseg hz)
  have hContact (ω : Ω) (s : ℝ≥0) (hRng : (S n).path s ω ∈ Icc (E.lower n) (E.upper n))
      (hh : if reflectLower then (S n).path s ω < p else q < (S n).path s ω) :
      deriv g (Q.path s ω) = 0 := by
    rw [hQ,(hgEq _ hRng).deriv_eq]
    apply deriv_fellerCutoffTest_eq_zero hpq (!reflectLower)
    by_cases h : reflectLower = true
    · simp only [h,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at hh ⊢
      exact hh
    · have h' := Bool.eq_false_of_ne_true h
      simp only [h',Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at hh ⊢
      exact hh
  have hL : ∀ᵐ ω ∂P, 0 < η ω → ∀ s ≤ η ω, Q.path s ω = lower n ω s → deriv g (Q.path s ω) = 0 := by
    filter_upwards [htrace n,hcontact n] with ω hr hcω hp s hs he
    exact hContact ω s (hr s hs) (hcω hp s hs (Or.inl ((congrFun (congrFun hQ s) ω).symm.trans he)))
  have hUwall : ∀ᵐ ω ∂P, 0 < η ω → ∀ s ≤ η ω, Q.path s ω = upper n ω s → deriv g (Q.path s ω) = 0 := by
    filter_upwards [htrace n,hcontact n] with ω hr hcω hp s hs he
    exact hContact ω s (hr s hs) (hcω hp s hs (Or.inr ((congrFun (congrFun hQ s) ω).symm.trans he)))
  have hEqInit : (fun ω => g (x₀ n ω)) =ᵐ[P] fun ω => f (x₀ n ω) := by
    filter_upwards [hinit n, htrace n] with ω hi htr
    exact (hgEq _ (hi ▸ htr 0 bot_le)).self_of_nhds
  have hm := Q.multilevel_random_closed_exit_lyapunov_mean A.regular (E.lower_lt_upper n).le (subset_univ _) g hg.contDiffOn C
    hGenQ (by simpa only [hQ] using hinit n) ((hInitial n).congr hEqInit.symm) (sensor n) (ha n) (hcont n) (T n) (t n) (ht n)
    (Eventually.of_forall fun _ => le_rfl) (by simpa only [hQ] using htrace n) hL hUwall
  have he : (fun ω => g (Q.path (η ω) ω)) =ᵐ[P] fun ω => f ((S n).path (η ω) ω) := by
    filter_upwards [htrace n] with ω heω
    rw [hQ,(hgEq _ (heω (η ω) le_rfl)).self_of_nhds]
  constructor
  · exact hm.1.congr he
  · rw [← integral_congr_ae he]
    have hMean := hm.2
    rw [integral_congr_ae hEqInit] at hMean
    exact hMean

include R D in
/-- The deterministic-start specialization of the compact reflected
Feller estimate, retaining the same original physical wall. -/
theorem exists_uniform_fellerCutoffTest_mean_on_regularWall_charts
    {c k v p q x₀ : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q) (hWall : if reflectLower then wall < p else q < wall)
    (_hx : ∀ n, x₀ ∈ Icc (E.lower n) (E.upper n))
    (hinit : ∀ n, ∀ᵐ ω ∂P, (S n).path 0 ω = x₀)
    (sensor : ℕ → ℝ≥0 → Ω → ℝ) (ha : ∀ n, StronglyAdapted ℱ (sensor n))
    (hcont : ∀ n, ∀ᵐ ω ∂P, Continuous (fun s => sensor n s ω))
    (T t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ T n) (H : ℝ≥0) (hH : ∀ n, t n ≤ H)
    (hcut : ∀ n, ∀ᵐ ω ∂P, min (t n) (boundedClosedExitTime (sensor n) (T n) ω) ≤ cutoff n ω)
    (htrace : ∀ n, ∀ᵐ ω ∂P, ∀ s ≤ min (t n) (boundedClosedExitTime (sensor n) (T n) ω),
      (S n).path s ω ∈ Icc (E.lower n) (E.upper n))
    (hcontact : ∀ n, ∀ᵐ ω ∂P, ∀ s ≤ min (t n) (boundedClosedExitTime (sensor n) (T n) ω),
      ((S n).path s ω = lower n ω s ∨ (S n).path s ω = upper n ω s) →
        if reflectLower then (S n).path s ω < p else q < (S n).path s ω) :
    let f := fellerCutoffTest a b c k v p q (!reflectLower)
    let Z (n : ℕ) (ω : Ω) := (S n).path (min (t n) (boundedClosedExitTime (sensor n) (T n) ω)) ω
    ∃ M : ℝ, ∀ n, Integrable (fun ω => f (Z n ω)) P ∧ (∫ ω, f (Z n ω) ∂P) ≤ M := by
  let f := fellerCutoffTest a b c k v p q (!reflectLower)
  obtain ⟨C, hC⟩ := exists_random_fellerCutoffTest_mean_on_regularWall_charts S E R D
    hc hk hv hp hq hpq hWall (x₀ := fun _ _ => x₀) hinit (fun _ => integrable_const _)
    sensor ha hcont T t ht hcut htrace (fun n => (hcontact n).mono fun _ h _ => h)
  refine ⟨f x₀ + (C : ℝ)*(H : ℝ), fun n => ⟨(hC n).1, ?_⟩⟩
  have h := (hC n).2
  rw [integral_const, probReal_univ, one_smul] at h
  change (∫ ω, f ((S n).path (min (t n) (boundedClosedExitTime (sensor n) (T n) ω)) ω) ∂P)
    ≤ f x₀ + (C : ℝ) * (H : ℝ)
  apply h.trans
  dsimp only [f]
  gcongr
  exact_mod_cast hH n

end InterlacingDiffusions.Stochastic
