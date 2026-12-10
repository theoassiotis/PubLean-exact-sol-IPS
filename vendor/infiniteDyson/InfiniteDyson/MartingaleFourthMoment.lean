module

public import InfiniteDyson.ContinuousThresholdStop
public import Mathlib.Probability.CondVar
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecificLimits.Normed

/-! A bounded-bracket moment estimate for the real components of the stopped
finite Stieltjes martingales in Assiotis–Li, Lemma 8.23, arXiv:2609.26386v1. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InfiniteDyson

noncomputable section

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m}

/-- The conditional-expectation form of the bounded optional sampling identity. -/
theorem continuous_martingale_stoppedValue_ae_eq_condExp
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {M : ℝ≥0 → Ω → E}
    (hM : Martingale M F P) (hp : IsStronglyProgressive F M)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ) {T : ℝ≥0}
    (hT : ∀ ω, σ ω ≤ T) : stoppedValue M σ =ᵐ[P] P[M (T + 1) | hσ.measurableSpace] := by
  obtain ⟨hi, he⟩ := continuous_martingale_bounded_stopped_setIntegral F M hM hc σ hσ T hT
  exact ae_eq_condExp_of_forall_setIntegral_eq hσ.measurableSpace_le (hM.integrable (T + 1))
    (fun _ _ _ => hi.integrableOn) (fun A hA _ => he A hA)
    (measurable_stoppedValue hp hσ).stronglyMeasurable.aestronglyMeasurable

/-- The stopped squared increment has the expectation of the compensator's
increment, using only the martingale identity for the compensated square. -/
theorem continuous_martingale_stopped_squared_increment
    {M A : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P) (hp : IsStronglyProgressive F M)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (hL : ∀ t, MemLp (M t) 2 P)
    (hQ : Martingale (fun t ω => M t ω ^ 2 - A t ω) F P)
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω ^ 2 - A t ω))
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ) (hτ : IsStoppingTime F τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hT : ∀ ω, τ ω ≤ T) :
    (∫ ω, (stoppedValue M τ ω - stoppedValue M σ ω) ^ 2 ∂P) =
      ∫ ω, stoppedValue A τ ω - stoppedValue A σ ω ∂P := by
  let s := stoppedValue M σ
  let t := stoppedValue M τ
  let Q := fun t ω => M t ω ^ 2 - A t ω
  let Gs := hσ.measurableSpace
  let Gt := hτ.measurableSpace
  have hg : Gs ≤ Gt := hσ.measurableSpace_mono hτ hστ
  have hs := continuous_martingale_stoppedValue_ae_eq_condExp hM hp hc hσ
    (fun ω => (hστ ω).trans (hT ω))
  have ht := continuous_martingale_stoppedValue_ae_eq_condExp hM hp hc hτ hT
  have hsL : MemLp s 2 P := ((hL (T + 1)).condExp one_le_two).ae_eq hs.symm
  have htL : MemLp t 2 P := ((hL (T + 1)).condExp one_le_two).ae_eq ht.symm
  have hstE : P[t | Gs] =ᵐ[P] s :=
    (condExp_congr_ae ht).trans ((condExp_condExp_of_le hg hτ.measurableSpace_le).trans hs.symm)
  have hsmeas : StronglyMeasurable[Gs] s := (measurable_stoppedValue hp hσ).stronglyMeasurable
  have hprod : Integrable (s * t) P := memLp_one_iff_integrable.mp (hsL.mul htL)
  have hEq : (∫ ω, s ω * t ω ∂P) = ∫ ω, s ω ^ 2 ∂P := by
    change (∫ ω, (s * t) ω ∂P) = _
    rw [← integral_condExp (m := Gs) (μ := P) (f := s * t) hσ.measurableSpace_le]
    apply integral_congr_ae
    have hCa := condExp_mul_of_stronglyMeasurable_left hsmeas hprod
      (memLp_one_iff_integrable.mp (htL.mono_exponent one_le_two))
    filter_upwards [hCa, hstE] with ω h₁ h₂
    simpa only [Pi.mul_apply, pow_two] using h₁.trans (congrArg (s ω * ·) h₂)
  have hQint : Integrable (stoppedValue Q σ) P :=
    (continuous_martingale_bounded_stopped_setIntegral F Q hQ hQc σ hσ T
      (fun ω => (hστ ω).trans (hT ω))).1
  have hQtint : Integrable (stoppedValue Q τ) P :=
    (continuous_martingale_bounded_stopped_setIntegral F Q hQ hQc τ hτ T hT).1
  have hAint_s : Integrable (stoppedValue A σ) P :=
    (hsL.integrable_sq.sub hQint).congr (Eventually.of_forall fun ω => by
      change s ω ^ 2 - (s ω ^ 2 - stoppedValue A σ ω) = _
      ring)
  have hAint_t : Integrable (stoppedValue A τ) P :=
    (htL.integrable_sq.sub hQtint).congr (Eventually.of_forall fun ω => by
      change t ω ^ 2 - (t ω ^ 2 - stoppedValue A τ ω) = _
      ring)
  have hQeq : (∫ ω, stoppedValue Q σ ω ∂P) = ∫ ω, stoppedValue Q τ ω ∂P := by
    simpa only [setIntegral_univ] using
      continuous_martingale_bounded_sampling_setIntegral F Q hQ hQc σ τ hσ hτ hστ T hT
        Set.univ .univ
  change (∫ ω, s ω ^ 2 - stoppedValue A σ ω ∂P) =
    ∫ ω, t ω ^ 2 - stoppedValue A τ ω ∂P at hQeq
  rw [integral_sub hsL.integrable_sq hAint_s, integral_sub htL.integrable_sq hAint_t] at hQeq
  change (∫ ω, (t ω - s ω) ^ 2 ∂P) = _
  rw [integral_sub hAint_t hAint_s]
  calc
    (∫ ω, (t ω - s ω) ^ 2 ∂P) = ∫ ω, (t ω ^ 2 - 2 * (s ω * t ω)) + s ω ^ 2 ∂P := by
      congr 1
      funext ω
      ring
    _ = ((∫ ω, t ω ^ 2 ∂P) - 2 * (∫ ω, s ω * t ω ∂P)) + (∫ ω, s ω ^ 2 ∂P) := by
      have hp : Integrable (fun ω => 2 * (s ω * t ω)) P := hprod.const_mul 2
      simpa only [Pi.add_apply, Pi.sub_apply, integral_const_mul] using
        (integral_add (htL.integrable_sq.sub hp) hsL.integrable_sq).trans
          (congrArg (· + ∫ ω, s ω ^ 2 ∂P) (integral_sub htL.integrable_sq hp))
    _ = _ := by rw [hEq]; linarith

/-- The probability of crossing one more level decays when the bracket has a
deterministic bound. The two threshold values are attained before the cap. -/
theorem martingale_threshold_probability_step
    {M A : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P) (hc : ∀ ω, Continuous (fun t => M t ω))
    (hL : ∀ t, MemLp (M t) 2 P) (hQ : Martingale (fun t ω => M t ω ^ 2 - A t ω) F P)
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω ^ 2 - A t ω))
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (T : ℝ≥0) {C R a : ℝ}
    (hR : 0 < R) (ha : 0 ≤ a)
    (hA : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ ∀ t ≤ T, 0 ≤ A t ω ∧ A t ω ≤ C) :
    R ^ 2 * P.real {ω | upperThresholdTime (fun t ω => |M t ω|) (a + R) ω ≤ (T : WithTop ℝ≥0)} ≤
      C * P.real {ω | upperThresholdTime (fun t ω => |M t ω|) a ω ≤ (T : WithTop ℝ≥0)} := by
  let V : ℝ≥0 → Ω → ℝ := fun t ω => |M t ω|
  let q := upperThresholdTime V
  let S (r : ℝ) := {ω | q r ω ≤ (T : WithTop ℝ≥0)}
  let σ (r : ℝ) (ω : Ω) := min (q r ω) (T : WithTop ℝ≥0)
  let Z (r : ℝ) := stoppedValue M (σ r)
  have hVc (ω : Ω) : Continuous (fun t => V t ω) := (hc ω).abs
  have hVa : Adapted F V := fun t =>
    continuous_abs.measurable.comp (hM.stronglyMeasurable t).measurable
  have hqa (r : ℝ) : IsStoppingTime F (q r) := upperThresholdTime_isStoppingTime hVa hVc r
  have hSm (r : ℝ) : MeasurableSet (S r) := F.le T _ (hqa r T)
  have hσ (r : ℝ) : IsStoppingTime F (σ r) := (hqa r).min_const T
  have hσT (r : ℝ) (ω : Ω) : σ r ω ≤ (T : WithTop ℝ≥0) := min_le_right _ _
  have hσle : σ a ≤ σ (a + R) := fun ω =>
    min_le_min (upperThresholdTime_mono (hVc ω) (le_add_of_nonneg_right hR.le)) le_rfl
  have hp := hM.stronglyAdapted.isStronglyProgressive_of_continuous hc
  have hZ (r : ℝ) : MemLp (Z r) 2 P :=
    ((hL (T + 1)).condExp one_le_two).ae_eq
      (continuous_martingale_stoppedValue_ae_eq_condExp hM hp
        (Eventually.of_forall hc) (hσ r) (hσT r)).symm
  let J := fun ω => (Z (a + R) ω - Z a ω) ^ 2
  have hJ : Integrable J P := ((hZ (a + R)).sub (hZ a)).integrable_sq
  have hhit (ω : Ω) (r : ℝ) (hr : 0 ≤ r) (h0 : M 0 ω = 0) (hs : ω ∈ S r) :
      |Z r ω| = r := by
    have hq : q r ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hs
    have href : q r ω = ((q r ω).untopA : WithTop ℝ≥0) := by
      rw [WithTop.untopA_eq_untop hq, WithTop.coe_untop]
    unfold Z stoppedValue σ
    rw [min_eq_left (show q r ω ≤ (T : WithTop ℝ≥0) from hs)]
    apply upperThresholdTime_value_eq (hVc ω) _ href
    simpa [V, h0] using hr
  have hhigh : ∀ᵐ ω ∂P, (S (a + R)).indicator (fun _ => R ^ 2) ω ≤ J ω := by
    filter_upwards [hM0] with ω h0
    by_cases hm : ω ∈ S (a + R)
    · have hl : ω ∈ S a :=
        (upperThresholdTime_mono (hVc ω) (le_add_of_nonneg_right hR.le)).trans hm
      have h₁ := hhit ω a ha h0 hl
      have h₂ := hhit ω (a + R) (add_nonneg ha hR.le) h0 hm
      have hdiff := abs_abs_sub_abs_le_abs_sub (Z (a + R) ω) (Z a ω)
      rw [h₂, h₁, add_sub_cancel_left, abs_of_nonneg hR.le] at hdiff
      rw [Set.indicator_of_mem hm]
      exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hR.le] using hdiff)
    · rw [Set.indicator_of_notMem hm]
      exact sq_nonneg _
  have hAlower : 0 ≤ᵐ[P] (fun ω => stoppedValue A (σ (a + R)) ω - stoppedValue A (σ a) ω) := by
    filter_upwards [hA] with ω hω
    have ht : σ (a + R) ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hσT (a + R) ω)
    exact sub_nonneg.mpr (hω.1 (WithTop.untopA_mono ht (hσle ω)))
  have hAupper : ∀ᵐ ω ∂P, stoppedValue A (σ (a + R)) ω - stoppedValue A (σ a) ω ≤
      (S a).indicator (fun _ => C) ω := by
    filter_upwards [hA] with ω hω
    by_cases hm : ω ∈ S a
    · rw [Set.indicator_of_mem hm]
      exact sub_le_self _ (hω.2 _ (WithTop.untopA_le (hσT a ω))).1 |>.trans
        (hω.2 _ (WithTop.untopA_le (hσT (a + R) ω))).2
    · have hq : (T : WithTop ℝ≥0) < q a ω := lt_of_not_ge hm
      have hq' : (T : WithTop ℝ≥0) ≤ q (a + R) ω :=
        hq.le.trans (upperThresholdTime_mono (hVc ω) (le_add_of_nonneg_right hR.le))
      unfold stoppedValue σ
      rw [min_eq_right hq.le, min_eq_right hq', Set.indicator_of_notMem hm, sub_self]
  have hlowInt : Integrable ((S (a + R)).indicator (fun _ : Ω => R ^ 2)) P :=
    (integrable_const _).indicator (hSm (a + R))
  calc
    _ = ∫ ω, (S (a + R)).indicator (fun _ => R ^ 2) ω ∂P := by
      rw [integral_indicator (hSm (a + R)), setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, J ω ∂P := integral_mono_ae hlowInt hJ hhigh
    _ = ∫ ω, stoppedValue A (σ (a + R)) ω - stoppedValue A (σ a) ω ∂P :=
      continuous_martingale_stopped_squared_increment hM hp (Eventually.of_forall hc) hL hQ hQc
        (hσ a) (hσ (a + R)) hσle (hσT (a + R))
    _ ≤ ∫ ω, (S a).indicator (fun _ => C) ω ∂P :=
      integral_mono_of_nonneg hAlower ((integrable_const _).indicator (hSm a)) hAupper
    _ = _ := by rw [integral_indicator (hSm a), setIntegral_const, smul_eq_mul, mul_comm]

/-- Iterating the one-level probability bound gives a geometric tail for the
entire stopped path on the bounded time interval. -/
theorem martingale_threshold_geometric_tail
    {M A : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P) (hc : ∀ ω, Continuous (fun t => M t ω))
    (hL : ∀ t, MemLp (M t) 2 P) (hQ : Martingale (fun t ω => M t ω ^ 2 - A t ω) F P)
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω ^ 2 - A t ω))
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (T : ℝ≥0) {C R : ℝ} (hR : 0 < R)
    (hCR : C ≤ R ^ 2 / 2)
    (hA : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ ∀ t ≤ T, 0 ≤ A t ω ∧ A t ω ≤ C)
    (n : ℕ) :
    P.real {ω | upperThresholdTime (fun t ω => |M t ω|) ((n : ℝ) * R) ω ≤ (T : WithTop ℝ≥0)} ≤
      (1 / 2 : ℝ) ^ n := by
  let S (n : ℕ) :=
    {ω | upperThresholdTime (fun t ω => |M t ω|) ((n : ℝ) * R) ω ≤ (T : WithTop ℝ≥0)}
  change P.real (S n) ≤ (1 / 2 : ℝ) ^ n
  induction n with
  | zero =>
    simpa only [pow_zero, probReal_univ] using (measureReal_mono (μ := P) (subset_univ (S 0)))
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) * R := mul_nonneg (Nat.cast_nonneg _) hR.le
    have hstep := martingale_threshold_probability_step hM hc hL hQ hQc hM0 T hR hn hA
    have he : (↑(n + 1) : ℝ) * R = (n : ℝ) * R + R := by push_cast; ring
    have hd : R ^ 2 * P.real (S (n + 1)) ≤ C * P.real (S n) := by
      dsimp only [S]
      rw [he]
      exact hstep
    have hnn : 0 ≤ P.real (S n) := measureReal_nonneg
    have hp : 0 < R ^ 2 := sq_pos_of_pos hR
    calc
      _ ≤ (C * P.real (S n)) / R ^ 2 := (le_div_iff₀ hp).2 (by simpa [mul_comm] using hd)
      _ ≤ (R ^ 2 / 2 * P.real (S n)) / R ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCR hnn) hp.le
      _ = (1 / 2 : ℝ) * P.real (S n) := by field_simp [hp.ne']
      _ ≤ _ := by rw [pow_succ']; exact mul_le_mul_of_nonneg_left ih (by norm_num)

/-- A single constant, independent of the martingale, in the fourth-moment bound. -/
def fourthMomentGeometricConstant : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * (1 / 2 : ℝ) ^ n

private theorem summable_fourthMomentGeometricConstant :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 4 * (1 / 2 : ℝ) ^ n) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 4
    (r := (1 / 2 : ℝ)) (by norm_num)
  have hs' := (summable_nat_add_iff 1).2 hs
  apply (hs'.mul_left 2).congr
  intro n
  push_cast
  rw [pow_succ]
  ring

/-- Integration of the geometric tail gives a fourth-moment bound for every
observable at the horizon that is dominated by the running path supremum. -/
theorem fourthMoment_of_geometric_threshold_tail {f : Ω → ℝ} (hf : Measurable f)
    (S : ℕ → Set Ω) (hS : ∀ n, MeasurableSet (S n)) {R : ℝ} (hR : 0 < R)
    (hTail : ∀ n, P.real (S n) ≤ (1 / 2 : ℝ) ^ n)
    (hDom : ∀ (n : ℕ) ω, (n : ℝ) * R ≤ |f ω| → ω ∈ S n) :
    eLpNorm f 4 P ≤ ENNReal.ofReal (R ^ 4 * fourthMomentGeometricConstant) ^ (1 / 4 : ℝ) := by
  let w (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 4 * R ^ 4
  let g (n : ℕ) : Ω → ℝ≥0∞ := (S n).indicator (fun _ => ENNReal.ofReal (w n))
  have hgn (n : ℕ) : AEMeasurable (g n) P := (measurable_const.indicator (hS n)).aemeasurable
  have hpow (a : ℝ) (ha : 0 ≤ a) : (ENNReal.ofReal a) ^ (4 : ℝ) = ENNReal.ofReal (a ^ 4) := by
    rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_natCast]
    norm_num
  have hfn : ∀ ω, ‖f ω‖ₑ ^ (4 : ℝ) ≤ ∑' n, g n ω := by
    intro ω
    let n := ⌊|f ω| / R⌋₊
    have hlo : (n : ℝ) * R ≤ |f ω| := (le_div_iff₀ hR).1 (Nat.floor_le (by positivity))
    have hhi : |f ω| ≤ ((n : ℝ) + 1) * R :=
      (div_lt_iff₀ hR).1 (Nat.lt_floor_add_one (|f ω| / R)) |>.le
    calc
      _ = ENNReal.ofReal (|f ω| ^ 4) := by
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact hpow _ (abs_nonneg _)
      _ ≤ g n ω := by
        dsimp only [g]
        rw [Set.indicator_of_mem (hDom n ω hlo)]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [w]
        rw [← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hhi _
      _ ≤ _ := ENNReal.le_tsum (f := fun j => g j ω) n
  have hterm (n : ℕ) : (∫⁻ ω, g n ω ∂P) ≤
      ENNReal.ofReal (R ^ 4 * (((n : ℝ) + 1) ^ 4 * (1 / 2 : ℝ) ^ n)) := by
    dsimp only [g]
    rw [lintegral_indicator_const (hS n)]
    have hP : P (S n) = ENNReal.ofReal (P.real (S n)) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [hP, ← ENNReal.ofReal_mul (by positivity : 0 ≤ w n)]
    apply ENNReal.ofReal_le_ofReal
    have hle := mul_le_mul_of_nonneg_left (hTail n) (show 0 ≤ w n by positivity)
    convert hle using 1
    dsimp [w]
    ring
  have hs := summable_fourthMomentGeometricConstant.mul_left (R ^ 4)
  have hintegral : (∫⁻ ω, ‖f ω‖ₑ ^ (4 : ℝ) ∂P) ≤
      ENNReal.ofReal (R ^ 4 * fourthMomentGeometricConstant) := by
    refine (lintegral_mono hfn).trans ?_
    rw [lintegral_tsum hgn, fourthMomentGeometricConstant, ← tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.tsum_le_tsum hterm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hf.stronglyMeasurable.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, one_div]
  exact ENNReal.rpow_le_rpow hintegral (by norm_num)

/-- A deterministic bracket cap gives a fourth-moment bound, even for an
a.e. continuous martingale in a filtration without usual conditions. A
continuous version in the relative null augmentation is used just to obtain
the scalar moment bound. The estimate is on the original random variable. -/
theorem martingale_eLpNorm_four_le_of_bounded_compensator
    {M A : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (hL : ∀ t, MemLp (M t) 2 P)
    (hQ : Martingale (fun t ω => M t ω ^ 2 - A t ω) F P)
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω ^ 2 - A t ω))
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) {T : ℝ≥0} {C R : ℝ} (hR : 0 < R)
    (hCR : C ≤ R ^ 2 / 2)
    (hA : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ ∀ t ≤ T, 0 ≤ A t ω ∧ A t ω ≤ C)
    (s : ℝ≥0) (hs : s ≤ T) :
    eLpNorm (M s) 4 P ≤ ENNReal.ofReal (R ^ 4 * fourthMomentGeometricConstant) ^ (1 / 4 : ℝ) := by
  obtain ⟨V, hVa, hVc, heV⟩ := exists_everywhere_continuous_relative_version hM.stronglyAdapted hc
  obtain ⟨W, hWa, hWc, heW⟩ := exists_everywhere_continuous_relative_version hQ.stronglyAdapted hQc
  let F' := MatrixBougerol.RelativeNullAugmentation.relativeFiltration P F
  let D : ℝ≥0 → Ω → ℝ := fun t ω => V t ω ^ 2 - W t ω
  have hWm : Martingale W F' P := (martingale_relativeFiltration hQ).congr hWa
    (fun t => heW.mono fun _ h => (h t).symm)
  have hVm : Martingale V F' P := (martingale_relativeFiltration hM).congr hVa
    (fun t => heV.mono fun _ h => (h t).symm)
  have hVL (t : ℝ≥0) : MemLp (V t) 2 P := (hL t).ae_eq (heV.mono fun _ h => (h t).symm)
  have hDe : ∀ᵐ ω ∂P, ∀ t, D t ω = A t ω := by
    filter_upwards [heV, heW] with ω hv hw
    intro t
    dsimp [D]
    rw [hv t, hw t]
    ring
  have hD : ∀ᵐ ω ∂P, Monotone (fun t => D t ω) ∧ ∀ t ≤ T, 0 ≤ D t ω ∧ D t ω ≤ C := by
    filter_upwards [hA, hDe] with ω hω he
    simpa only [he] using hω
  have hV0 : ∀ᵐ ω ∂P, V 0 ω = 0 := by
    filter_upwards [heV, hM0] with ω hv hm using (hv 0).trans hm
  have hfc : (fun t ω => V t ω ^ 2 - D t ω) = W := by
    funext t ω
    dsimp [D]
    ring
  let S (n : ℕ) := {ω | upperThresholdTime (fun t ω => |V t ω|) ((n : ℝ) * R) ω ≤ (T : WithTop ℝ≥0)}
  have hVa' : Adapted F' (fun t ω => |V t ω|) := fun t =>
    continuous_abs.measurable.comp (hVa t).measurable
  have hSm (n : ℕ) : MeasurableSet (S n) := F'.le T _
    (upperThresholdTime_isStoppingTime hVa' (fun ω => (hVc ω).abs) ((n : ℝ) * R) T)
  have hQc' : ∀ᵐ ω ∂P, Continuous (fun t => V t ω ^ 2 - D t ω) :=
    Eventually.of_forall fun ω => by
      have he : (fun t => V t ω ^ 2 - D t ω) = fun t => W t ω :=
        congrArg (fun (f : ℝ≥0 → Ω → ℝ) => fun t => f t ω) hfc
      rw [he]
      exact hWc ω
  have hTail (n : ℕ) : P.real (S n) ≤ (1 / 2 : ℝ) ^ n :=
    martingale_threshold_geometric_tail hVm hVc hVL (hfc.symm ▸ hWm)
      hQc' hV0 T hR hCR hD n
  rw [eLpNorm_congr_ae (heV.mono fun _ h => (h s).symm)]
  apply fourthMoment_of_geometric_threshold_tail ((hVa s).mono (F'.le s)).measurable S hSm hR hTail
  intro n ω hω
  exact (upperThresholdTime_le_iff ((hVc ω).abs)).2 ⟨s, hs, hω⟩

end
end InfiniteDyson
