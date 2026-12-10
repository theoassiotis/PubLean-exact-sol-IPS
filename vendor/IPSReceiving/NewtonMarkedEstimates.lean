import NewtonMarkedConsumer
import MarkedChainIntegrabilityConsumer
import ExactSolIPS.PolynomialGrowth

open MeasureTheory Polynomial
open scoped BigOperators Classical Matrix NNReal

namespace ExactSolIPS

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A positive even polynomial bounds all terminal backward-flow rows. -/
theorem exists_newtonTerminalEnvelope {N : ℕ}
    (C : Coefficients) (x : Fin N → ℝ) (τ : ℕ → ℝ≥0) (m : ℕ) :
    ∃ w : Polynomial ℝ, (∀ y, 0 ≤ w.eval y) ∧
      ∀ i y, ‖(observedNewtonP C x τ m i y : ℂ)‖ ≤ w.eval y := by
  let q (i : Fin N) := polynomialFlow C ((-(τ (m+1) : ℝ)) : ℂ)
    ((realNewtonTerminalPolynomial x i).map (algebraMap ℝ ℂ))
  let b (i : Fin N) := ∑ d ∈ Finset.range ((q i).natDegree + 1), ‖(q i).coeff d‖
  let A := ∑ i : Fin N, b i
  let w : Polynomial ℝ := Polynomial.C A * (1 + Polynomial.X ^ 2) ^ N
  have hb (i : Fin N) : 0 ≤ b i := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => hb i)
  have hw (y : ℝ) : w.eval y = A * (1 + y^2)^N := by simp [w]
  refine ⟨w, fun y => by rw [hw]; positivity, ?_⟩
  intro i y
  rw [hw]
  have hd : (q i).natDegree ≤ 2*N := by
    dsimp only [q]
    rw [polynomialFlow_natDegree]
    have h : ((realNewtonTerminalPolynomial x i).map (algebraMap ℝ ℂ)).natDegree ≤
        (realNewtonTerminalPolynomial x i).natDegree := natDegree_map_le
    rw [natDegree_realNewtonTerminalPolynomial] at h
    have := i.isLt
    omega
  have he := polynomial_norm_eval_le_lyapunov (q i) N hd y
  have hval : (observedNewtonP C x τ m i y : ℂ) = (q i).eval (y : ℂ) := by
    simpa only [observedNewtonP, q, Complex.ofReal_neg] using
      ofReal_realPolynomialFlow C (-(τ (m+1) : ℝ)) (realNewtonTerminalPolynomial x i) y
  rw [hval]
  exact he.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := b)
    (fun j _ => hb j) (Finset.mem_univ i)) (by positivity))

/-- A polynomial terminal weight propagated backwards from the last time.
Its pairings follow from the same polynomial semigroup as the Newton rows. -/
def observedEnvelopePolynomial (C : Coefficients) (τ : ℕ → ℝ≥0) (m : ℕ)
    (w : Polynomial ℝ) (a : ℕ) (y : ℝ) : ℝ :=
  realPolynomialFlow C ((τ (m+1) : ℝ) - (τ (a+1) : ℝ)) w y

theorem observedEnvelopePolynomial_at_terminal (C : Coefficients) (τ : ℕ → ℝ≥0)
    (m : ℕ) (w : Polynomial ℝ) (y : ℝ) :
    observedEnvelopePolynomial C τ m w m y = w.eval y := by
  simp only [observedEnvelopePolynomial, sub_self, realPolynomialFlow, Complex.ofReal_zero,
    polynomialFlow_zero_time, eval_map_real_complex, Complex.ofReal_re]

theorem integral_observedEnvelopePolynomial_step {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (hMoment : PolynomialDensityAgreement I C p)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (m : ℕ) (w : Polynomial ℝ)
    (a : ℕ) (x : ℝ) (hx : x ∈ I.carrier) :
    let P := observedEnvelopePolynomial C τ m w
    let L := observedScalarLink p.density τ
    IntegrableOn (fun y => L a (a+1) x y * P (a+1) y) I.carrier volume ∧
    (∫ y in I.carrier, L a (a+1) x y * P (a+1) y) = P a x := by
  let s : ℝ := (τ (a+1) : ℝ) - (τ (m+1) : ℝ)
  let t : ℝ := (τ ((a+1)+1) : ℝ) - (τ (m+1) : ℝ)
  have hst : s < t := by
    have h : (τ (a+1) : ℝ) < (τ ((a+1)+1) : ℝ) := hτ (Nat.lt_succ_self _)
    exact sub_lt_sub_right h _
  have h := density_backward_realPolynomial_propagation p hMoment w s t hst x hx
  have h1 : t - s = (τ ((a+1)+1) : ℝ) - (τ (a+1) : ℝ) := by dsimp [s,t]; ring
  have h2 : -t = (τ (m+1) : ℝ) - (τ ((a+1)+1) : ℝ) := by dsimp [t]; ring
  have h3 : -s = (τ (m+1) : ℝ) - (τ (a+1) : ℝ) := by dsimp [s]; ring
  simpa only [observedEnvelopePolynomial, observedScalarLink, h1, h2, h3] using h

/-- The scalar norm envelope is integrable on every marked tail and agrees
inside the interval with its finite continuation formula. Outside the
interval the first kernel of a nonempty tail is zero. -/
theorem markedPhysicalTail_normEnvelope {ι : Type*} (I : Interval)
    (W : ℝ → ℝ) (P : ℕ → ℝ → ℝ) (p : ℕ → ℕ → ℝ → ℝ → ℝ)
    (S : Finset ι) (level : ι → ℕ) (z c : ι → ℝ) (m : ℕ)
    (hz : ∀ i ∈ S, z i ∈ I.carrier) (hlev : ∀ i ∈ S, level i ≤ m)
    (hterminal : ∀ x, P m x = W x)
    (hp : ∀ a < m, ∀ x ∈ I.carrier, ∀ y ∈ I.carrier, 0 ≤ p a (a+1) x y)
    (hrec : ∀ i ∈ S, c i = markedContinuation P p S level z c (level i) (z i))
    (hP : ∀ a < m, ∀ x ∈ I.carrier,
      IntegrableOn (fun y => p a (a+1) x y * P (a+1) y) I.carrier volume ∧
      (∫ y in I.carrier, p a (a+1) x y * P (a+1) y) = P a x)
    (hprop : ∀ a < m, ∀ x ∈ I.carrier, ∀ i ∈ S, a+1 < level i →
      IntegrableOn (fun y => p a (a+1) x y * p (a+1) (level i) y (z i)) I.carrier volume ∧
      (∫ y in I.carrier, p a (a+1) x y * p (a+1) (level i) y (z i)) =
        p a (level i) x (z i))
    (d : ℕ) (hd : d ≤ m) :
    let L := markedPhysicalTail I S level z p (m-d) d
    AndreiefNormEnvelopeIntegrable W L ∧
      ∀ x ∈ I.carrier, andreiefNormEnvelope W L x =
        markedContinuation P p S level z c (m-d) x := by
  induction d with
  | zero =>
    have hEmpty : S.filter (fun i => m < level i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i hi => not_lt_of_ge (hlev i hi)
    simp [markedPhysicalTail, AndreiefNormEnvelopeIntegrable, andreiefNormEnvelope,
      markedContinuation, hEmpty, hterminal]
  | succ d ih =>
    let a := m - (d+1)
    have ha : a+1 = m-d := by dsimp [a]; omega
    have ham : a < m := by dsimp [a]; omega
    let L := markedPhysicalTail I S level z p (m-d) d
    let s := markedPhysicalStep I S level z p a
    let F (x y : ℝ) := ‖s.kernel x y‖ * andreiefNormEnvelope W L y
    have h := ih (by omega)
    have hconv (x : ℝ) (hx : x ∈ I.carrier) :
        F x =ᵐ[s.measure] fun y => p a (a+1) x y *
          markedContinuation P p S level z c (a+1) y := by
      filter_upwards [ae_mem_markedScalarMeasure I S level z hz (a+1)] with y hy
      have hxy : x ∈ I.carrier ∧ y ∈ I.carrier := ⟨hx, hy⟩
      simp only [F, s, markedPhysicalStep, ite_eq_left hxy,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp a ham x hx y hy)]
      calc
        _ = p a (a+1) x y * markedContinuation P p S level z c (m-d) y :=
          congrArg (p a (a+1) x y * ·) (h.2 y hy)
        _ = _ := by rw [ha]
    have hStep (x : ℝ) (hx : x ∈ I.carrier) :=
      integral_markedContinuation_step I P p S level z c hrec a x (hP a ham x hx) (hprop a ham x hx)
    have hF (x : ℝ) : Integrable (F x) s.measure := by
      by_cases hx : x ∈ I.carrier
      · exact (hStep x hx).1.congr (hconv x hx).symm
      · simpa only [F, s, markedPhysicalStep, hx, false_and, ite_false, norm_zero, zero_mul]
          using (show Integrable (fun _ : ℝ => (0 : ℝ)) s.measure from integrable_zero ℝ ℝ s.measure)
    change AndreiefNormEnvelopeIntegrable W (markedPhysicalStep I S level z p a ::
      markedPhysicalTail I S level z p (a+1) d) ∧ _
    rw [ha]
    refine ⟨⟨h.1, ?_⟩, ?_⟩
    · intro x
      change Integrable (F x) s.measure
      exact hF x
    · intro x hx
      rw [markedPhysicalTail, andreiefNormEnvelope]
      change (∫ y, ‖s.kernel x y‖ *
        andreiefNormEnvelope W (markedPhysicalTail I S level z p (a+1) d) y ∂s.measure) = _
      rw [ha]
      exact (integral_congr_ae (hconv x hx)).trans (hStep x hx).2

/-- Every initial Newton row pairs integrably with the propagated polynomial
envelope. Only the actual positive-time polynomial moment is used. -/
theorem integrable_observedNewtonQ_envelopePolynomial {I : Interval} {C : Coefficients} {N : ℕ}
    (p : ScalarTransitions I C) (hMoment : PolynomialDensityAgreement I C p)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (τ : ℕ → ℝ≥0)
    (ht : 0 < (τ 1 : ℝ)) (m : ℕ) (w : Polynomial ℝ) (i : Fin N) :
    IntegrableOn (fun y => observedNewtonQ p.density x τ 0 i y *
      observedEnvelopePolynomial C τ m w 0 y) I.carrier volume := by
  let s := -(τ (m+1) : ℝ)
  let t := (τ 1 : ℝ) - (τ (m+1) : ℝ)
  have hst : s < t := by dsimp [s, t]; linarith
  have h1 : t - s = (τ 1 : ℝ) := by dsimp [s,t]; ring
  have h2 : -t = (τ (m+1) : ℝ) - (τ 1 : ℝ) := by dsimp [t]; ring
  have hI (j : Fin N) :
      IntegrableOn (fun y => p.density (τ 1) (x j) y * observedEnvelopePolynomial C τ m w 0 y)
        I.carrier volume := by
    simpa only [observedEnvelopePolynomial, Nat.zero_add, h1, h2] using
      (density_backward_realPolynomial_propagation p hMoment w s t hst (x j) (hx j)).1
  let D (j : Fin N) := ∏ l ∈ Finset.univ.filter (fun l : Fin N => l ≤ i ∧ l ≠ j),
    (x j - x l)
  have he : (fun y => observedNewtonQ p.density x τ 0 i y * observedEnvelopePolynomial C τ m w 0 y)
      = fun y => ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ≤ i),
        (p.density (τ 1) (x j) y * observedEnvelopePolynomial C τ m w 0 y) / D j := by
    funext y
    simp only [observedNewtonQ, newtonDividedDifferenceDensity, newtonPrefixEvaluation,
      Nat.zero_add, Finset.sum_mul, D]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  exact integrable_finsetSum _ fun j _ => (hI j).div_const _

/-- The artificial first-link evaluation tags are finite and distinct.
Integrability at each tag supplies the full first-step norm envelope. -/
theorem integrable_markedInitial_norm {ι : Type*} {N : ℕ}
    (I : Interval) (S : Finset ι) (level : ι → ℕ) (z : ι → ℝ)
    (hz : ∀ i ∈ S, z i ∈ I.carrier) (f : Fin N → ℝ → ℝ)
    (W : ℝ → ℝ) (hW : ∀ y, 0 ≤ W y)
    (hf : ∀ i, Integrable (fun y => f i y * W y) (markedScalarMeasure I S level z 0))
    (a : ℝ) :
    Integrable (fun y => ‖(markedInitialStep I S level z f).kernel a y‖ * W y)
      (markedScalarMeasure I S level z 0) := by
  by_cases ha : ∃ i : Fin N, (i.val : ℝ) = a
  · obtain ⟨i, rfl⟩ := ha
    have h := (hf i).norm
    apply h.congr
    filter_upwards [ae_mem_markedScalarMeasure I S level z hz 0] with y hy
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hW y), markedInitialStep,
      ite_eq_left hy, markedInitialEvaluation_at_tag, Complex.norm_real]
  · have hEval (y : ℝ) : markedInitialEvaluation f a y = 0 := by
      unfold markedInitialEvaluation
      apply Finset.sum_eq_zero
      intro i _
      exact ite_eq_right (fun hi => ha ⟨i, hi⟩)
    have h0 : (fun y => ‖(markedInitialStep I S level z f).kernel a y‖ * W y) = 0 := by
      funext y
      simp [markedInitialStep, hEval]
    rw [h0]
    exact integrable_zero _ _ _

theorem measurable_markedPhysicalStep_observedScalarLink {ι : Type*} {I : Interval}
    {C : Coefficients} (p : ScalarTransitions I C) (τ : ℕ → ℝ≥0) (hτ : StrictMono τ)
    (S : Finset ι) (level : ι → ℕ) (z : ι → ℝ) (a : ℕ) :
    Measurable (Function.uncurry (markedPhysicalStep I S level z
      (observedScalarLink p.density τ) a).kernel) := by
  have htime : 0 < (τ ((a+1)+1) : ℝ) - (τ (a+1) : ℝ) :=
    sub_pos.mpr (by exact_mod_cast hτ (Nat.lt_succ_self (a+1)))
  exact (Complex.continuous_ofReal.comp_continuousOn (p.smooth _ htime).continuousOn).measurable_piecewise
    continuousOn_const (I.measurableSet_carrier.prod I.measurableSet_carrier)

theorem measurable_markedInitialStep_observedNewtonQ {ι : Type*} {I : Interval}
    {C : Coefficients} {N : ℕ} (p : ScalarTransitions I C) (x : Fin N → ℝ)
    (hx : ∀ i, x i ∈ I.carrier) (τ : ℕ → ℝ≥0) (ht : 0 < (τ 1 : ℝ))
    (S : Finset ι) (level : ι → ℕ) (z : ι → ℝ) :
    Measurable (Function.uncurry (markedInitialStep I S level z
      (observedNewtonQ p.density x τ 0)).kernel) := by
  let f := observedNewtonQ p.density x τ 0
  let F (i : Fin N) (y : ℝ) := if y ∈ I.carrier then f i y else 0
  have hF (i : Fin N) : Measurable (F i) := by
    have hf : ContinuousOn (f i) I.carrier := by
      change ContinuousOn (fun y => f i y) I.carrier
      simp only [f, observedNewtonQ, newtonDividedDifferenceDensity, newtonPrefixEvaluation, Nat.zero_add]
      apply continuousOn_finsetSum
      intro j _
      apply ContinuousOn.div_const
      exact (p.smooth _ ht).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx j,hy⟩)
    exact hf.measurable_piecewise continuousOn_const I.measurableSet_carrier
  have hEq : Function.uncurry (markedInitialStep I S level z f).kernel =
      fun xy : ℝ × ℝ => ((∑ i : Fin N, if (i.val : ℝ) = xy.1 then F i xy.2 else 0 : ℝ) : ℂ) := by
    funext xy
    change (if xy.2 ∈ I.carrier then (markedInitialEvaluation f xy.1 xy.2 : ℂ) else 0) = _
    by_cases h : xy.2 ∈ I.carrier
    · simp only [ite_eq_left h, markedInitialEvaluation, F]
    · simp [h, F]
  rw [hEq]
  apply Complex.continuous_ofReal.measurable.comp
  apply Finset.measurable_sum
  intro i _
  exact ((hF i).comp measurable_snd).ite (measurableSet_eq_fun measurable_const measurable_fst)
    measurable_const

/-- Actual time links compose at every interior pair. -/
theorem observedScalarLink_chapmanKolmogorov {I : Interval} (p : ScalarDensity)
    (hCK : ScalarDensityChapmanKolmogorov I p) (τ : ℕ → ℝ≥0) (hτ : StrictMono τ)
    (a b c : ℕ) (hab : a < b) (hbc : b < c) (x y : ℝ)
    (hx : x ∈ I.carrier) (hy : y ∈ I.carrier) :
    let L := observedScalarLink p τ
    IntegrableOn (fun u => L a b x u * L b c u y) I.carrier volume ∧
    (∫ u in I.carrier, L a b x u * L b c u y) = L a c x y := by
  have ha : (τ (a+1) : ℝ) < (τ (b+1) : ℝ) := hτ (Nat.add_lt_add_right hab 1)
  have hb : (τ (b+1) : ℝ) < (τ (c+1) : ℝ) := hτ (Nat.add_lt_add_right hbc 1)
  have h := hCK _ (sub_pos.mpr ha) _ (sub_pos.mpr hb) x hx y hy
  have hc : (τ (b+1) : ℝ) - (τ (a+1) : ℝ) +
      ((τ (c+1) : ℝ) - (τ (b+1) : ℝ)) = (τ (c+1) : ℝ) - (τ (a+1) : ℝ) := by ring
  simpa only [observedScalarLink, hc] using h

/-- The mixed marked chain requires no additional full-joint moment premise.
Successive scalar propagation of an even terminal polynomial and finite
point evaluations at the marks supply absolute integrability of all steps. -/
theorem markedNewtonChainIntegrable_of_scalar {I : Interval} {C : Coefficients} {N : ℕ}
    (p : ScalarTransitions I C) (hMoment : PolynomialDensityAgreement I C p)
    (hCK : ScalarDensityChapmanKolmogorov I p.density)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (τ : ℕ → ℝ≥0)
    (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (m : ℕ) :
    MarkedNewtonChainIntegrable p x τ m := by
  intro k level z hz S
  obtain ⟨w, hw, hwb⟩ := exists_newtonTerminalEnvelope C x τ m
  let W := w.eval
  let P := observedEnvelopePolynomial C τ m w
  let L := observedScalarLink p.density τ
  let Q := observedNewtonQ p.density x τ
  let lev (i : Fin k) := (level i).val
  let d (i : Fin k) := if i ∈ S then (1 : ℝ) else 0
  let M := markedForwardMatrix L level z
  let V : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun i _ => P (lev i) (z i)
  let R := (1 - M * Matrix.diagonal d)⁻¹ * V
  let c (i : Fin k) := R i 0
  let T := markedPhysicalTail I S lev z L 0 m
  let s := markedInitialStep I S lev z (Q 0)
  have htime : StrictMono (fun a : ℕ => (τ (a+1) : ℝ)) :=
    fun a b hab => hτ (Nat.add_lt_add_right hab 1)
  have ht : 0 < (τ 1 : ℝ) := by exact_mod_cast hτ₀ ▸ hτ (by decide : 0 < 1)
  have hrec (i : Fin k) (hi : i ∈ S) :
      c i = markedContinuation P L S lev z c (lev i) (z i) :=
    markedContinuation_resolvent (N := 1) (fun a _ => P a) L S level z 0 i hi
  have htail := markedPhysicalTail_normEnvelope I W P L S lev z c m (fun i _ => hz i)
    (fun i _ => Nat.le_of_lt_succ (level i).isLt) (observedEnvelopePolynomial_at_terminal C τ m w)
    (fun a _ u hu v hv => p.nonnegative _ (sub_pos.mpr (htime (Nat.lt_succ_self a))) u hu v hv)
    hrec (fun a _ u hu => integral_observedEnvelopePolynomial_step p hMoment τ hτ m w a u hu)
    (fun a _ u hu i _ hi =>
      observedScalarLink_chapmanKolmogorov p.density hCK τ hτ a (a+1) (lev i)
        (Nat.lt_succ_self a) hi u (z i) hu (hz i))
    m le_rfl
  simp only [Nat.sub_self] at htail
  have hRows (i : Fin N) : Integrable
      (fun y => Q 0 i y * andreiefNormEnvelope W T y) s.measure := by
    have h := integral_initial_markedContinuation I P L S lev z c
      (fun a => Q (lev a) i (z a)) (Q 0 i) hrec _
      ⟨integrable_observedNewtonQ_envelopePolynomial p hMoment x hx τ ht m w i, rfl⟩
      (fun a _ ha => newton_density_forward_propagation p.density hCK (τ 1) (τ (lev a+1))
        ht (htime ha) x hx i (z a) (hz a))
      (fun a _ ha => by rw [ha])
    refine h.1.congr ?_
    filter_upwards [ae_mem_markedScalarMeasure I S lev z (fun a _ => hz a) 0] with y hy
    rw [htail.2 y hy]
  have hI : AndreiefNormEnvelopeIntegrable W (s :: T) :=
    ⟨htail.1, integrable_markedInitial_norm I S lev z (fun i _ => hz i) (Q 0)
      (andreiefNormEnvelope W T) (andreiefNormEnvelope_nonneg hw T) hRows⟩
  have hKtail (a b : ℕ) :
      ∀ u ∈ markedPhysicalTail I S lev z L a b, Measurable (Function.uncurry u.kernel) := by
    induction b generalizing a with
    | zero => simp [markedPhysicalTail]
    | succ b ih =>
      intro u hu
      rw [markedPhysicalTail, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact measurable_markedPhysicalStep_observedScalarLink p τ hτ S lev z a
      · exact ih (a+1) u hu
  have hK (u : InfiniteDyson.AndreiefChainStep) (hu : u ∈ s :: T) :
      Measurable (Function.uncurry u.kernel) := by
    rcases List.mem_cons.mp hu with rfl | hu
    · exact measurable_markedInitialStep_observedNewtonQ p x hx τ ht S lev z
    · exact hKtail 0 m u hu
  have hqm (i : Fin N) : Measurable (fun y => (observedNewtonP C x τ m i y : ℂ)) := by
    simp only [observedNewtonP, ofReal_realPolynomialFlow, Complex.ofReal_neg]
    exact ((polynomialFlow C ((-(τ (m+1) : ℝ)) : ℂ)
      ((realNewtonTerminalPolynomial x i).map (algebraMap ℝ ℂ))).continuous.comp
        Complex.continuous_ofReal).measurable
  exact andreiefChainIntegrable_of_normEnvelope hw _ hqm hwb (s :: T) hK hI

/-- The real kernel (89) gives the full factorial test identity at every
positive strictly increasing observation schedule for a strict start. The
only inputs beyond the process/semigroup interface are the scalar moments,
pointwise scalar composition, and the killed-law determinant sign. -/
theorem IsNoncolliding.hasNewtonCorrelations {Ω : Type*} [MeasurableSpace Ω]
    {N m : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {X : Process Ω N}
    (hX : IsNoncolliding Q x X) (hx : strictChamber I x)
    (times : Fin (m+1) → ℝ≥0) (ht : StrictMono times) (hpos : ∀ i, 0 < times i)
    (hDet : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (hMoment : PolynomialDensityAgreement I C p)
    (hCK : ScalarDensityChapmanKolmogorov I p.density) :
    HasDeterminantalCorrelations I X times
      (fun u v => (newtonSpaceTimeKernel p x (fun i => (times i : ℝ)) u v : ℂ)) := by
  let τ := finiteObservationSchedule times
  have hτ := strictMono_finiteObservationSchedule times ht hpos
  have hτ₀ := finiteObservationSchedule_zero times
  have hsign (k : ℕ) (z : Fin N → ℝ) (hz : strictChamber I z) :
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density (τ (k+1)-τ k) z :=
    hDet _ (sub_pos.mpr (by exact_mod_cast hτ (Nat.lt_succ_self k))) z hz
  have h := hX.hasNewtonCorrelations_of_markedIntegrability hx τ hτ hτ₀ hsign hMoment hCK
    (markedNewtonChainIntegrable_of_scalar p hMoment hCK x hx.1 τ hτ hτ₀ m)
  simpa only [τ, finiteObservationSchedule_observation] using h

#print axioms markedNewtonChainIntegrable_of_scalar
#print axioms IsNoncolliding.hasNewtonCorrelations

end
end ExactSolIPS
