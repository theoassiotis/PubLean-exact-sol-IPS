module

public import ExactSolIPS.ReflectedGapReduction
public import ExactSolIPS.ReflectedPsiRepresentation
public import ExactSolIPS.BackwardMartingale

@[expose] public section

open MeasureTheory Set
open scoped BigOperators NNReal

namespace ExactSolIPS

noncomputable section

/-- The hatted primitive in (41). The sign is part of the oriented
primitive from the upper endpoint, including when it is infinite. -/
def rightIntegral (I : Interval) (m : ℕ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if m = 0 then f y else
    (-1 : ℝ) ^ m * ∫ z in I.carrier ∩ Ioi y,
      (z - y) ^ (m - 1) / ((m - 1).factorial : ℝ) * f z

/-- The common positive-order convention differentiates the arrival
variable. The two negative-order conventions have opposite anchors. -/
def reflectedDifferintegral (d : Direction) (I : Interval) (j i : ℕ)
    (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  match d with
  | .up => leftDifferintegral I j i f y
  | .down => if j ≤ i then rightIntegral I (i - j) f y else iteratedDeriv (j - i) f y

/-- The transition determinant in (40) or (41), with source level and
initial position indexed by its row and derivative order by column minus row. -/
def reflectedTransitionDeterminant {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (d : Direction) (p : LevelTransitions I C₀ N) (t : ℝ) (x y : Fin N → ℝ) : ℝ :=
  (Matrix.of fun i j =>
    reflectedDifferintegral d I j.val i.val ((p i).density t (x i)) (y j)).det

theorem measurableSet_reflectedTransitionChamber (d : Direction) (I : Interval) (N : ℕ) :
    MeasurableSet {y : Fin N → ℝ | d.chamber I y} := by
  have hI : MeasurableSet {y : Fin N → ℝ | ∀ i, y i ∈ I.carrier} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i : Fin N => (measurable_pi_apply i) I.measurableSet_carrier)
  cases d
  · change MeasurableSet ({y : Fin N → ℝ | ∀ i, y i ∈ I.carrier} ∩ {y | Monotone y})
    refine hI.inter ?_
    simp only [Monotone, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  · change MeasurableSet ({y : Fin N → ℝ | ∀ i, y i ∈ I.carrier} ∩ {y | Antitone y})
    refine hI.inter ?_
    simp only [Antitone, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)

/-- Reference measure for the real transition determinant. Weak order
permits tied starts without changing its terminal Lebesgue convention. -/
def reflectedTransitionMeasure (d : Direction) (I : Interval) (N : ℕ) :
    Measure (Fin N → ℝ) :=
  (Measure.pi fun _ : Fin N => volume).restrict {y | d.chamber I y}

/-- Fixed-time content of (40)/(41) used by Propositions 4.4 and 4.6.
Signed integrability and nonnegativity are explicit. The process law is
specified independently by the model and is tested on every Borel set. -/
def HasReflectedDeterminantLaw {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {I : Interval} {C₀ : Coefficients} (d : Direction) (p : LevelTransitions I C₀ N)
    (x : Fin N → ℝ) (P : Process Ω N) (t : ℝ≥0) : Prop :=
  let μ := reflectedTransitionMeasure d I N
  let D := reflectedTransitionDeterminant d p t x
  Integrable D μ ∧ (∀ᵐ y ∂μ, 0 ≤ D y) ∧
    ∀ B : Set (Fin N → ℝ), MeasurableSet B →
      (P.law (P.path t ⁻¹' B)).toReal = ∫ y in B, D y ∂μ

/-- Once the array calculation gives the transition determinant, the
actual reflected law input identifies that signed marginal with the process. -/
theorem hasReflectedEdgeMarginal_of_determinant {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {I : Interval} {C₀ : Coefficients} (d : Direction) (p : LevelTransitions I C₀ N)
    (x : Fin N → ℝ) (P : Process Ω N) (t : ℝ≥0)
    (μ : Measure (ReflectedArray N)) (ρ : ReflectedArray N → ℝ)
    (hlaw : HasReflectedDeterminantLaw d p x P t)
    (harray : ∀ B : Set (Fin N → ℝ), MeasurableSet B →
      Integrable (fun A => ρ A * B.indicator (fun _ => (1 : ℝ)) (reflectedArrayEdge d A)) μ ∧
      (∫ A, ρ A * B.indicator (fun _ => (1 : ℝ)) (reflectedArrayEdge d A) ∂μ) =
        ∫ y in B, reflectedTransitionDeterminant d p t x y ∂reflectedTransitionMeasure d I N) :
    HasReflectedEdgeMarginal μ ρ d P t := by
  intro B hB
  exact ⟨(harray B hB).1, (hlaw.2.2 B hB).trans (harray B hB).2.symm⟩

/-- Equation (43), with the same negative exponent as (42) and the
upper-endpoint oriented primitive. -/
def ReflectedRightAdjacentKernelIdentity {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j < N → ∀ t : ℝ, 0 < t → ∀ x ∈ I.carrier,
    ∀ y ∈ I.carrier,
    levelDensity p j t x y = -Real.exp (-(t * C₀.c N j)) *
      rightIntegral I 1 (levelStartDerivative p (j + 1) 1 t x) y

/-- A centered scalar derivative has the same two oriented primitives
of order one. The separator itself has zero Lebesgue measure. -/
theorem leftIntegral_one_eq_rightIntegral_of_centered (I : Interval)
    (f : ℝ → ℝ) (y : ℝ) (hf : IntegrableOn f I.carrier volume)
    (hcenter : (∫ z in I.carrier, f z) = 0) :
    leftIntegral I 1 f y = rightIntegral I 1 f y := by
  let μ : Measure ℝ := volume.restrict I.carrier
  have hleft : leftIntegral I 1 f y = ∫ z in Iio y, f z ∂μ := by
    unfold leftIntegral
    simp only [one_ne_zero, ite_false]
    rw [← integral_indicator measurableSet_Iio]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : z < y <;> simp [leftIntegralKernel, hz, Set.indicator]
  have hright : rightIntegral I 1 f y = -(∫ z in Ioi y, f z ∂μ) := by
    unfold rightIntegral
    simp only [one_ne_zero, ite_false, Nat.sub_self, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, pow_one, neg_mul]
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_comm (Ioi y) I.carrier]
  change (∫ z, f z ∂μ) = 0 at hcenter
  have hadd : (∫ z in Iio y, f z ∂μ) + (∫ z in Ioi y, f z ∂μ) = 0 := by
    simpa only [compl_Iio, integral_Ici_eq_integral_Ioi, hcenter] using
      (integral_add_compl (μ := μ) (s := Iio y) measurableSet_Iio hf)
  rw [hleft, hright]
  linarith

/-- Equations (42) and (43) are equivalent once taking a starting
derivative through the unit-mass scalar integral is justified. -/
theorem reflectedRightAdjacentKernelIdentity_of_left {I : Interval}
    {C₀ : Coefficients} {N : ℕ} {p : LevelTransitions I C₀ N}
    (hleft : ReflectedAdjacentKernelIdentity p)
    (hcenter : ∀ j : ℕ, 1 ≤ j → j < N → ∀ t : ℝ, 0 < t → ∀ x ∈ I.carrier,
      let f := levelStartDerivative p (j + 1) 1 t x
      IntegrableOn f I.carrier volume ∧ (∫ y in I.carrier, f y) = 0) :
    ReflectedRightAdjacentKernelIdentity p := by
  intro j hj hjN t ht x hx y hy
  obtain ⟨hInt, hzero⟩ := hcenter j hj hjN t ht x hx
  rw [← leftIntegral_one_eq_rightIntegral_of_centered I _ y hInt hzero]
  exact hleft j hj hjN t ht x hx y hy

/-- Differentiate the unit-mass scalar identity using the same exchange
contract as Proposition 4.14. This is the conservation input in (43). -/
theorem centered_startDerivative_of_exchange {I : Interval}
    {C₀ : Coefficients} (p : ScalarTransitions I C₀)
    (hEx : PolynomialDensityDerivativeExchange I C₀ p)
    (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier) :
    let f := fun y => iteratedDeriv 1 (fun u : ℝ => p.density t u y) x
    IntegrableOn f I.carrier volume ∧ (∫ y in I.carrier, f y) = 0 := by
  let T : ℝ≥0 := t.toNNReal
  have hT : (T : ℝ) = t := Real.coe_toNNReal _ ht.le
  have hTpos : 0 < T := by exact_mod_cast hT ▸ ht
  have hmass (u : ℝ) (hu : u ∈ I.carrier) :
      (∫ y in I.carrier, (p.density t u y : ℂ)) = 1 := by
    let : IsProbabilityMeasure (p.transition T (fun _ => u)) := p.transitionProbability T u hu
    simpa only [Polynomial.eval_one, mul_one, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      one_smul, hT] using (p.polynomial_integral_eq_density T hTpos u hu (1 : Polynomial ℂ)).2.symm
  have hnear : (fun u => ∫ y in I.carrier, (p.density t u y : ℂ)) =ᶠ[nhds x] fun _ => 1 := by
    filter_upwards [I.isOpen_carrier.mem_nhds hx] with u hu using hmass u hu
  have hderiv : iteratedDeriv 1 (fun u => ∫ y in I.carrier, (p.density t u y : ℂ)) x = 0 := by
    rw [iteratedDeriv_one, hnear.deriv_eq]
    exact deriv_const x 1
  obtain ⟨hi, he⟩ := hEx (1 : Polynomial ℂ) t ht 1 x hx
  simp only [Polynomial.eval_one, mul_one, hderiv] at hi he
  have hr := hi.re
  change Integrable (fun y => (↑(iteratedDeriv 1 (fun u : ℝ => p.density t u y) x) : ℂ).re)
    (volume.restrict I.carrier) at hr
  rw [integral_complex_ofReal] at he
  refine ⟨?_, Complex.ofReal_eq_zero.mp he⟩
  change Integrable _ (volume.restrict I.carrier)
  simpa only [Complex.ofReal_re] using hr

/-- The hatted adjacent identity can reuse the same scalar derivative
exchange already used for the reflected biorthogonal functions. -/
theorem reflectedRightAdjacentKernelIdentity_of_exchange {I : Interval}
    {C₀ : Coefficients} {N : ℕ} {p : LevelTransitions I C₀ N}
    (hleft : ReflectedAdjacentKernelIdentity p)
    (hEx : ∀ i : Fin N, PolynomialDensityDerivativeExchange I (C₀.atLevel N (i.val + 1)) (p i)) :
    ReflectedRightAdjacentKernelIdentity p := by
  apply reflectedRightAdjacentKernelIdentity_of_left hleft
  intro j hj hjN t ht x hx
  let i : Fin N := ⟨j, hjN⟩
  have hd : levelDensity p (j + 1) = (p i).density := by
    unfold levelDensity
    rw [dite_eq_left (by omega : 0 < j + 1 ∧ j + 1 ≤ N)]
    rfl
  have hf : levelStartDerivative p (j + 1) 1 t x =
      fun y => iteratedDeriv 1 (fun u : ℝ => (p i).density t u y) x := by
    funext y
    simp only [levelStartDerivative, hd]
  rw [hf]
  exact centered_startDerivative_of_exchange (p i) (hEx i) t ht x hx

/-- The terminal scalar rows of the common signed array (45). -/
def reflectedTopRowFunctions {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (t : ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ → ℝ :=
  levelStartDerivative p N (N - (i.val + 1)) t (x i)

/-- The row prefactor in (47), before taking the product of the rows. -/
def reflectedTransitionRowFactor (C₀ : Coefficients) (N k : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (N - k) * Real.exp (-reflectedLevelExponent C₀ N k t)

theorem reflectedTransitionRowFactor_mul_bridge (C₀ : Coefficients) (N k : ℕ) (t : ℝ) :
    reflectedTransitionRowFactor C₀ N k t * reflectedBridgeFactor C₀ N N k t = 1 := by
  rw [reflectedTransitionRowFactor, reflectedBridgeFactor, reflectedLevelExponent,
    mul_mul_mul_comm, ← pow_add, ← two_mul, pow_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  norm_num

/-- Product of the row factors in (47), with the exact coefficient in (45). -/
theorem prod_reflectedTransitionRowFactor (C₀ : Coefficients) (N : ℕ) (t : ℝ) :
    (∏ i : Fin N, reflectedTransitionRowFactor C₀ N (i.val + 1) t) =
      (-1 : ℝ) ^ (N * (N - 1) / 2) *
        Real.exp (-(t * ∑ k ∈ Finset.Ico 1 N, (k : ℝ) * C₀.c N k)) := by
  classical
  have htriangle : (∑ i : Fin N, (N - (i.val + 1))) = N * (N - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => N - (i + 1)), ← Finset.sum_range_id]
    calc
      _ = ∑ i ∈ Finset.range N, (N - 1 - i) := by
        apply Finset.sum_congr rfl
        intro i _
        omega
      _ = _ := Finset.sum_range_reflect (fun i : ℕ => i) N
  have hsum : (∑ i : Fin N, ∑ k ∈ Finset.Ico (i.val + 1) N, C₀.c N k) =
      ∑ k ∈ Finset.Ico 1 N, (k : ℝ) * C₀.c N k := by
    have hone (i : Fin N) : (∑ k ∈ Finset.Ico (i.val + 1) N, C₀.c N k) =
        ∑ k ∈ Finset.Ico 1 N, if i.val < k then C₀.c N k else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_Ico, Finset.mem_filter]
      omega
    simp_rw [hone]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    have hkN := (Finset.mem_Ico.mp hk).2
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then C₀.c N k else 0), ← Finset.sum_filter]
    have hs : (Finset.range N).filter (fun i => i < k) = Finset.range k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  unfold reflectedTransitionRowFactor reflectedLevelExponent
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, htriangle, ← Real.exp_sum]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hsum]

/-- Equation (47) after extracting the scalar factors row by row. All
remaining integrations have scalar top-row functions and column orders
of primitives, as in the signed-array proof of Proposition 4.4. -/
theorem reflectedTransitionDeterminant_up_eq_topPrimitives {I : Interval}
    {C₀ : Coefficients} {N : ℕ} {p : LevelTransitions I C₀ N}
    (hRep : ReflectedPsi62Representation p) (x y : Fin N → ℝ)
    (hx : ∀ i, x i ∈ I.carrier) (hy : ∀ j, y j ∈ I.carrier)
    (t : ℝ) (ht : 0 < t) :
    reflectedTransitionDeterminant .up p t x y =
      (∏ i : Fin N, reflectedTransitionRowFactor C₀ N (i.val + 1) t) *
        (Matrix.of (fun i j : Fin N =>
          leftIntegral I (N - (j.val + 1)) (reflectedTopRowFunctions p t x i) (y j))).det := by
  let A := Matrix.of (fun i j : Fin N =>
    leftIntegral I (N - (j.val + 1)) (reflectedTopRowFunctions p t x i) (y j))
  rw [← Matrix.det_mul_column (fun i : Fin N => reflectedTransitionRowFactor C₀ N (i.val + 1) t) A]
  unfold reflectedTransitionDeterminant
  congr 1
  ext i j
  have hxi : particle x (i.val + 1) = x i := by
    unfold particle
    rw [dite_eq_left (And.intro (by omega : 0 < i.val + 1) (by omega : i.val + 1 ≤ N))]
    congr 1
  have hp : levelDensity p (i.val + 1) = (p i).density := by
    unfold levelDensity
    rw [dite_eq_left (And.intro (by omega : 0 < i.val + 1) (by omega : i.val + 1 ≤ N))]
    congr 1
  have h := hRep x hx t ht (j.val + 1) (i.val + 1)
    (by omega) (by omega) (by omega) (by omega) (y j) (hy j)
  have hord : leftDifferintegral I (j.val + 1) (i.val + 1) ((p i).density t (x i)) (y j) =
      leftDifferintegral I j.val i.val ((p i).density t (x i)) (y j) := by
    simp only [leftDifferintegral, Nat.add_le_add_iff_right, Nat.add_sub_add_right]
  have htop := reflectedBridgeFactor_terminal C₀ N (i.val + 1) (by omega) t
  simp only [reflectedPsi58, reflectedPsi62, hp, hxi, ← htop, hord] at h
  change leftDifferintegral I j.val i.val ((p i).density t (x i)) (y j) =
    reflectedTransitionRowFactor C₀ N (i.val + 1) t * A i j
  change A i j = _ at h
  rw [h, ← mul_assoc, reflectedTransitionRowFactor_mul_bridge, one_mul]

end
end ExactSolIPS
