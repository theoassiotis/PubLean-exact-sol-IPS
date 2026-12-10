module

public import ExactSolIPS.BesselBoundary
public import ExactSolIPS.LeftPrimitiveFubini

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace ExactSolIPS
noncomputable section

private theorem leftIntegral_halfLine_congr_Ioc {f g : ℝ → ℝ} {A : ℝ} {k : ℕ}
    (h : EqOn f g (Ioc 0 A)) {y : ℝ} (hy : y ∈ Ioc 0 A) :
    leftIntegral positiveHalfLine k f y = leftIntegral positiveHalfLine k g y := by
  cases k with
  | zero => simpa only [leftIntegral, ite_true] using h hy
  | succ k =>
    simp only [leftIntegral_halfLine_succ]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    dsimp only
    rw [h (show z ∈ Ioc 0 A from ⟨hz.1,hz.2.le.trans hy.2⟩)]

private theorem leftIntegral_halfLine_one_FTC {f g : ℝ → ℝ} {A y : ℝ}
    (hy : y ∈ Ioc 0 A) (hD : ∀ z ∈ Ioc 0 A, HasDerivAt f (g z) z)
    (hI : IntegrableOn g (Ioc 0 A)) (h0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    leftIntegral positiveHalfLine 1 g y = f y := by
  have hInt : IntervalIntegrable g volume 0 y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1.le).mpr
      (hI.mono_set (Ioc_subset_Ioc_right hy.2))
  have hEnd := (hD y hy).continuousAt.continuousWithinAt (s := Iio y)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hy.1
    (fun z hz => hD z ⟨hz.1,hz.2.le.trans hy.2⟩) hInt h0 hEnd
  rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo, sub_zero] at he
  simpa only [leftIntegral_halfLine_succ 0, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, one_mul] using he

private theorem polynomialWeightIntegrable_indicator_Ioc {f : ℝ → ℝ} {A : ℝ}
    (hI : IntegrableOn f (Ioc 0 A)) :
    PolynomialWeightIntegrable positiveHalfLine ((Ioc 0 A).indicator f) := by
  intro k
  let ρ : Measure ℝ := volume.restrict positiveHalfLine.carrier
  let g := (Ioc 0 A).indicator f
  have hg : Integrable g ρ := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    change Integrable f ((volume.restrict positiveHalfLine.carrier).restrict (Ioc 0 A))
    rw [Measure.restrict_restrict measurableSet_Ioc,
      positiveHalfLine_carrier, inter_eq_left.mpr (fun _ hz => hz.1)]
    exact hI
  apply (hg.norm.const_mul (‖A‖^k)).mono'
    ((continuous_id.pow k).aestronglyMeasurable.mul hg.aestronglyMeasurable)
  apply Eventually.of_forall
  intro z
  change ‖z^k * g z‖ ≤ ‖A‖^k * ‖g z‖
  by_cases hz : z ∈ Ioc 0 A
  · rw [norm_mul, norm_pow]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hAz : ‖z‖ ≤ ‖A‖ := by
      rw [Real.norm_of_nonneg hz.1.le, Real.norm_of_nonneg (hz.1.le.trans hz.2)]
      exact hz.2
    exact pow_le_pow_left₀ (norm_nonneg _) hAz k
  · simp [g, indicator_of_notMem hz]

/-- A chain of positive-side derivatives with zero lower right jets is the
anchored primitive of its highest derivative. Values at zero are immaterial. -/
theorem leftIntegral_halfLine_eq_of_right_derivative_chain {n : ℕ} {A : ℝ}
    (F : ℕ → ℝ → ℝ) (hD : ∀ k < n, ∀ z ∈ Ioc 0 A, HasDerivAt (F k) (F (k+1) z) z)
    (hI : ∀ k ≤ n, IntegrableOn (F k) (Ioc 0 A))
    (h0 : ∀ k < n, Tendsto (F k) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    EqOn (leftIntegral positiveHalfLine n (F n)) (F 0) (Ioc 0 A) := by
  let G := (Ioc 0 A).indicator (F n)
  have hG : PolynomialWeightIntegrable positiveHalfLine G :=
    polynomialWeightIntegrable_indicator_Ioc (hI n le_rfl)
  have hEq : EqOn (F n) G (Ioc 0 A) := fun z hz => (indicator_of_mem hz _).symm
  have hRec (m : ℕ) (hm : m ≤ n) :
      EqOn (leftIntegral positiveHalfLine m G) (F (n-m)) (Ioc 0 A) := by
    induction m with
    | zero =>
      intro y hy
      simpa only [leftIntegral, ite_true, Nat.sub_zero] using (hEq hy).symm
    | succ m ih =>
      intro y hy
      have hyC : y ∈ positiveHalfLine.carrier := positiveHalfLine_carrier ▸ hy.1
      have hIndex : n-(m+1)+1 = n-m := by omega
      rw [hG.leftPrimitiveFubini.composition m y hyC,
        leftIntegral_halfLine_congr_Ioc (ih (by omega)) hy, ← hIndex]
      exact leftIntegral_halfLine_one_FTC hy (hD _ (by omega)) (hI _ (by omega))
        (h0 _ (by omega))
  intro y hy
  rw [leftIntegral_halfLine_congr_Ioc hEq hy]
  simpa only [Nat.sub_self] using hRec n le_rfl hy

/-- The primitive branch of (22) from dominated interior differentiation
and the lower one-sided jets. The highest right jet may be nonzero. -/
theorem besselKernel_eq_viaDiagonal_of_integrated_jets {N : ℕ} (θ : ℝ)
    (q : KilledBesselTransitions (4 - θ - 2 * (N : ℝ))) (x : Fin N → ℝ) (t : ℝ)
    (u v : Fin N × ℝ) (hy : 0 < u.2)
    (hD : ∀ k < v.1.val + 1, ∀ z ∈ Ioc 0 u.2,
      HasDerivAt (iteratedDeriv k (besselHitPotential θ q x t v))
        (iteratedDeriv (k+1) (besselHitPotential θ q x t v) z) z)
    (hI : ∀ k ≤ v.1.val + 1,
      IntegrableOn (iteratedDeriv k (besselHitPotential θ q x t v)) (Ioc 0 u.2))
    (h0 : ∀ k < v.1.val + 1, Tendsto (iteratedDeriv k (besselHitPotential θ q x t v))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    besselKernel θ q x t u v = besselKernelViaDiagonal θ q x t u v := by
  by_cases h : v.1 ≤ u.1
  · exact besselKernel_eq_viaDiagonal_of_level_le θ q x t u v h
  have hl : u.1.val < v.1.val := lt_of_not_ge h
  let n := v.1.val - u.1.val
  let F (k : ℕ) := iteratedDeriv (u.1.val+1+k) (besselHitPotential θ q x t v)
  have hDn (k : ℕ) (hk : k < n) (z : ℝ) (hz : z ∈ Ioc 0 u.2) :
      HasDerivAt (F k) (F (k+1) z) z := by
    have he : u.1.val+1+(k+1) = (u.1.val+1+k)+1 := by omega
    simpa only [F, he] using hD (u.1.val+1+k) (by dsimp [n] at hk; omega) z hz
  have hIn (k : ℕ) (hk : k ≤ n) : IntegrableOn (F k) (Ioc 0 u.2) :=
    hI _ (by dsimp [n] at hk; omega)
  have h0n (k : ℕ) (hk : k < n) : Tendsto (F k) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    h0 _ (by dsimp [n] at hk; omega)
  have he := leftIntegral_halfLine_eq_of_right_derivative_chain F hDn hIn h0n
    (show u.2 ∈ Ioc 0 u.2 from ⟨hy,le_rfl⟩)
  have heIndex : u.1.val+1+n = v.1.val+1 := by dsimp [n]; omega
  simp only [F, Nat.add_zero, heIndex] at he
  unfold besselKernelViaDiagonal
  simp only [besselKernel, freeKernel, lt_self_iff_false, ite_false, zero_add,
    leftDifferintegral, hl.le, ite_true]
  exact congrArg (_ + ·) he.symm

end
end ExactSolIPS
