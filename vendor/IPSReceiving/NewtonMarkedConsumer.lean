import ExactSolIPS.NewtonCorrelation
import MarkedAndreiefConsumer
import MarkedFactorialConsumer
import LabelledChainConsumer

open MeasureTheory
open scoped BigOperators Classical Matrix NNReal

namespace ExactSolIPS

noncomputable section

/-- The source scalar free links use elapsed time between observations.
Index zero is the first positive observation, not process time zero. -/
def observedScalarLink (p : ScalarDensity) (τ : ℕ → ℝ≥0)
    (a b : ℕ) (u v : ℝ) : ℝ :=
  p ((τ (b+1) : ℝ) - (τ (a+1) : ℝ)) u v

/-- The two Newton families (79)/(80), parameterized by the observation index. -/
def observedNewtonQ {N : ℕ} (p : ScalarDensity) (x : Fin N → ℝ) (τ : ℕ → ℝ≥0)
    (a : ℕ) (i : Fin N) (y : ℝ) : ℝ :=
  newtonDividedDifferenceDensity p (τ (a+1)) x i y

def observedNewtonP {N : ℕ} (C : Coefficients) (x : Fin N → ℝ) (τ : ℕ → ℝ≥0)
    (a : ℕ) (i : Fin N) (y : ℝ) : ℝ :=
  realPolynomialFlow C (-(τ (a+1) : ℝ)) (realNewtonTerminalPolynomial x i) y

theorem physicalMarkedChainDensity_eq_labelledNewton {N m : ℕ} (I : Interval)
    (C : Coefficients) (p : ScalarDensity) (x : Fin N → ℝ) (τ : ℕ → ℝ≥0) (hτ₀ : τ 0 = 0)
    (y : Fin (m+1) → Fin N → ℝ) :
    physicalMarkedChainDensity I (observedNewtonQ p x τ 0) (observedNewtonP C x τ m)
        (observedScalarLink p τ) y =
      labelledNewtonArrayDensity I C p τ x y := by
  unfold physicalMarkedChainDensity labelledNewtonArrayDensity physicalNewtonArrayDensity physicalArrayDensity
  by_cases hy : ∀ l i, y l i ∈ I.carrier
  · simp only [ite_eq_left hy, markedChainArrayDensity, newtonFactorizedArrayDensity,
      observedNewtonQ, observedNewtonP, markedLinkDeterminant, observedScalarLink,
      hτ₀, NNReal.coe_zero, sub_zero, Nat.zero_add, scalarTransitionDeterminant]
    have hinit : (Matrix.of (fun i j =>
      newtonDividedDifferenceDensity p (τ 1) x i (y 0 j))) =
        newtonDividedDifferenceRows x (Matrix.of (fun i j => p (τ 1) (x i) (y 0 j))) := by
      ext i j
      exact newtonDividedDifferenceDensity_eq_rows p _ x (y 0) i j
    have hterm : (Matrix.of (fun i j => realPolynomialFlow C (-(τ (m+1) : ℝ))
        (realNewtonTerminalPolynomial x i) (y (Fin.last m) j))).det =
        (Matrix.of (fun i j => realPolynomialFlow C (-(τ (m+1) : ℝ))
          (realNewtonTerminalPolynomial x j) (y (Fin.last m) i))).det := by
      rw [← Matrix.det_transpose]
      rfl
    rw [hinit, hterm]
    rfl
  · simp [hy]

/-- The genuine Newton rows satisfy the scalar marked pairing hypotheses
by the semigroup identities in §5. -/
theorem markedNewtonGram_eq {N m k : ℕ} {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (hMoment : PolynomialDensityAgreement I C p)
    (hCK : ScalarDensityChapmanKolmogorov I p.density) (x : Fin N → ℝ) (hx : strictChamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0)
    (S : Finset (Fin k)) (level : Fin k → Fin (m+1)) (z : Fin k → ℝ)
    (hz : ∀ i ∈ S, z i ∈ I.carrier) :
    let Q := observedNewtonQ p.density x τ
    let P := observedNewtonP C x τ
    let L := observedScalarLink p.density τ
    let μ := markedScalarMeasure I S (fun i => (level i).val) z
    let D := Matrix.diagonal (fun i => if i ∈ S then (1 : ℝ) else 0)
    let U := Matrix.of (fun i a => Q (level a).val i (z a))
    let V := Matrix.of (fun a j => P (level a).val j (z a))
    let W := markedForwardMatrix L level z
    (∀ i j, Integrable (fun y =>
      Q 0 i y * markedBackwardFold I L S (fun a => (level a).val) z m
        (P m j) m y) (μ 0)) ∧
    (Matrix.of fun i j => ∫ y, Q 0 i y * markedBackwardFold I L S
      (fun a => (level a).val) z m (P m j) m y ∂μ 0) =
      1 + (U * D) * ((1 - W * D)⁻¹ * V) := by
  have htime : StrictMono (fun a : ℕ => (τ (a+1) : ℝ)) :=
    fun a b hab => hτ (Nat.add_lt_add_right hab 1)
  have hfirst : 0 < (τ 1 : ℝ) := by
    exact_mod_cast hτ₀ ▸ hτ (by decide : 0 < 1)
  apply markedBackwardGram_eq I _ _ _ S level z hz
  · intro j a ha u hu
    exact density_backward_realPolynomial_propagation p hMoment (realNewtonTerminalPolynomial x j)
      (τ (a+1)) (τ ((a+1)+1)) (htime (Nat.lt_succ_self _)) u hu
  · intro a ha u hu i hi hl
    dsimp only [observedScalarLink]
    have h := hCK ((τ ((a+1)+1) : ℝ) - τ (a+1)) (sub_pos.mpr (htime (Nat.lt_succ_self _)))
      ((τ ((level i).val+1) : ℝ) - τ ((a+1)+1)) (sub_pos.mpr (htime hl)) u hu (z i) (hz i hi)
    rw [show (τ ((a+1)+1) : ℝ) - τ (a+1) +
      ((τ ((level i).val+1) : ℝ) - τ ((a+1)+1)) =
      (τ ((level i).val+1) : ℝ) - τ (a+1) by ring] at h
    exact h
  · intro i j
    simpa only [observedNewtonQ, observedNewtonP, Matrix.one_apply] using
      newton_density_backward_biorthogonality p hMoment (τ 1) hfirst x hx.2.injective hx.1 i j
  · intro i a ha hl
    exact newton_density_forward_propagation p.density hCK (τ 1) (τ ((level a).val+1))
      hfirst (htime hl) x hx.1 i (z a) (hz a ha)

/-- Before applying continuous Andréief, the mixed Lebesgue/Dirac
determinant chains and their scalar pairings must be absolutely integrable.
This input contains no determinant identity or correlation claim. -/
def MarkedNewtonChainIntegrable {I : Interval} {C : Coefficients} {N : ℕ}
    (p : ScalarTransitions I C) (x : Fin N → ℝ) (τ : ℕ → ℝ≥0) (m : ℕ) : Prop :=
  ∀ (k : ℕ) (level : Fin k → Fin (m+1)) (z : Fin k → ℝ),
    (∀ i, z i ∈ I.carrier) → ∀ S : Finset (Fin k),
    InfiniteDyson.AndreiefChainIntegrable (fun i y => (observedNewtonP C x τ m i y : ℂ))
      (markedInitialStep I S (fun i => (level i).val) z (observedNewtonQ p.density x τ 0) ::
        markedPhysicalTail I S (fun i => (level i).val) z (observedScalarLink p.density τ) 0 m)

/-- The Newton marked argument is a theorem of a labelled grid density,
independent of any strict-start SDE realization. -/
theorem hasNewtonGridCorrelations_of_markedIntegrability
    {N m : ℕ} {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (μ : Measure (Fin (m+1) → Fin N → ℝ)) [IsFiniteMeasure μ]
    (x : Fin N → ℝ) (hx : strictChamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0)
    (hρ : Integrable (labelledNewtonArrayDensity (M := m) I C p.density τ x))
    (hLaw : HasLabelledGridDensity μ (labelledNewtonArrayDensity I C p.density τ x))
    (hMoment : PolynomialDensityAgreement I C p)
    (hCK : ScalarDensityChapmanKolmogorov I p.density)
    (hInt : MarkedNewtonChainIntegrable p x τ m) :
    HasGridCorrelations I μ
      (fun u v => (newtonSpaceTimeKernel p x (fun i : Fin (m+1) => τ (i.val+1)) u v : ℂ)) := by
  let ρ := labelledNewtonArrayDensity (M := m) I C p.density τ x
  let H (y : (Fin (m+1) × Fin N) → ℝ) := ρ (fun l i => y (l,i))
  let times (i : Fin (m+1)) := (τ (i.val+1) : ℝ)
  let K := newtonSpaceTimeKernel p x times
  have htimes : StrictMono times := fun a b hab =>
    hτ (Nat.add_lt_add_right (Fin.lt_def.mp hab) 1)
  have hpos (i : Fin (m+1)) : 0 < times i := by
    have hi : τ 0 < τ (i.val + 1) := hτ (Nat.zero_lt_succ _)
    rw [hτ₀] at hi
    exact hi
  apply hasGridCorrelations_of_markedFibres I μ ρ hρ hLaw K
    (measurable_newtonSpaceTimeKernel p x hx.1 times htimes hpos)
  intro k hk level z hz
  let L := observedScalarLink p.density τ
  let Q := observedNewtonQ p.density x τ
  let P := observedNewtonP C x τ
  let U : Matrix (Fin N) (Fin k) ℝ := Matrix.of fun i a => Q (level a).val i (z a)
  let V : Matrix (Fin k) (Fin N) ℝ := Matrix.of fun a j => P (level a).val j (z a)
  let W := markedForwardMatrix L level z
  have hW (i j : Fin k) (hij : ¬ level i < level j) : W i j = 0 := by
    simp [W, markedForwardMatrix, hij]
  have hρeq (y : Fin (m+1) → Fin N → ℝ) :
      physicalMarkedChainDensity I (Q 0) (P m) L y = ρ y :=
    physicalMarkedChainDensity_eq_labelledNewton I C p.density x τ hτ₀ y
  have hPart (S : Finset (Fin k)) :=
    integral_physicalMarkedChainDensity I S level z (fun i _ => hz i) L (Q 0) (P m)
      (hInt k level z hz S)
  simp only [hρeq] at hPart
  have hCollision (y : (Fin (m+1) × Fin N) → ℝ) (l : Fin (m+1)) (i j : Fin N)
      (hij : i ≠ j) (hy : y (l,i) = y (l,j)) : H y = 0 :=
    labelledNewtonArrayDensity_eq_zero_of_collision I C p.density τ x
      (fun l i => y (l,i)) ⟨l, fun h => hij (h hy)⟩
  have hZ (S : Finset (Fin k)) :
      let D := Matrix.diagonal (fun i => if i ∈ S then (1 : ℝ) else 0)
      (∫ y, H y ∂InfiniteDyson.markedProductMeasure InfiniteDyson.markedDysonSlotBase
          (InfiniteDyson.markedDysonSlotMark level z) S) =
        (1 + U * ((1 - D * W)⁻¹ * D) * V).det := by
    let d (i : Fin k) := if i ∈ S then (1 : ℝ) else 0
    let D := Matrix.diagonal d
    have hG := (markedNewtonGram_eq p hMoment hCK x hx τ hτ hτ₀ S level z (fun i _ => hz i)).2
    refine (hPart S).2.trans ?_
    change (Matrix.of fun i j => ∫ y, Q 0 i y * markedBackwardFold I L S
      (fun i => (level i).val) z m (P m j) m y
      ∂markedScalarMeasure I S (fun i => (level i).val) z 0).det =
        (1 + U * ((1 - D * W)⁻¹ * D) * V).det
    exact (congrArg Matrix.det hG).trans (markedBackwardResolvent_det_eq level U V W d hW)
  have hFibre := gridMarkedFibreSum_eq_extended_det level z H U V W hW hCollision
    (hPart Finset.univ).1 hZ
  change InfiniteDyson.gridMarkedFibreSum level H z = _
  rw [hFibre]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.mul_apply, U, V,
    Matrix.of_apply, K, newtonSpaceTimeKernel, hz, and_self, ite_true, Q, P,
    observedNewtonQ, observedNewtonP, times, W, markedForwardMatrix, L, observedScalarLink]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  exact mul_comm _ _

theorem IsNoncolliding.hasNewtonCorrelations_of_markedIntegrability
    {Ω : Type*} [MeasurableSpace Ω] {N m : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {Q₀ : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {X : Process Ω N}
    (hX : IsNoncolliding Q₀ x X) (hx : strictChamber I x)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0)
    (hDet : ∀ (k : ℕ) (z : Fin N → ℝ), strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density (τ (k+1)-τ k) z)
    (hMoment : PolynomialDensityAgreement I C p)
    (hCK : ScalarDensityChapmanKolmogorov I p.density)
    (hInt : MarkedNewtonChainIntegrable p x τ m) :
    HasDeterminantalCorrelations I X (fun i : Fin (m+1) => τ (i.val+1))
      (fun u v => (newtonSpaceTimeKernel p x (fun i => τ (i.val+1)) u v : ℂ)) := by
  let times (i : Fin (m+1)) := τ (i.val+1)
  have hObs : Measurable (fun ω => fun i : Fin (m+1) => X.path (times i) ω) :=
    Measurable.of_eval (fun i => ((X.adapted _).measurable.mono (X.filtration.le _) le_rfl))
  let : IsProbabilityMeasure X.law := X.probabilityLaw
  let : IsProbabilityMeasure (Measure.map (fun ω => fun i => X.path (times i) ω) X.law) :=
    (Measure.isProbabilityMeasure_map_iff hObs.aemeasurable).mpr inferInstance
  have hLaw := hX.hasLabelledNewtonObservationDensity_of_ae_determinant hx τ hτ hτ₀ m hDet
  have hρ := (hX.integrable_integral_labelledNewtonArrayDensity hx τ hτ hτ₀ m hDet).1
  have hGridLaw : HasLabelledGridDensity
      (Measure.map (fun ω => fun i => X.path (times i) ω) X.law)
      (labelledNewtonArrayDensity (M := m) I C p.density τ x) := by
    intro G hG hBound hSym
    rw [integral_map hObs.aemeasurable hG.aestronglyMeasurable]
    exact hLaw G hG hBound hSym
  exact hasDeterminantalCorrelations_of_gridMap I X times _
    (hasNewtonGridCorrelations_of_markedIntegrability _ x hx τ hτ hτ₀ hρ hGridLaw hMoment hCK hInt)

#print axioms physicalMarkedChainDensity_eq_labelledNewton
#print axioms markedNewtonGram_eq
#print axioms IsNoncolliding.hasNewtonCorrelations_of_markedIntegrability

end
end ExactSolIPS
