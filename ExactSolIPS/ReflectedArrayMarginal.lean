module

public import ExactSolIPS.ReflectedArrayDensity
public import ExactSolIPS.ReflectedEdgeLaws

/-!
Upward finite cancellation steps for Proposition 4.4, equation (47), and
Lemma 5.6 of [101] cited there. All measures below are actual scalar/product
measures. Absolute integrability required for signed Fubini is explicit.
-/

@[expose] public section

open MeasureTheory Set Matrix
open scoped BigOperators Topology NNReal

namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- The one-sided column constraints in the auxiliary domain `D′` in (47).
The free coordinates are not presumed ordered. -/
def RightColumnBounds {n : ℕ} (x : Fin (n + 1) → ℝ) (y : Fin (n + 2) → ℝ) : Prop :=
  ∀ j, y j.castSucc < x j

/-- A fixed last column with a moving row of evaluations. -/
def lastColumnBorderDet {n : ℕ} (g : Fin (n + 2) → ℝ → ℝ)
    (c : Fin (n + 2) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  (Matrix.of (fun i j : Fin (n + 2) =>
    Fin.lastCases (motive := fun _ => ℝ) (c i) (fun k => g i (x k)) j)).det

/-- Literal independent-column integration in the one-sided auxiliary domain,
before any ordering or antisymmetry argument. Only the actual lower tails
used by these columns need to be integrable. -/
theorem integral_det_rightColumnBounds {n : ℕ} (x : Fin (n + 1) → ℝ)
    (μ : Measure ℝ) [SigmaFinite μ] (f : Fin (n + 2) → ℝ → ℝ)
    (hf : ∀ i j, IntegrableOn (f i) (Iio (x j)) μ) (B : ℝ) :
    IntegrableOn (fun y : Fin (n + 2) → ℝ => (Matrix.of (fun i j => f i (y j))).det)
      {y | RightColumnBounds x y} (Measure.pi (rightPinnedRowMeasures n μ B)) ∧
    (∫ y in {y : Fin (n + 2) → ℝ | RightColumnBounds x y},
      (Matrix.of (fun i j => f i (y j))).det ∂Measure.pi (rightPinnedRowMeasures n μ B)) =
      lastColumnBorderDet (fun i => lowerTailIntegral μ (f i)) (fun i => f i B) x := by
  let s : Fin (n + 2) → Set ℝ :=
    Fin.lastCases (Set.univ : Set ℝ) (fun j : Fin (n + 1) => Iio (x j))
  have hset : {y : Fin (n + 2) → ℝ | RightColumnBounds x y} = Set.univ.pi s := by
    ext y
    simp only [mem_ofPred_eq, mem_univ_pi, RightColumnBounds]
    constructor
    · intro h j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [s, Fin.lastCases_last, mem_univ]
      · simpa only [s, Fin.lastCases_castSucc, mem_Iio] using h k
    · intro h j
      simpa only [s, Fin.lastCases_castSucc, mem_Iio] using h j.castSucc
  have hmeasure : (Measure.pi (rightPinnedRowMeasures n μ B)).restrict {y | RightColumnBounds x y} =
      Measure.pi (fun j => (rightPinnedRowMeasures n μ B j).restrict (s j)) := by
    rw [hset, Measure.restrict_pi_pi]
  have hp : ∀ i j, Integrable (f i) ((rightPinnedRowMeasures n μ B j).restrict (s j)) := by
    intro i j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [rightPinnedRowMeasures, s, Fin.lastCases_last, Measure.restrict_univ] using
        (integrable_dirac (by simp) : Integrable (f i) (Measure.dirac B))
    · simpa only [rightPinnedRowMeasures, s, Fin.lastCases_castSucc] using! hf i k
  have he : ∀ i j, (∫ u, f i u ∂(rightPinnedRowMeasures n μ B j).restrict (s j)) =
      Fin.lastCases (motive := fun _ => ℝ) (f i B)
        (fun k : Fin (n + 1) => lowerTailIntegral μ (f i) (x k)) j := by
    intro i j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [rightPinnedRowMeasures, s, Fin.lastCases_last, Measure.restrict_univ, integral_dirac]
    · simp only [rightPinnedRowMeasures, s, Fin.lastCases_castSucc, lowerTailIntegral]
  constructor
  · change Integrable _ ((Measure.pi _).restrict _)
    rw [hmeasure]
    exact integrable_coordinate_columns_det _ (fun i _ u => f i u) hp
  · rw [hmeasure, integral_coordinate_columns_det _ (fun i _ u => f i u) hp]
    simp_rw [he]
    rfl

/-- The true interlacing step needs only the same local lower tails as the
one-sided step. This remains applicable to iterated primitives, which need
not be integrable on the whole scalar state interval. -/
theorem integral_det_interlacing_rightEdge_of_tailBounds {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : Monotone x) (μ : Measure ℝ) [SigmaFinite μ]
    (f : Fin (n + 2) → ℝ → ℝ) (hf : ∀ i j, IntegrableOn (f i) (Iio (x j)) μ) (B : ℝ) :
    IntegrableOn (fun y : Fin (n + 2) → ℝ => (Matrix.of (fun i j => f i (y j))).det)
      {y | TwoRowInterlaces x y} (Measure.pi (rightPinnedRowMeasures n μ B)) ∧
    (∫ y in {y : Fin (n + 2) → ℝ | TwoRowInterlaces x y},
      (Matrix.of (fun i j => f i (y j))).det ∂Measure.pi (rightPinnedRowMeasures n μ B)) =
      if x (Fin.last n) ≤ B then
        lastColumnBorderDet (fun i => lowerTailIntegral μ (f i)) (fun i => f i B) x else 0 := by
  have hgap (i : Fin (n + 2)) (j : Fin (n + 1)) :
      IntegrableOn (f i) (rightInterlacingGaps x j) μ := by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact hf i 0
    · exact (hf i k.succ).mono_set (fun u hu => hu.2)
  have hp : ∀ i j, IntegrableOn (f i) (rightInterlacingCoordinates x j)
      (rightPinnedRowMeasures n μ B j) := by
    intro i j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [rightPinnedRowMeasures, Fin.lastCases_last] using!
        (integrable_dirac (by simp) : Integrable (f i) (Measure.dirac B)).integrableOn
    · simpa only [rightPinnedRowMeasures, Fin.lastCases_castSucc,
        rightInterlacingCoordinates] using! hgap i k
  have h := integral_det_interlacing_fibre x (rightPinnedRowMeasures n μ B) f hp
  refine ⟨h.1, h.2.trans ?_⟩
  have hc (i : Fin (n + 2)) (j : Fin (n + 2)) :
      (∫ u in rightInterlacingCoordinates x j, f i u ∂rightPinnedRowMeasures n μ B j) =
        Fin.lastCases (motive := fun _ => ℝ) (if x (Fin.last n) ≤ B then f i B else 0)
          (fun k : Fin (n + 1) => Fin.cases (lowerTailIntegral μ (f i) (x 0))
            (fun l : Fin n => lowerTailIntegral μ (f i) (x l.succ) -
              lowerTailIntegral μ (f i) (x l.castSucc)) k) j := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [rightInterlacingCoordinates, rightPinnedRowMeasures, Fin.lastCases_last,
        setIntegral_dirac, mem_Ici]
    · simp only [rightInterlacingCoordinates, rightPinnedRowMeasures, Fin.lastCases_castSucc]
      refine Fin.cases ?_ (fun l => ?_) k
      · rfl
      · simp only [rightInterlacingGaps, Fin.cases_succ]
        have hs : Iio (x l.succ) \ Iio (x l.castSucc) = Ico (x l.castSucc) (x l.succ) := by
          ext u
          simp only [mem_sdiff, mem_Iio, mem_Ico, not_lt]
          tauto
        rw [← hs]
        exact setIntegral_sdiff measurableSet_Iio (hf i l.succ)
          (fun u hu => hu.trans_le (hx Fin.castSucc_lt_succ.le))
  simp_rw [hc]
  rw [det_right_gap_differences (fun i k => lowerTailIntegral μ (f i) (x k))
    (fun i => if x (Fin.last n) ≤ B then f i B else 0)]
  by_cases hB : x (Fin.last n) ≤ B
  · simp only [ite_eq_left hB, lastColumnBorderDet]
  · simp only [ite_eq_right hB]
    apply Matrix.det_eq_zero_of_column_eq_zero (Fin.last (n + 1))
    intro i
    simp

/-- The weak inequalities printed in the auxiliary domain (47). -/
def RightColumnBoundsWeak {n : ℕ} (x : Fin (n + 1) → ℝ) (y : Fin (n + 2) → ℝ) : Prop :=
  ∀ j, y j.castSucc ≤ x j

theorem rightColumnBounds_ae_eq_weak {n : ℕ} (x : Fin (n + 1) → ℝ)
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ] (B : ℝ) :
    {y | RightColumnBounds x y} =ᵐ[Measure.pi (rightPinnedRowMeasures n μ B)]
      {y | RightColumnBoundsWeak x y} := by
  have hne : ∀ᵐ y ∂Measure.pi (rightPinnedRowMeasures n μ B),
      ∀ j : Fin (n + 1), y j.castSucc ≠ x j := by
    rw [ae_all_iff]
    intro j
    have : NullSingletonClass (rightPinnedRowMeasures n μ B j.castSucc) := by
      simpa only [rightPinnedRowMeasures, Fin.lastCases_castSucc] using
        inferInstanceAs (NullSingletonClass μ)
    exact Measure.ae_eval_ne (rightPinnedRowMeasures n μ B) j.castSucc (x j)
  filter_upwards [hne] with y hy
  apply propext
  change (∀ j, y j.castSucc < x j) ↔ ∀ j, y j.castSucc ≤ x j
  constructor
  · exact fun h j => (h j).le
  · exact fun h j => lt_of_le_of_ne (h j) (hy j)

theorem integral_det_rightColumnBounds_weak {n : ℕ} (x : Fin (n + 1) → ℝ)
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ] (f : Fin (n + 2) → ℝ → ℝ)
    (hf : ∀ i j, IntegrableOn (f i) (Iio (x j)) μ) (B : ℝ) :
    IntegrableOn (fun y : Fin (n + 2) → ℝ => (Matrix.of (fun i j => f i (y j))).det)
      {y | RightColumnBoundsWeak x y} (Measure.pi (rightPinnedRowMeasures n μ B)) ∧
    (∫ y in {y : Fin (n + 2) → ℝ | RightColumnBoundsWeak x y},
      (Matrix.of (fun i j => f i (y j))).det ∂Measure.pi (rightPinnedRowMeasures n μ B)) =
      lastColumnBorderDet (fun i => lowerTailIntegral μ (f i)) (fun i => f i B) x := by
  have h := integral_det_rightColumnBounds x μ f hf B
  have hm := Measure.restrict_congr_set (rightColumnBounds_ae_eq_weak x μ B)
  simpa only [IntegrableOn, hm] using h

/-- Last-column expansion closes the class of determinants under a row-peeling
step: every cofactor is a square determinant of the shorter row. -/
theorem lastColumnBorderDet_expansion {n : ℕ} (g : Fin (n + 2) → ℝ → ℝ)
    (c : Fin (n + 2) → ℝ) (x : Fin (n + 1) → ℝ) :
    lastColumnBorderDet g c x = ∑ r : Fin (n + 2),
      (-1 : ℝ) ^ (r.val + (n + 1)) * c r *
        (Matrix.of (fun i j : Fin (n + 1) => g (r.succAbove i) (x j))).det := by
  rw [lastColumnBorderDet, Matrix.det_succ_column _ (Fin.last (n + 1))]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.of_apply, Fin.lastCases_last, Fin.val_last, Matrix.submatrix,
    Fin.succAbove_last, Fin.lastCases_castSucc]

/-- The upward primitive determinant is alternating in the whole predecessor
row, including values for which that row is not ordered. -/
theorem lastColumnBorderDet_permute {n : ℕ} (g : Fin (n + 2) → ℝ → ℝ)
    (c : Fin (n + 2) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ℝ) :
    lastColumnBorderDet g c (fun j => x (σ j)) =
      (((Equiv.Perm.sign σ : ℤ) : ℝ)) * lastColumnBorderDet g c x := by
  simp_rw [lastColumnBorderDet_expansion]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hp := Matrix.det_permute' σ (Matrix.of (fun i j : Fin (n + 1) => g (r.succAbove i) (x j)))
  have hm : (Matrix.of (fun i j : Fin (n + 1) => g (r.succAbove i) (x (σ j)))) =
      (Matrix.of (fun i j : Fin (n + 1) => g (r.succAbove i) (x j))).submatrix id σ := rfl
  rw [hm, hp]
  ring

/-- Finite last-column expansion under an actual signed prefix integral.
Integrability of the finitely many shorter-row cofactor tests suffices. -/
theorem integral_density_lastColumnBorderDet
    {H : Type*} [MeasurableSpace H] {n : ℕ} (ν : Measure H) (ρ : H → ℝ)
    (X : H → Fin (n + 1) → ℝ) (g : Fin (n + 2) → ℝ → ℝ) (c : Fin (n + 2) → ℝ)
    (hInt : ∀ r : Fin (n + 2), Integrable (fun h => ρ h *
      (Matrix.of (fun i j : Fin (n + 1) => g (r.succAbove i) (X h j))).det) ν) :
    Integrable (fun h => ρ h * lastColumnBorderDet g c (X h)) ν ∧
    (∫ h, ρ h * lastColumnBorderDet g c (X h) ∂ν) =
      ∑ r : Fin (n + 2), (-1 : ℝ) ^ (r.val + (n + 1)) * c r *
        ∫ h, ρ h * (Matrix.of (fun i j : Fin (n + 1) => g (r.succAbove i) (X h j))).det ∂ν := by
  have he : (fun h => ρ h * lastColumnBorderDet g c (X h)) =
      fun h => ∑ r : Fin (n + 2), (-1 : ℝ) ^ (r.val + (n + 1)) * c r *
        (ρ h * (Matrix.of (fun i j : Fin (n + 1) => g (r.succAbove i) (X h j))).det) := by
    funext h
    rw [lastColumnBorderDet_expansion, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  constructor
  · rw [he]
    exact integrable_finsetSum _ (fun r _ => (hInt r).const_mul _)
  · rw [he, integral_finsetSum _ (fun r _ => (hInt r).const_mul _)]
    simp only [integral_const_mul]

/-- The lower-dimensional induction hypotheses lift through the finite fixed
column expansion. The two signed prefixes may live on different history spaces. -/
theorem integral_lastColumnBorderDet_eq_of_cofactors
    {H G : Type*} [MeasurableSpace H] [MeasurableSpace G] {n : ℕ}
    (ν : Measure H) (η : Measure G) (ρ : H → ℝ) (τ : G → ℝ)
    (X : H → Fin (n + 1) → ℝ) (Y : G → Fin (n + 1) → ℝ)
    (g : Fin (n + 2) → ℝ → ℝ) (c : Fin (n + 2) → ℝ)
    (hν : ∀ r : Fin (n + 2), Integrable (fun h => ρ h *
      (Matrix.of (fun i j : Fin (n + 1) => g (r.succAbove i) (X h j))).det) ν)
    (hη : ∀ r : Fin (n + 2), Integrable (fun h => τ h *
      (Matrix.of (fun i j : Fin (n + 1) => g (r.succAbove i) (Y h j))).det) η)
    (hEq : ∀ r : Fin (n + 2),
      (∫ h, ρ h * (Matrix.of (fun i j : Fin (n + 1) => g (r.succAbove i) (X h j))).det ∂ν) =
      ∫ h, τ h * (Matrix.of (fun i j : Fin (n + 1) => g (r.succAbove i) (Y h j))).det ∂η) :
    (∫ h, ρ h * lastColumnBorderDet g c (X h) ∂ν) =
      ∫ h, τ h * lastColumnBorderDet g c (Y h) ∂η := by
  rw [(integral_density_lastColumnBorderDet ν ρ X g c hν).2,
    (integral_density_lastColumnBorderDet η τ Y g c hη).2]
  simp_rw [hEq]

def rightAuxiliaryStep {n : ℕ} (x : Fin (n + 1) → ℝ)
    (f : Fin (n + 2) → ℝ → ℝ) (y : Fin (n + 2) → ℝ) : ℝ :=
  if RightColumnBoundsWeak x y then (Matrix.of (fun i j => f i (y j))).det else 0

def rightInterlacingStep {n : ℕ} (x : Fin (n + 1) → ℝ)
    (f : Fin (n + 2) → ℝ → ℝ) (y : Fin (n + 2) → ℝ) : ℝ :=
  if TwoRowInterlaces x y then (Matrix.of (fun i j => f i (y j))).det else 0

theorem measurableSet_rightColumnBoundsWeak {n : ℕ} (x : Fin (n + 1) → ℝ) :
    MeasurableSet {y : Fin (n + 2) → ℝ | RightColumnBoundsWeak x y} := by
  change MeasurableSet {y : Fin (n + 2) → ℝ | ∀ j, y j.castSucc ≤ x j}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun j => measurableSet_le (measurable_pi_apply j.castSucc)
    (measurable_const : Measurable (fun _ : Fin (n + 2) → ℝ => x j)))

theorem integral_rightAuxiliaryStep {n : ℕ} (x : Fin (n + 1) → ℝ)
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ] (f : Fin (n + 2) → ℝ → ℝ)
    (hf : ∀ i j, IntegrableOn (f i) (Iio (x j)) μ) (B : ℝ) :
    (∫ y, rightAuxiliaryStep x f y ∂Measure.pi (rightPinnedRowMeasures n μ B)) =
      lastColumnBorderDet (fun i => lowerTailIntegral μ (f i)) (fun i => f i B) x := by
  change (∫ y, {z | RightColumnBoundsWeak x z}.indicator
    (fun y => (Matrix.of (fun i j => f i (y j))).det) y ∂Measure.pi (rightPinnedRowMeasures n μ B)) = _
  rw [integral_indicator (measurableSet_rightColumnBoundsWeak x)]
  exact (integral_det_rightColumnBounds_weak x μ f hf B).2

theorem integral_rightInterlacingStep {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : Monotone x)
    (μ : Measure ℝ) [SigmaFinite μ] (f : Fin (n + 2) → ℝ → ℝ)
    (hf : ∀ i j, IntegrableOn (f i) (Iio (x j)) μ) (B : ℝ) :
    (∫ y, rightInterlacingStep x f y ∂Measure.pi (rightPinnedRowMeasures n μ B)) =
      if x (Fin.last n) ≤ B then
        lastColumnBorderDet (fun i => lowerTailIntegral μ (f i)) (fun i => f i B) x else 0 := by
  change (∫ y, {z | TwoRowInterlaces x z}.indicator
    (fun y => (Matrix.of (fun i j => f i (y j))).det) y ∂Measure.pi (rightPinnedRowMeasures n μ B)) = _
  rw [integral_indicator (measurableSet_twoRowInterlacing_fibre x)]
  exact (integral_det_interlacing_rightEdge_of_tailBounds x hx μ f hf B).2

/-- The upward signed-Fubini cancellation step. Lower-dimensional cofactor
identities are exactly the induction hypotheses. The new top row is integrated
over the one-sided auxiliary domain on the left and over the actual half-open
interlacing domain on the right. Ordering and the consecutive edge inequality
are only needed on the support of the true lower-prefix signed density.

Every analytic dependency is displayed: scalar tail integrability, finitely
many lower-prefix cofactor tests, and the two actual joint L¹ hypotheses for
signed Fubini. No same-rank marginal identity is assumed. -/
theorem right_upward_marginal_step
    {H G : Type*} [MeasurableSpace H] [MeasurableSpace G] {n : ℕ}
    (ν : Measure H) (η : Measure G) [SigmaFinite ν] [SigmaFinite η]
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (ρ : H → ℝ) (τ : G → ℝ)
    (X : H → Fin (n + 1) → ℝ) (Y : G → Fin (n + 1) → ℝ)
    (f : Fin (n + 2) → ℝ → ℝ) (B : ℝ)
    (hTailν : ∀ h i j, IntegrableOn (f i) (Iio (X h j)) μ)
    (hTailη : ∀ h i j, IntegrableOn (f i) (Iio (Y h j)) μ)
    (hOrderη : ∀ᵐ h ∂η, τ h ≠ 0 → Monotone (Y h) ∧ Y h (Fin.last n) ≤ B)
    (hCofν : ∀ r : Fin (n + 2), Integrable (fun h => ρ h *
      (Matrix.of (fun i j : Fin (n + 1) =>
        lowerTailIntegral μ (f (r.succAbove i)) (X h j))).det) ν)
    (hCofη : ∀ r : Fin (n + 2), Integrable (fun h => τ h *
      (Matrix.of (fun i j : Fin (n + 1) =>
        lowerTailIntegral μ (f (r.succAbove i)) (Y h j))).det) η)
    (hCofEq : ∀ r : Fin (n + 2),
      (∫ h, ρ h * (Matrix.of (fun i j : Fin (n + 1) =>
        lowerTailIntegral μ (f (r.succAbove i)) (X h j))).det ∂ν) =
      ∫ h, τ h * (Matrix.of (fun i j : Fin (n + 1) =>
        lowerTailIntegral μ (f (r.succAbove i)) (Y h j))).det ∂η)
    (hJointν : Integrable (fun z : H × (Fin (n + 2) → ℝ) =>
      ρ z.1 * rightAuxiliaryStep (X z.1) f z.2)
      (ν.prod (Measure.pi (rightPinnedRowMeasures n μ B))))
    (hJointη : Integrable (fun z : G × (Fin (n + 2) → ℝ) =>
      τ z.1 * rightInterlacingStep (Y z.1) f z.2)
      (η.prod (Measure.pi (rightPinnedRowMeasures n μ B)))) :
    (∫ z : H × (Fin (n + 2) → ℝ), ρ z.1 * rightAuxiliaryStep (X z.1) f z.2
      ∂ν.prod (Measure.pi (rightPinnedRowMeasures n μ B))) =
    ∫ z : G × (Fin (n + 2) → ℝ), τ z.1 * rightInterlacingStep (Y z.1) f z.2
      ∂η.prod (Measure.pi (rightPinnedRowMeasures n μ B)) := by
  rw [integral_prod _ hJointν, integral_prod _ hJointη]
  have hleft (h : H) :
      (∫ y, ρ h * rightAuxiliaryStep (X h) f y ∂Measure.pi (rightPinnedRowMeasures n μ B)) =
        ρ h * lastColumnBorderDet (fun i => lowerTailIntegral μ (f i)) (fun i => f i B) (X h) := by
    rw [integral_const_mul, integral_rightAuxiliaryStep (X h) μ f (hTailν h) B]
  simp_rw [hleft]
  rw [integral_lastColumnBorderDet_eq_of_cofactors ν η ρ τ X Y
    (fun i => lowerTailIntegral μ (f i)) (fun i => f i B) hCofν hCofη hCofEq]
  apply integral_congr_ae
  filter_upwards [hOrderη] with h hh
  rw [integral_const_mul]
  by_cases hτ : τ h = 0
  · simp only [hτ, zero_mul]
  · have ho := hh hτ
    rw [integral_rightInterlacingStep (Y h) ho.1 μ f (hTailη h) B, ite_eq_left ho.2]

/-- Growing physical rows, before flattening the triangular coordinates.
Each recursive product factor is an actual row, rather than a formal fold. -/
def RightArrayHistory : ℕ → Type
  | 0 => Unit
  | m + 1 => RightArrayHistory m × (Fin (m + 1) → ℝ)

instance rightArrayHistoryMeasurableSpace : (m : ℕ) → MeasurableSpace (RightArrayHistory m)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | m + 1 => MeasurableSpace.prod (rightArrayHistoryMeasurableSpace m) inferInstance

def rightGrowingRowMeasure (μ : Measure ℝ) (B : ℝ) (m : ℕ) : Measure (Fin (m + 1) → ℝ) :=
  Measure.pi (Fin.lastCases (Measure.dirac B) (fun _ : Fin m => μ))

instance sigmaFinite_rightGrowingRowMeasure (μ : Measure ℝ) [SigmaFinite μ] (B : ℝ) (m : ℕ) :
    SigmaFinite (rightGrowingRowMeasure μ B m) := by
  have : ∀ j : Fin (m + 1), SigmaFinite
      (Fin.lastCases (motive := fun _ => Measure ℝ) (Measure.dirac B) (fun _ : Fin m => μ) j) := by
    intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [Fin.lastCases_last] using inferInstanceAs (SigmaFinite (Measure.dirac B))
    · simpa only [Fin.lastCases_castSucc] using inferInstanceAs (SigmaFinite μ)
  unfold rightGrowingRowMeasure
  infer_instance

def rightArrayHistoryMeasure (μ : Measure ℝ) (edges : ℕ → ℝ) :
    (m : ℕ) → Measure (RightArrayHistory m)
  | 0 => Measure.dirac ()
  | m + 1 => (rightArrayHistoryMeasure μ edges m).prod (rightGrowingRowMeasure μ (edges m) m)

instance sigmaFinite_rightArrayHistoryMeasure (μ : Measure ℝ) [SigmaFinite μ]
    (edges : ℕ → ℝ) (m : ℕ) : SigmaFinite (rightArrayHistoryMeasure μ edges m) := by
  induction m with
  | zero => change SigmaFinite (Measure.dirac () : Measure Unit); infer_instance
  | succ m ih =>
    let := ih
    change SigmaFinite ((rightArrayHistoryMeasure μ edges m).prod (rightGrowingRowMeasure μ (edges m) m))
    infer_instance

def rightArrayHistoryTop : (m : ℕ) → RightArrayHistory m → Fin m → ℝ
  | 0 => fun _ i => Fin.elim0 i
  | _m + 1 => fun h => h.2

def rightAuxiliaryHistoryDensity : (m : ℕ) → RightArrayHistory m → ℝ
  | 0 => fun _ => 1
  | 1 => fun _ => 1
  | m + 2 => fun h => rightAuxiliaryHistoryDensity (m + 1) h.1 *
      (if RightColumnBoundsWeak h.1.2 h.2 then 1 else 0)

def rightInterlacingHistoryDensity : (m : ℕ) → RightArrayHistory m → ℝ
  | 0 => fun _ => 1
  | 1 => fun _ => 1
  | m + 2 => fun h => rightInterlacingHistoryDensity (m + 1) h.1 *
      (if TwoRowInterlaces h.1.2 h.2 then 1 else 0)

def rightAuxiliaryHistoryTest (m : ℕ) (f : Fin m → ℝ → ℝ) (h : RightArrayHistory m) : ℝ :=
  rightAuxiliaryHistoryDensity m h *
    (Matrix.of (fun i j : Fin m => f i (rightArrayHistoryTop m h j))).det

def rightInterlacingHistoryTest (m : ℕ) (f : Fin m → ℝ → ℝ) (h : RightArrayHistory m) : ℝ :=
  rightInterlacingHistoryDensity m h *
    (Matrix.of (fun i j : Fin m => f i (rightArrayHistoryTop m h j))).det

theorem rightArrayHistoryMeasure_succ_succ (μ : Measure ℝ) (edges : ℕ → ℝ) (n : ℕ) :
    rightArrayHistoryMeasure μ edges (n + 2) =
      (rightArrayHistoryMeasure μ edges (n + 1)).prod
        (Measure.pi (rightPinnedRowMeasures n μ (edges (n + 1)))) := rfl

theorem rightAuxiliaryHistoryTest_succ_succ (n : ℕ) (f : Fin (n + 2) → ℝ → ℝ) :
    rightAuxiliaryHistoryTest (n + 2) f =
      fun z : RightArrayHistory (n + 1) × (Fin (n + 2) → ℝ) =>
        rightAuxiliaryHistoryDensity (n + 1) z.1 *
          rightAuxiliaryStep (rightArrayHistoryTop (n + 1) z.1) f z.2 := by
  funext z
  dsimp only [rightAuxiliaryHistoryTest, rightAuxiliaryHistoryDensity, rightArrayHistoryTop,
    rightAuxiliaryStep]
  split_ifs <;> ring

theorem rightInterlacingHistoryTest_succ_succ (n : ℕ) (f : Fin (n + 2) → ℝ → ℝ) :
    rightInterlacingHistoryTest (n + 2) f =
      fun z : RightArrayHistory (n + 1) × (Fin (n + 2) → ℝ) =>
        rightInterlacingHistoryDensity (n + 1) z.1 *
          rightInterlacingStep (rightArrayHistoryTop (n + 1) z.1) f z.2 := by
  funext z
  dsimp only [rightInterlacingHistoryTest, rightInterlacingHistoryDensity, rightArrayHistoryTop,
    rightInterlacingStep]
  split_ifs <;> ring

theorem rightInterlacingHistoryDensity_top_monotone (m : ℕ) (h : RightArrayHistory m)
    (hρ : rightInterlacingHistoryDensity m h ≠ 0) : Monotone (rightArrayHistoryTop m h) := by
  cases m with
  | zero => intro i; exact Fin.elim0 i
  | succ m =>
    cases m with
    | zero =>
      intro i j _
      have hij : i = j := by
        apply Fin.ext
        have hi := i.isLt
        have hj := j.isLt
        change i.val < 1 at hi
        change j.val < 1 at hj
        omega
      rw [hij]
    | succ n =>
      have hi : TwoRowInterlaces h.1.2 h.2 := by
        by_contra hh
        apply hρ
        simp only [rightInterlacingHistoryDensity, ite_eq_right hh, mul_zero]
      exact hi.strictMono_right.monotone

theorem rightArrayHistoryTop_last_ae (μ : Measure ℝ) [SigmaFinite μ]
    (edges : ℕ → ℝ) (m : ℕ) :
    ∀ᵐ h ∂rightArrayHistoryMeasure μ edges (m + 1),
      rightArrayHistoryTop (m + 1) h (Fin.last m) = edges m := by
  have : ∀ j : Fin (m + 1), SigmaFinite
      (Fin.lastCases (motive := fun _ => Measure ℝ) (Measure.dirac (edges m)) (fun _ : Fin m => μ) j) := by
    intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [Fin.lastCases_last] using inferInstanceAs (SigmaFinite (Measure.dirac (edges m)))
    · simpa only [Fin.lastCases_castSucc] using inferInstanceAs (SigmaFinite μ)
  have hrow : ∀ᵐ y ∂rightGrowingRowMeasure μ (edges m) m, y (Fin.last m) = edges m := by
    have hd : ∀ᵐ u : ℝ ∂Measure.dirac (edges m), u = edges m := ae_eq_dirac (fun u : ℝ => u)
    have he := Measure.tendsto_eval_ae_ae
      (μ := Fin.lastCases (motive := fun _ => Measure ℝ) (Measure.dirac (edges m)) (fun _ : Fin m => μ))
      (i := Fin.last m)
    have hd' : ∀ᵐ u ∂Fin.lastCases (motive := fun _ => Measure ℝ)
        (Measure.dirac (edges m)) (fun _ : Fin m => μ) (Fin.last m), u = edges m := by
      simpa only [Fin.lastCases_last] using hd
    exact he.eventually hd'
  exact (Measure.quasiMeasurePreserving_snd
    (μ := rightArrayHistoryMeasure μ edges m) (ν := rightGrowingRowMeasure μ (edges m) m)).ae hrow

def iteratedLowerTail (μ : Measure ℝ) (d : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (fun g : ℝ → ℝ => lowerTailIntegral μ g)^[d] f

theorem iteratedLowerTail_succ (μ : Measure ℝ) (d : ℕ) (f : ℝ → ℝ) :
    iteratedLowerTail μ (d + 1) f = lowerTailIntegral μ (iteratedLowerTail μ d f) :=
  Function.iterate_succ_apply' _ d f

/-- Exactly the stagewise analytic hypotheses for the upward recursion.
The fields assert only absolute integrability, never an array-integral
equality or a marginal-law conclusion. -/
structure RightHistoryIntegrability (μ : Measure ℝ) (edges : ℕ → ℝ) {N : ℕ}
    (f : Fin N → ℝ → ℝ) : Prop where
  tails : ∀ d ≤ N, ∀ i : Fin N, ∀ b : ℝ, IntegrableOn (iteratedLowerTail μ d (f i)) (Iio b) μ
  stages : ∀ m d : ℕ, m + d = N → ∀ e : Fin m ↪ Fin N,
    Integrable (rightAuxiliaryHistoryTest m (fun i => iteratedLowerTail μ d (f (e i))))
      (rightArrayHistoryMeasure μ edges m) ∧
    Integrable (rightInterlacingHistoryTest m (fun i => iteratedLowerTail μ d (f (e i))))
      (rightArrayHistoryMeasure μ edges m)

/-- All-level upward cancellation, simultaneously for every cofactor obtained
by deleting source rows and taking further primitives. This strengthens the
induction hypothesis without assuming any equality in its analytic package. -/
theorem right_history_cancellation_cofactors
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (edges : ℕ → ℝ) {N : ℕ} (f : Fin N → ℝ → ℝ)
    (hEdges : MonotoneOn edges (Iio N)) (hInt : RightHistoryIntegrability μ edges f) :
    ∀ m d : ℕ, m + d = N → ∀ e : Fin m ↪ Fin N,
      (∫ h, rightAuxiliaryHistoryTest m (fun i => iteratedLowerTail μ d (f (e i))) h
        ∂rightArrayHistoryMeasure μ edges m) =
      ∫ h, rightInterlacingHistoryTest m (fun i => iteratedLowerTail μ d (f (e i))) h
        ∂rightArrayHistoryMeasure μ edges m := by
  intro m
  induction m with
  | zero => intro d hsum e; rfl
  | succ m ih =>
    intro d hsum e
    cases m with
    | zero => rfl
    | succ n =>
      let F : Fin (n + 2) → ℝ → ℝ := fun i => iteratedLowerTail μ d (f (e i))
      let ν := rightArrayHistoryMeasure μ edges (n + 1)
      let X := rightArrayHistoryTop (n + 1)
      let ρ := rightAuxiliaryHistoryDensity (n + 1)
      let τ := rightInterlacingHistoryDensity (n + 1)
      have hFunction (r : Fin (n + 2)) :
          (fun i : Fin (n + 1) => lowerTailIntegral μ (F (r.succAbove i))) =
          (fun i : Fin (n + 1) => iteratedLowerTail μ (d + 1)
            (f (((Fin.succAboveEmb r).trans e) i))) := by
        funext i
        rw [iteratedLowerTail_succ]
        rfl
      have hCofν (r : Fin (n + 2)) : Integrable (fun h => ρ h *
          (Matrix.of (fun i j : Fin (n + 1) =>
            lowerTailIntegral μ (F (r.succAbove i)) (X h j))).det) ν := by
        change Integrable (rightAuxiliaryHistoryTest (n + 1)
          (fun i => lowerTailIntegral μ (F (r.succAbove i)))) ν
        rw [hFunction]
        exact (hInt.stages (n + 1) (d + 1) (by omega) ((Fin.succAboveEmb r).trans e)).1
      have hCofη (r : Fin (n + 2)) : Integrable (fun h => τ h *
          (Matrix.of (fun i j : Fin (n + 1) =>
            lowerTailIntegral μ (F (r.succAbove i)) (X h j))).det) ν := by
        change Integrable (rightInterlacingHistoryTest (n + 1)
          (fun i => lowerTailIntegral μ (F (r.succAbove i)))) ν
        rw [hFunction]
        exact (hInt.stages (n + 1) (d + 1) (by omega) ((Fin.succAboveEmb r).trans e)).2
      have hCofEq (r : Fin (n + 2)) :
          (∫ h, ρ h * (Matrix.of (fun i j : Fin (n + 1) =>
            lowerTailIntegral μ (F (r.succAbove i)) (X h j))).det ∂ν) =
          ∫ h, τ h * (Matrix.of (fun i j : Fin (n + 1) =>
            lowerTailIntegral μ (F (r.succAbove i)) (X h j))).det ∂ν := by
        change (∫ h, rightAuxiliaryHistoryTest (n + 1)
          (fun i => lowerTailIntegral μ (F (r.succAbove i))) h ∂ν) =
          ∫ h, rightInterlacingHistoryTest (n + 1)
            (fun i => lowerTailIntegral μ (F (r.succAbove i))) h ∂ν
        rw [hFunction]
        exact ih (d + 1) (by omega) ((Fin.succAboveEmb r).trans e)
      have hTail : ∀ h i j, IntegrableOn (F i) (Iio (X h j)) μ := by
        intro h i j
        exact hInt.tails d (by omega) (e i) (X h j)
      have hOrder : ∀ᵐ h ∂ν, τ h ≠ 0 → Monotone (X h) ∧ X h (Fin.last n) ≤ edges (n + 1) := by
        filter_upwards [rightArrayHistoryTop_last_ae μ edges n] with h hh hτ
        constructor
        · exact rightInterlacingHistoryDensity_top_monotone (n + 1) h hτ
        · change rightArrayHistoryTop (n + 1) h (Fin.last n) ≤ edges (n + 1)
          rw [hh]
          exact hEdges (show n ∈ Iio N by change n < N; omega)
            (show n + 1 ∈ Iio N by change n + 1 < N; omega) (Nat.le_succ n)
      have hJointν : Integrable (fun z : RightArrayHistory (n + 1) × (Fin (n + 2) → ℝ) =>
          ρ z.1 * rightAuxiliaryStep (X z.1) F z.2)
          (ν.prod (Measure.pi (rightPinnedRowMeasures n μ (edges (n + 1))))) := by
        have h := (hInt.stages (n + 2) d hsum e).1
        simpa only [rightAuxiliaryHistoryTest_succ_succ, rightArrayHistoryMeasure_succ_succ] using! h
      have hJointη : Integrable (fun z : RightArrayHistory (n + 1) × (Fin (n + 2) → ℝ) =>
          τ z.1 * rightInterlacingStep (X z.1) F z.2)
          (ν.prod (Measure.pi (rightPinnedRowMeasures n μ (edges (n + 1))))) := by
        have h := (hInt.stages (n + 2) d hsum e).2
        simpa only [rightInterlacingHistoryTest_succ_succ, rightArrayHistoryMeasure_succ_succ] using! h
      have h := right_upward_marginal_step ν ν μ ρ τ X X F (edges (n + 1))
        hTail hTail hOrder hCofν hCofη hCofEq hJointν hJointη
      simpa only [rightAuxiliaryHistoryTest_succ_succ, rightInterlacingHistoryTest_succ_succ,
        rightArrayHistoryMeasure_succ_succ] using! h

/-- The right-edge form of the source's auxiliary-domain-to-interlacing
identity, on genuine nested finite product measures. All lower-dimensional
cancellation hypotheses have been discharged by induction; only the stated
stagewise absolute-integrability package remains. -/
theorem integral_rightAuxiliaryHistory_eq_interlacing
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (edges : ℕ → ℝ) {N : ℕ} (f : Fin N → ℝ → ℝ)
    (hEdges : MonotoneOn edges (Iio N)) (hInt : RightHistoryIntegrability μ edges f) :
    (∫ h, rightAuxiliaryHistoryTest N f h ∂rightArrayHistoryMeasure μ edges N) =
      ∫ h, rightInterlacingHistoryTest N f h ∂rightArrayHistoryMeasure μ edges N := by
  have h := right_history_cancellation_cofactors μ edges f hEdges hInt N 0 (by omega)
    (Function.Embedding.refl (Fin N))
  simpa only [iteratedLowerTail, Function.iterate_zero, Function.id_def, Function.Embedding.refl_apply] using! h

/-- Flatten genuine growing rows to the existing finite triangular-array
coordinates, retaining every physical site and every row edge. -/
def rightHistoryFlatten : (m : ℕ) → RightArrayHistory m → ReflectedArray m
  | 0 => fun _ a => Fin.elim0 a.1
  | m + 1 => fun h a =>
      Fin.lastCases (motive := fun r : Fin (m + 1) => Fin (r.val + 1) → ℝ)
        h.2 (fun r => fun c => rightHistoryFlatten m h.1 ⟨r, c⟩) a.1 a.2

def rightHistoryUnflatten : (m : ℕ) → ReflectedArray m → RightArrayHistory m
  | 0 => fun _ => ()
  | m + 1 => fun A =>
      (rightHistoryUnflatten m (fun a : ReflectedArraySite m => A ⟨a.1.castSucc, a.2⟩),
        fun c => A ⟨Fin.last m, c⟩)

theorem rightHistoryFlatten_unflatten (m : ℕ) (A : ReflectedArray m) :
    rightHistoryFlatten m (rightHistoryUnflatten m A) = A := by
  induction m with
  | zero => funext a; exact Fin.elim0 a.1
  | succ m ih =>
    funext a
    rcases a with ⟨r, c⟩
    revert c
    refine Fin.lastCases ?_ (fun r => ?_) r
    · intro c
      simp only [rightHistoryFlatten, rightHistoryUnflatten, Fin.lastCases_last]
    · intro c
      simp only [rightHistoryFlatten, rightHistoryUnflatten, Fin.lastCases_castSucc, ih]

theorem rightHistoryUnflatten_flatten (m : ℕ) (h : RightArrayHistory m) :
    rightHistoryUnflatten m (rightHistoryFlatten m h) = h := by
  induction m with
  | zero => change () = h; cases h; rfl
  | succ m ih =>
    apply Prod.ext
    · change rightHistoryUnflatten m
        (fun a : ReflectedArraySite m => rightHistoryFlatten (m + 1) h ⟨a.1.castSucc, a.2⟩) = h.1
      have he : (fun a : ReflectedArraySite m =>
          rightHistoryFlatten (m + 1) h ⟨a.1.castSucc, a.2⟩) = rightHistoryFlatten m h.1 := by
        funext a
        simp only [rightHistoryFlatten, Fin.lastCases_castSucc]
      rw [he, ih]
    · funext c
      simp only [rightHistoryUnflatten, rightHistoryFlatten, Fin.lastCases_last]

theorem measurable_rightHistoryFlatten (m : ℕ) : Measurable (rightHistoryFlatten m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    apply Measurable.of_eval
    intro a
    rcases a with ⟨r, c⟩
    revert c
    refine Fin.lastCases ?_ (fun r => ?_) r
    · intro c
      simpa only [rightHistoryFlatten, Fin.lastCases_last, Function.comp_def] using!
        ((measurable_pi_apply c).comp
          (measurable_snd : Measurable (fun h : RightArrayHistory m × (Fin (m + 1) → ℝ) => h.2)))
    · intro c
      simpa only [rightHistoryFlatten, Fin.lastCases_castSucc, Function.comp_def] using!
        ((measurable_pi_apply (⟨r, c⟩ : ReflectedArraySite m)).comp
          (ih.comp (measurable_fst : Measurable
            (fun h : RightArrayHistory m × (Fin (m + 1) → ℝ) => h.1))))

theorem measurable_rightHistoryUnflatten (m : ℕ) : Measurable (rightHistoryUnflatten m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hl : Measurable (fun A : ReflectedArray (m + 1) =>
        fun a : ReflectedArraySite m => A ⟨a.1.castSucc, a.2⟩) :=
      Measurable.of_eval (fun a => measurable_pi_apply (⟨a.1.castSucc, a.2⟩ : ReflectedArraySite (m + 1)))
    have ht : Measurable (fun A : ReflectedArray (m + 1) => fun c : Fin (m + 1) => A ⟨Fin.last m, c⟩) :=
      Measurable.of_eval (fun c => measurable_pi_apply (⟨Fin.last m, c⟩ : ReflectedArraySite (m + 1)))
    exact (ih.comp hl).prodMk ht

/-- Actual measurable coordinate equivalence, not a second stochastic law interface. -/
def rightHistoryArrayEquiv (m : ℕ) : RightArrayHistory m ≃ᵐ ReflectedArray m where
  toFun := rightHistoryFlatten m
  invFun := rightHistoryUnflatten m
  left_inv := rightHistoryUnflatten_flatten m
  right_inv := rightHistoryFlatten_unflatten m
  measurable_toFun := measurable_rightHistoryFlatten m
  measurable_invFun := measurable_rightHistoryUnflatten m

def rightPinnedArrayFactor {N : ℕ} (μ : Measure ℝ) (edges : ℕ → ℝ)
    (a : ReflectedArraySite N) : Measure ℝ :=
  if a.2.val = a.1.val then Measure.dirac (edges a.1.val) else μ

def rightPinnedArrayReference (N : ℕ) (μ : Measure ℝ) (edges : ℕ → ℝ) : Measure (ReflectedArray N) :=
  Measure.pi (rightPinnedArrayFactor μ edges)

instance sigmaFinite_rightPinnedArrayFactor {N : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (edges : ℕ → ℝ) (a : ReflectedArraySite N) : SigmaFinite (rightPinnedArrayFactor μ edges a) := by
  unfold rightPinnedArrayFactor
  split_ifs <;> infer_instance

theorem rightPinnedArrayFactor_row {N : ℕ} (μ : Measure ℝ) (edges : ℕ → ℝ)
    (r : Fin N) (c : Fin (r.val + 1)) :
    rightPinnedArrayFactor μ edges ⟨r, c⟩ =
      Fin.lastCases (motive := fun _ => Measure ℝ) (Measure.dirac (edges r.val)) (fun _ : Fin r.val => μ) c := by
  refine Fin.lastCases ?_ (fun k => ?_) c
  · simp only [rightPinnedArrayFactor, Fin.val_last, ite_true, Fin.lastCases_last]
  · have h : k.castSucc.val ≠ r.val := by change k.val ≠ r.val; exact Nat.ne_of_lt k.isLt
    simp only [rightPinnedArrayFactor, ite_eq_right h, Fin.lastCases_castSucc]

/-- The explicit row-by-row coordinate equivalence preserves the physical
product reference measure with exactly the right edge of each row pinned.
The proof uses equality on measurable rectangles, not a law-identification
interface or a presumed array pushforward. -/
theorem measurePreserving_rightHistoryFlatten (m : ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (edges : ℕ → ℝ) :
    MeasurePreserving (rightHistoryFlatten m) (rightArrayHistoryMeasure μ edges m)
      (rightPinnedArrayReference m μ edges) := by
  induction m with
  | zero =>
    refine ⟨measurable_rightHistoryFlatten 0, ?_⟩
    change Measure.map (rightHistoryFlatten 0) (Measure.dirac ()) =
      Measure.pi (rightPinnedArrayFactor μ edges)
    rw [Measure.map_dirac' (measurable_rightHistoryFlatten 0),
      Measure.pi_of_empty _ (rightHistoryFlatten 0 ())]
  | succ m ih =>
    refine ⟨measurable_rightHistoryFlatten (m + 1), ?_⟩
    change Measure.map (rightHistoryFlatten (m + 1)) (rightArrayHistoryMeasure μ edges (m + 1)) =
      Measure.pi (rightPinnedArrayFactor μ edges)
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply (measurable_rightHistoryFlatten (m + 1)) (MeasurableSet.univ_pi hs)]
    let sl : ReflectedArraySite m → Set ℝ := fun a => s ⟨a.1.castSucc, a.2⟩
    let st : Fin (m + 1) → Set ℝ := fun c => s ⟨Fin.last m, c⟩
    have hpre : rightHistoryFlatten (m + 1) ⁻¹' Set.univ.pi s =
        (rightHistoryFlatten m ⁻¹' Set.univ.pi sl) ×ˢ Set.univ.pi st := by
      ext h
      simp only [mem_preimage, mem_univ_pi]
      constructor
      · intro hh
        constructor
        · intro a _
          simpa only [rightHistoryFlatten, Fin.lastCases_castSucc, sl, Sigma.eta] using!
            hh ⟨a.1.castSucc, a.2⟩
        · intro c _
          simpa only [rightHistoryFlatten, Fin.lastCases_last, st] using hh ⟨Fin.last m, c⟩
      · rintro ⟨hl, ht⟩ ⟨r, c⟩
        revert c
        refine Fin.lastCases ?_ (fun r => ?_) r
        · intro c
          simpa only [rightHistoryFlatten, Fin.lastCases_last, st] using ht c (Set.mem_univ _)
        · intro c
          simpa only [rightHistoryFlatten, Fin.lastCases_castSucc, sl] using hl ⟨r, c⟩ (Set.mem_univ _)
    change ((rightArrayHistoryMeasure μ edges m).prod (rightGrowingRowMeasure μ (edges m) m))
      (rightHistoryFlatten (m + 1) ⁻¹' Set.univ.pi s) = _
    rw [hpre, Measure.prod_prod]
    have hl : (rightArrayHistoryMeasure μ edges m) (rightHistoryFlatten m ⁻¹' Set.univ.pi sl) =
        ∏ a : ReflectedArraySite m, rightPinnedArrayFactor μ edges a (sl a) := by
      rw [← Measure.map_apply (measurable_rightHistoryFlatten m)
        (MeasurableSet.univ_pi (fun a => hs ⟨a.1.castSucc, a.2⟩)), ih.map_eq]
      exact Measure.pi_pi _ _
    have ht : rightGrowingRowMeasure μ (edges m) m (Set.univ.pi st) =
        ∏ c : Fin (m + 1), rightPinnedArrayFactor μ edges ⟨Fin.last m, c⟩ (st c) := by
      have : ∀ j : Fin (m + 1), SigmaFinite
          (Fin.lastCases (motive := fun _ => Measure ℝ) (Measure.dirac (edges m)) (fun _ : Fin m => μ) j) := by
        intro j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simpa only [Fin.lastCases_last] using inferInstanceAs (SigmaFinite (Measure.dirac (edges m)))
        · simpa only [Fin.lastCases_castSucc] using inferInstanceAs (SigmaFinite μ)
      unfold rightGrowingRowMeasure
      rw [Measure.pi_pi]
      apply Finset.prod_congr rfl
      intro c _
      rw [rightPinnedArrayFactor_row]
      simp only [Fin.val_last]
    rw [hl, ht]
    conv_rhs => rw [Fintype.prod_sigma, Fin.prod_univ_castSucc]
    congr 1
    · rw [Fintype.prod_sigma]
      rfl

/-- Borel tests, and in fact arbitrary real integrands under the Bochner
convention, transport through the actual measure-preserving array dictionary. -/
theorem integral_rightHistoryFlatten (m : ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (edges : ℕ → ℝ) (F : ReflectedArray m → ℝ) :
    (∫ h, F (rightHistoryFlatten m h) ∂rightArrayHistoryMeasure μ edges m) =
      ∫ A, F A ∂rightPinnedArrayReference m μ edges := by
  have hp : MeasurePreserving (rightHistoryArrayEquiv m) (rightArrayHistoryMeasure μ edges m)
      (rightPinnedArrayReference m μ edges) := measurePreserving_rightHistoryFlatten m μ edges
  exact hp.integral_comp' F

theorem reflectedArrayRow_rightHistoryFlatten_self (m : ℕ) (h : RightArrayHistory m) :
    reflectedArrayRow (rightHistoryFlatten m h) m = rightArrayHistoryTop m h := by
  cases m with
  | zero => funext i; exact Fin.elim0 i
  | succ m =>
    funext i
    simp only [reflectedArrayRow, reflectedArrayEntry, Nat.add_sub_cancel_right,
      dite_eq_left (And.intro (Nat.lt_succ_self m) i.isLt)]
    change Fin.lastCases (motive := fun r : Fin (m + 1) => Fin (r.val + 1) → ℝ)
      h.2 (fun r => fun c => rightHistoryFlatten m h.1 ⟨r, c⟩) (Fin.last m) i = h.2 i
    rw [Fin.lastCases_last]

theorem reflectedArrayRow_rightHistoryFlatten_lower (m : ℕ) (h : RightArrayHistory (m + 1))
    (r : ℕ) (hr : r ≤ m) :
    reflectedArrayRow (rightHistoryFlatten (m + 1) h) r =
      reflectedArrayRow (rightHistoryFlatten m h.1) r := by
  funext i
  have hrm : r - 1 < m := by have := i.isLt; omega
  have hcol : i.val < r - 1 + 1 := by have := i.isLt; omega
  simp only [reflectedArrayRow, reflectedArrayEntry,
    dite_eq_left (And.intro (hrm.trans_le (Nat.le_succ m)) hcol),
    dite_eq_left (And.intro hrm hcol)]
  change rightHistoryFlatten (m + 1) h
      ⟨(⟨r - 1, hrm⟩ : Fin m).castSucc, ⟨i.val, hcol⟩⟩ =
    rightHistoryFlatten m h.1 ⟨⟨r - 1, hrm⟩, ⟨i.val, hcol⟩⟩
  simp only [rightHistoryFlatten, Fin.lastCases_castSucc]

theorem reflectedArrayInterlaces_rightHistoryFlatten_succ_succ (n : ℕ)
    (h : RightArrayHistory (n + 2)) :
    ReflectedArrayInterlaces (rightHistoryFlatten (n + 2) h) ↔
      ReflectedArrayInterlaces (rightHistoryFlatten (n + 1) h.1) ∧
        TwoRowInterlaces (rightArrayHistoryTop (n + 1) h.1) h.2 := by
  constructor
  · intro hA
    constructor
    · intro r hr hrN
      have hi := hA r hr (by omega)
      simpa only [reflectedArrayRow_rightHistoryFlatten_lower (n + 1) h r (by omega),
        reflectedArrayRow_rightHistoryFlatten_lower (n + 1) h (r + 1) (by omega)] using hi
    · have hi := hA (n + 1) (by omega) (by omega)
      rw [reflectedArrayRow_rightHistoryFlatten_lower (n + 1) h (n + 1) le_rfl,
        reflectedArrayRow_rightHistoryFlatten_self] at hi
      simpa only [reflectedArrayRow_rightHistoryFlatten_self, rightArrayHistoryTop] using hi
  · rintro ⟨hl, ht⟩ r hr hrN
    by_cases hrl : r < n + 1
    · rw [reflectedArrayRow_rightHistoryFlatten_lower (n + 1) h r (by omega),
        reflectedArrayRow_rightHistoryFlatten_lower (n + 1) h (r + 1) (by omega)]
      exact hl r hr hrl
    · have he : r = n + 1 := by omega
      subst r
      rw [reflectedArrayRow_rightHistoryFlatten_lower (n + 1) h (n + 1) le_rfl,
        reflectedArrayRow_rightHistoryFlatten_self,
        reflectedArrayRow_rightHistoryFlatten_self]
      exact ht

theorem rightInterlacingHistoryDensity_eq_arrayIndicator (m : ℕ) (h : RightArrayHistory m) :
    rightInterlacingHistoryDensity m h =
      if ReflectedArrayInterlaces (rightHistoryFlatten m h) then 1 else 0 := by
  induction m with
  | zero =>
    have ht : ReflectedArrayInterlaces (rightHistoryFlatten 0 h) := by intro r hr hrN; omega
    simp only [rightInterlacingHistoryDensity, ite_eq_left ht]
  | succ m ih =>
    cases m with
    | zero =>
      have ht : ReflectedArrayInterlaces (rightHistoryFlatten 1 h) := by intro r hr hrN; omega
      simp only [rightInterlacingHistoryDensity, ite_eq_left ht]
    | succ n =>
      change rightInterlacingHistoryDensity (n + 1) h.1 *
        (if TwoRowInterlaces h.1.2 h.2 then 1 else 0) =
        if ReflectedArrayInterlaces (rightHistoryFlatten (n + 2) h) then 1 else 0
      rw [ih h.1, reflectedArrayInterlaces_rightHistoryFlatten_succ_succ]
      by_cases hl : ReflectedArrayInterlaces (rightHistoryFlatten (n + 1) h.1)
      all_goals by_cases ht : TwoRowInterlaces h.1.2 h.2
      all_goals simp only [hl, ht, rightArrayHistoryTop, ite_true, ite_false,
        true_and, false_and, one_mul, zero_mul]

/-- The literal common signed top-determinant density is the flattened true
history test whenever its physical coordinates lie in the scalar interval. -/
theorem reflectedArrayDeterminantDensity_rightHistoryFlatten (I : Interval) (m : ℕ)
    (f : Fin m → ℝ → ℝ) (h : RightArrayHistory m)
    (hI : ∀ a, rightHistoryFlatten m h a ∈ I.carrier) :
    reflectedArrayDeterminantDensity I f (rightHistoryFlatten m h) =
      rightInterlacingHistoryTest m f h := by
  rw [rightInterlacingHistoryTest, rightInterlacingHistoryDensity_eq_arrayIndicator]
  have htop : reflectedArrayTop (rightHistoryFlatten m h) = rightArrayHistoryTop m h :=
    reflectedArrayRow_rightHistoryFlatten_self m h
  by_cases hi : ReflectedArrayInterlaces (rightHistoryFlatten m h)
  · have hs : ReflectedArraySupport I (rightHistoryFlatten m h) := ⟨hI, hi⟩
    simp only [reflectedArrayDeterminantDensity, ite_eq_left hs, ite_eq_left hi, htop, one_mul]
  · have hs : ¬ReflectedArraySupport I (rightHistoryFlatten m h) := fun hh => hi hh.2
    simp only [reflectedArrayDeterminantDensity, ite_eq_right hs, ite_eq_right hi, zero_mul]

theorem reflectedArrayDensity_rightHistoryFlatten
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (x : Fin N → ℝ) (t : ℝ) (h : RightArrayHistory N)
    (hI : ∀ a, rightHistoryFlatten N h a ∈ I.carrier) :
    reflectedArrayDensity p x t (rightHistoryFlatten N h) = reflectedArrayPrefactor C₀ N t *
      rightInterlacingHistoryTest N (reflectedArrayTerminalFunctions p x t) h := by
  rw [reflectedArrayDensity, reflectedArrayDeterminantDensity_rightHistoryFlatten I N _ h hI]

/-- Borel-set pushforward of the actual common signed-density tests through
the proved product coordinate equivalence. -/
theorem integral_rightHistory_signedBorelTest
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (x : Fin N → ℝ) (t : ℝ) (μ : Measure ℝ) [SigmaFinite μ]
    (edges : ℕ → ℝ) (B : Set (ReflectedArray N)) (hB : MeasurableSet B) :
    (∫ h, B.indicator (reflectedArrayDensity p x t) (rightHistoryFlatten N h)
      ∂rightArrayHistoryMeasure μ edges N) =
      ∫ A in B, reflectedArrayDensity p x t A ∂rightPinnedArrayReference N μ edges := by
  rw [integral_rightHistoryFlatten]
  exact integral_indicator hB

/-- Every row's actual right edge equals its prescribed value under the
pinned product reference. This is an a.e. coordinate fact, independent of
normalization or positivity of a signed array density. -/
theorem reflectedArrayEdge_up_pinned_ae (N : ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (edges : ℕ → ℝ) :
    ∀ᵐ A ∂rightPinnedArrayReference N μ edges,
      reflectedArrayEdge .up A = fun r : Fin N => edges r.val := by
  have heach : ∀ᵐ A ∂rightPinnedArrayReference N μ edges,
      ∀ r : Fin N, A ⟨r, Fin.last r.val⟩ = edges r.val := by
    rw [ae_all_iff]
    intro r
    have hd : ∀ᵐ u : ℝ ∂rightPinnedArrayFactor μ edges (⟨r, Fin.last r.val⟩ : ReflectedArraySite N),
        u = edges r.val := by
      simp only [rightPinnedArrayFactor, Fin.val_last, ite_true]
      exact ae_eq_dirac (fun u : ℝ => u)
    exact (Measure.tendsto_eval_ae_ae (μ := rightPinnedArrayFactor μ edges)
      (i := (⟨r, Fin.last r.val⟩ : ReflectedArraySite N))).eventually hd
  filter_upwards [heach] with A hA
  funext r
  exact hA r

/-- Signed Borel edge tests factor through the prescribed edge vector. This
does not claim the unweighted pinned reference is a probability measure. -/
theorem integral_rightPinnedArray_edge_test (N : ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (edges : ℕ → ℝ) (ρ : ReflectedArray N → ℝ) (test : (Fin N → ℝ) → ℝ) :
    (∫ A, ρ A * test (reflectedArrayEdge .up A) ∂rightPinnedArrayReference N μ edges) =
      test (fun r : Fin N => edges r.val) * ∫ A, ρ A ∂rightPinnedArrayReference N μ edges := by
  calc
    _ = ∫ A, ρ A * test (fun r : Fin N => edges r.val) ∂rightPinnedArrayReference N μ edges := by
      apply integral_congr_ae
      filter_upwards [reflectedArrayEdge_up_pinned_ae N μ edges] with A hA
      rw [hA]
    _ = _ := by rw [integral_mul_const, mul_comm]

/-- Signed-Fubini transfer with scalar tail bounds only almost everywhere in
the actual prefix reference measures, as needed for interval kernels. -/
theorem right_upward_marginal_step_ae
    {H G : Type*} [MeasurableSpace H] [MeasurableSpace G] {n : ℕ}
    (ν : Measure H) (η : Measure G) [SigmaFinite ν] [SigmaFinite η]
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (ρ : H → ℝ) (τ : G → ℝ)
    (X : H → Fin (n + 1) → ℝ) (Y : G → Fin (n + 1) → ℝ)
    (f : Fin (n + 2) → ℝ → ℝ) (B : ℝ)
    (hTailν : ∀ᵐ h ∂ν, ∀ i j, IntegrableOn (f i) (Iio (X h j)) μ)
    (hTailη : ∀ᵐ h ∂η, ∀ i j, IntegrableOn (f i) (Iio (Y h j)) μ)
    (hOrderη : ∀ᵐ h ∂η, τ h ≠ 0 → Monotone (Y h) ∧ Y h (Fin.last n) ≤ B)
    (hCofν : ∀ r : Fin (n + 2), Integrable (fun h => ρ h *
      (Matrix.of (fun i j : Fin (n + 1) =>
        lowerTailIntegral μ (f (r.succAbove i)) (X h j))).det) ν)
    (hCofη : ∀ r : Fin (n + 2), Integrable (fun h => τ h *
      (Matrix.of (fun i j : Fin (n + 1) =>
        lowerTailIntegral μ (f (r.succAbove i)) (Y h j))).det) η)
    (hCofEq : ∀ r : Fin (n + 2),
      (∫ h, ρ h * (Matrix.of (fun i j : Fin (n + 1) =>
        lowerTailIntegral μ (f (r.succAbove i)) (X h j))).det ∂ν) =
      ∫ h, τ h * (Matrix.of (fun i j : Fin (n + 1) =>
        lowerTailIntegral μ (f (r.succAbove i)) (Y h j))).det ∂η)
    (hJointν : Integrable (fun z : H × (Fin (n + 2) → ℝ) =>
      ρ z.1 * rightAuxiliaryStep (X z.1) f z.2)
      (ν.prod (Measure.pi (rightPinnedRowMeasures n μ B))))
    (hJointη : Integrable (fun z : G × (Fin (n + 2) → ℝ) =>
      τ z.1 * rightInterlacingStep (Y z.1) f z.2)
      (η.prod (Measure.pi (rightPinnedRowMeasures n μ B)))) :
    (∫ z : H × (Fin (n + 2) → ℝ), ρ z.1 * rightAuxiliaryStep (X z.1) f z.2
      ∂ν.prod (Measure.pi (rightPinnedRowMeasures n μ B))) =
    ∫ z : G × (Fin (n + 2) → ℝ), τ z.1 * rightInterlacingStep (Y z.1) f z.2
      ∂η.prod (Measure.pi (rightPinnedRowMeasures n μ B)) := by
  rw [integral_prod _ hJointν, integral_prod _ hJointη]
  have hleft : (fun h : H =>
      ∫ y, ρ h * rightAuxiliaryStep (X h) f y ∂Measure.pi (rightPinnedRowMeasures n μ B)) =ᵐ[ν]
      (fun h => ρ h * lastColumnBorderDet (fun i => lowerTailIntegral μ (f i)) (fun i => f i B) (X h)) := by
    filter_upwards [hTailν] with h hh
    rw [integral_const_mul, integral_rightAuxiliaryStep (X h) μ f hh B]
  rw [integral_congr_ae hleft]
  rw [integral_lastColumnBorderDet_eq_of_cofactors ν η ρ τ X Y
    (fun i => lowerTailIntegral μ (f i)) (fun i => f i B) hCofν hCofη hCofEq]
  apply integral_congr_ae
  filter_upwards [hOrderη, hTailη] with h hh htail
  rw [integral_const_mul]
  by_cases hτ : τ h = 0
  · simp only [hτ, zero_mul]
  · have ho := hh hτ
    rw [integral_rightInterlacingStep (Y h) ho.1 μ f htail B, ite_eq_left ho.2]


/-- A source-facing version of the analytic package: only the actual prefix
coordinates need scalar lower-tail bounds. Values outside the state interval
never enter this almost-everywhere hypothesis. The stage fields are L¹ only. -/
structure RightHistoryStageIntegrability (μ : Measure ℝ) (edges : ℕ → ℝ) {N : ℕ}
    (f : Fin N → ℝ → ℝ) : Prop where
  tails : ∀ n d : ℕ, n + 2 + d = N → ∀ e : Fin (n + 2) ↪ Fin N,
    ∀ᵐ h ∂rightArrayHistoryMeasure μ edges (n + 1), ∀ i j,
      IntegrableOn (iteratedLowerTail μ d (f (e i)))
        (Iio (rightArrayHistoryTop (n + 1) h j)) μ
  stages : ∀ m d : ℕ, m + d = N → ∀ e : Fin m ↪ Fin N,
    Integrable (rightAuxiliaryHistoryTest m (fun i => iteratedLowerTail μ d (f (e i))))
      (rightArrayHistoryMeasure μ edges m) ∧
    Integrable (rightInterlacingHistoryTest m (fun i => iteratedLowerTail μ d (f (e i))))
      (rightArrayHistoryMeasure μ edges m)

/-- All-level cancellation using only the actual almost-everywhere tail bounds. -/
theorem right_history_cancellation_cofactors_aeTails
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (edges : ℕ → ℝ) {N : ℕ} (f : Fin N → ℝ → ℝ)
    (hEdges : MonotoneOn edges (Iio N)) (hInt : RightHistoryStageIntegrability μ edges f) :
    ∀ m d : ℕ, m + d = N → ∀ e : Fin m ↪ Fin N,
      (∫ h, rightAuxiliaryHistoryTest m (fun i => iteratedLowerTail μ d (f (e i))) h
        ∂rightArrayHistoryMeasure μ edges m) =
      ∫ h, rightInterlacingHistoryTest m (fun i => iteratedLowerTail μ d (f (e i))) h
        ∂rightArrayHistoryMeasure μ edges m := by
  intro m
  induction m with
  | zero => intro d hsum e; rfl
  | succ m ih =>
    intro d hsum e
    cases m with
    | zero => rfl
    | succ n =>
      let F : Fin (n + 2) → ℝ → ℝ := fun i => iteratedLowerTail μ d (f (e i))
      let ν := rightArrayHistoryMeasure μ edges (n + 1)
      let X := rightArrayHistoryTop (n + 1)
      let ρ := rightAuxiliaryHistoryDensity (n + 1)
      let τ := rightInterlacingHistoryDensity (n + 1)
      have hFunction (r : Fin (n + 2)) :
          (fun i : Fin (n + 1) => lowerTailIntegral μ (F (r.succAbove i))) =
          (fun i : Fin (n + 1) => iteratedLowerTail μ (d + 1)
            (f (((Fin.succAboveEmb r).trans e) i))) := by
        funext i
        rw [iteratedLowerTail_succ]
        rfl
      have hCofν (r : Fin (n + 2)) : Integrable (fun h => ρ h *
          (Matrix.of (fun i j : Fin (n + 1) =>
            lowerTailIntegral μ (F (r.succAbove i)) (X h j))).det) ν := by
        change Integrable (rightAuxiliaryHistoryTest (n + 1)
          (fun i => lowerTailIntegral μ (F (r.succAbove i)))) ν
        rw [hFunction]
        exact (hInt.stages (n + 1) (d + 1) (by omega) ((Fin.succAboveEmb r).trans e)).1
      have hCofη (r : Fin (n + 2)) : Integrable (fun h => τ h *
          (Matrix.of (fun i j : Fin (n + 1) =>
            lowerTailIntegral μ (F (r.succAbove i)) (X h j))).det) ν := by
        change Integrable (rightInterlacingHistoryTest (n + 1)
          (fun i => lowerTailIntegral μ (F (r.succAbove i)))) ν
        rw [hFunction]
        exact (hInt.stages (n + 1) (d + 1) (by omega) ((Fin.succAboveEmb r).trans e)).2
      have hCofEq (r : Fin (n + 2)) :
          (∫ h, ρ h * (Matrix.of (fun i j : Fin (n + 1) =>
            lowerTailIntegral μ (F (r.succAbove i)) (X h j))).det ∂ν) =
          ∫ h, τ h * (Matrix.of (fun i j : Fin (n + 1) =>
            lowerTailIntegral μ (F (r.succAbove i)) (X h j))).det ∂ν := by
        change (∫ h, rightAuxiliaryHistoryTest (n + 1)
          (fun i => lowerTailIntegral μ (F (r.succAbove i))) h ∂ν) =
          ∫ h, rightInterlacingHistoryTest (n + 1)
            (fun i => lowerTailIntegral μ (F (r.succAbove i))) h ∂ν
        rw [hFunction]
        exact ih (d + 1) (by omega) ((Fin.succAboveEmb r).trans e)
      have hTail : ∀ᵐ h ∂ν, ∀ i j, IntegrableOn (F i) (Iio (X h j)) μ :=
        hInt.tails n d hsum e
      have hOrder : ∀ᵐ h ∂ν, τ h ≠ 0 → Monotone (X h) ∧ X h (Fin.last n) ≤ edges (n + 1) := by
        filter_upwards [rightArrayHistoryTop_last_ae μ edges n] with h hh hτ
        constructor
        · exact rightInterlacingHistoryDensity_top_monotone (n + 1) h hτ
        · change rightArrayHistoryTop (n + 1) h (Fin.last n) ≤ edges (n + 1)
          rw [hh]
          exact hEdges (show n ∈ Iio N by change n < N; omega)
            (show n + 1 ∈ Iio N by change n + 1 < N; omega) (Nat.le_succ n)
      have hJointν : Integrable (fun z : RightArrayHistory (n + 1) × (Fin (n + 2) → ℝ) =>
          ρ z.1 * rightAuxiliaryStep (X z.1) F z.2)
          (ν.prod (Measure.pi (rightPinnedRowMeasures n μ (edges (n + 1))))) := by
        have h := (hInt.stages (n + 2) d hsum e).1
        simpa only [rightAuxiliaryHistoryTest_succ_succ, rightArrayHistoryMeasure_succ_succ] using! h
      have hJointη : Integrable (fun z : RightArrayHistory (n + 1) × (Fin (n + 2) → ℝ) =>
          τ z.1 * rightInterlacingStep (X z.1) F z.2)
          (ν.prod (Measure.pi (rightPinnedRowMeasures n μ (edges (n + 1))))) := by
        have h := (hInt.stages (n + 2) d hsum e).2
        simpa only [rightInterlacingHistoryTest_succ_succ, rightArrayHistoryMeasure_succ_succ] using! h
      have h := right_upward_marginal_step_ae ν ν μ ρ τ X X F (edges (n + 1))
        hTail hTail hOrder hCofν hCofη hCofEq hJointν hJointη
      simpa only [rightAuxiliaryHistoryTest_succ_succ, rightInterlacingHistoryTest_succ_succ,
        rightArrayHistoryMeasure_succ_succ] using! h

/-- The right-edge form of the source's auxiliary-domain-to-interlacing
identity, on genuine nested finite product measures. All lower-dimensional
cancellation hypotheses have been discharged by induction; only the stated
stagewise absolute-integrability package remains. -/
theorem integral_rightAuxiliaryHistory_eq_interlacing_aeTails
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (edges : ℕ → ℝ) {N : ℕ} (f : Fin N → ℝ → ℝ)
    (hEdges : MonotoneOn edges (Iio N)) (hInt : RightHistoryStageIntegrability μ edges f) :
    (∫ h, rightAuxiliaryHistoryTest N f h ∂rightArrayHistoryMeasure μ edges N) =
      ∫ h, rightInterlacingHistoryTest N f h ∂rightArrayHistoryMeasure μ edges N := by
  have h := right_history_cancellation_cofactors_aeTails μ edges f hEdges hInt N 0 (by omega)
    (Function.Embedding.refl (Fin N))
  simpa only [iteratedLowerTail, Function.iterate_zero, Function.id_def, Function.Embedding.refl_apply] using! h


theorem rightPinnedArray_mem_carrier_ae (I : Interval) (N : ℕ) (edges : ℕ → ℝ)
    (hEdges : ∀ k < N, edges k ∈ I.carrier) :
    ∀ᵐ A ∂rightPinnedArrayReference N (volume.restrict I.carrier) edges, ∀ a, A a ∈ I.carrier := by
  rw [ae_all_iff]
  intro a
  have hcoord : ∀ᵐ u ∂rightPinnedArrayFactor (volume.restrict I.carrier) edges a, u ∈ I.carrier := by
    by_cases he : a.2.val = a.1.val
    · simp only [rightPinnedArrayFactor, ite_eq_left he]
      filter_upwards [ae_eq_dirac (fun u : ℝ => u)] with u hu
      rw [hu]
      exact hEdges a.1.val a.1.isLt
    · simpa only [rightPinnedArrayFactor, ite_eq_right he] using
        (ae_restrict_mem I.measurableSet_carrier (μ := (volume : Measure ℝ)))
  exact (Measure.tendsto_eval_ae_ae
    (μ := rightPinnedArrayFactor (volume.restrict I.carrier) edges) (i := a)).eventually hcoord

theorem rightArrayHistoryTop_mem_carrier_ae (I : Interval) (m : ℕ) (edges : ℕ → ℝ)
    (hEdges : ∀ k < m, edges k ∈ I.carrier) :
    ∀ᵐ h ∂rightArrayHistoryMeasure (volume.restrict I.carrier) edges m,
      ∀ j, rightArrayHistoryTop m h j ∈ I.carrier := by
  have h := (measurePreserving_rightHistoryFlatten m (volume.restrict I.carrier) edges).quasiMeasurePreserving.ae
    (rightPinnedArray_mem_carrier_ae I m edges hEdges)
  filter_upwards [h] with hist hh
  intro j
  have he : rightArrayHistoryTop m hist j = reflectedArrayTop (rightHistoryFlatten m hist) j :=
    (congrFun (reflectedArrayRow_rightHistoryFlatten_self m hist) j).symm
  rw [he, reflectedArrayTop_eq_site]
  exact hh (reflectedTopSite j).val

/-- Iteration of the actual one-fold lower tail agrees on the state interval
with the convolution primitive (12), using proved scalar Fubini. -/
theorem iteratedLowerTail_eq_leftIntegral (I : Interval) (f : ℝ → ℝ)
    (hMoments : PolynomialWeightIntegrable I f) (d : ℕ) :
    EqOn (iteratedLowerTail (volume.restrict I.carrier) d f) (leftIntegral I d f) I.carrier := by
  induction d with
  | zero =>
    intro x hx
    simp only [iteratedLowerTail, Function.iterate_zero, Function.id_def, leftIntegral, ite_true]
  | succ d ih =>
    intro x hx
    rw [iteratedLowerTail_succ, lowerTailIntegral_restrict_eq_leftIntegral,
      leftIntegral_congr_on I ih 1 x hx, ← hMoments.leftPrimitiveFubini.composition d x hx]

/-- The weighted-tail estimate supplies local L¹ for every iterated primitive
at every actual interior endpoint. -/
theorem iteratedLowerTail_integrableOn_tail (I : Interval) (f : ℝ → ℝ)
    (hMoments : PolynomialWeightIntegrable I f) (d : ℕ) (b : ℝ) (hb : b ∈ I.carrier) :
    IntegrableOn (iteratedLowerTail (volume.restrict I.carrier) d f) (Iio b)
      (volume.restrict I.carrier) := by
  have hi : IntegrableOn (leftIntegral I d f) (I.carrier ∩ Iio b) volume := by
    simpa only [pow_zero, one_mul] using! hMoments.leftIntegral_weighted_tail d 0 b hb
  have hj : IntegrableOn (iteratedLowerTail (volume.restrict I.carrier) d f)
      (I.carrier ∩ Iio b) volume := by
    apply hi.congr_fun _ (I.measurableSet_carrier.inter measurableSet_Iio)
    intro u hu
    exact (iteratedLowerTail_eq_leftIntegral I f hMoments d hu.1).symm
  simpa only [IntegrableOn, Measure.restrict_restrict measurableSet_Iio, inter_comm] using! hj

/-- Source moments and interior edges discharge all scalar tail fields. Only
the displayed actual stagewise joint L¹ tests remain as analytic premises. -/
theorem rightHistoryStageIntegrability_of_moments
    (I : Interval) (edges : ℕ → ℝ) {N : ℕ} (f : Fin N → ℝ → ℝ)
    (hMoments : ∀ i, PolynomialWeightIntegrable I (f i))
    (hEdges : ∀ k < N, edges k ∈ I.carrier)
    (hStages : ∀ m d : ℕ, m + d = N → ∀ e : Fin m ↪ Fin N,
      Integrable (rightAuxiliaryHistoryTest m
        (fun i => iteratedLowerTail (volume.restrict I.carrier) d (f (e i))))
        (rightArrayHistoryMeasure (volume.restrict I.carrier) edges m) ∧
      Integrable (rightInterlacingHistoryTest m
        (fun i => iteratedLowerTail (volume.restrict I.carrier) d (f (e i))))
        (rightArrayHistoryMeasure (volume.restrict I.carrier) edges m)) :
    RightHistoryStageIntegrability (volume.restrict I.carrier) edges f := by
  refine ⟨?_, hStages⟩
  intro n d hsum e
  filter_upwards [rightArrayHistoryTop_mem_carrier_ae I (n + 1) edges
    (fun k hk => hEdges k (by omega))] with h hh
  intro i j
  exact iteratedLowerTail_integrableOn_tail I (f (e i)) (hMoments (e i)) d
    (rightArrayHistoryTop (n + 1) h j) (hh j)

/-- Right-edge cancellation with scalar derivative moments supplying all
primitive tail bounds. Actual stagewise joint L¹ is the remaining input. -/
theorem integral_rightAuxiliaryHistory_eq_interlacing_of_moments
    (I : Interval) (edges : ℕ → ℝ) {N : ℕ} (f : Fin N → ℝ → ℝ)
    (hMoments : ∀ i, PolynomialWeightIntegrable I (f i))
    (hEdges : MonotoneOn edges (Iio N)) (hInterior : ∀ k < N, edges k ∈ I.carrier)
    (hStages : ∀ m d : ℕ, m + d = N → ∀ e : Fin m ↪ Fin N,
      Integrable (rightAuxiliaryHistoryTest m
        (fun i => iteratedLowerTail (volume.restrict I.carrier) d (f (e i))))
        (rightArrayHistoryMeasure (volume.restrict I.carrier) edges m) ∧
      Integrable (rightInterlacingHistoryTest m
        (fun i => iteratedLowerTail (volume.restrict I.carrier) d (f (e i))))
        (rightArrayHistoryMeasure (volume.restrict I.carrier) edges m)) :
    (∫ h, rightAuxiliaryHistoryTest N f h
      ∂rightArrayHistoryMeasure (volume.restrict I.carrier) edges N) =
      ∫ h, rightInterlacingHistoryTest N f h
        ∂rightArrayHistoryMeasure (volume.restrict I.carrier) edges N :=
  integral_rightAuxiliaryHistory_eq_interlacing_aeTails (volume.restrict I.carrier) edges f hEdges
    (rightHistoryStageIntegrability_of_moments I edges f hMoments hInterior hStages)

/-- The actual auxiliary array domain `D′` from (47), without the interval
condition already carried by its scalar reference measure. -/
def ReflectedArrayRightAuxiliary {N : ℕ} (A : ReflectedArray N) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < N → ∀ j : Fin m,
    reflectedArrayRow A (m + 1) j.castSucc ≤ reflectedArrayRow A m j

def rightAuxiliaryArrayTest {N : ℕ} (f : Fin N → ℝ → ℝ) (A : ReflectedArray N) : ℝ :=
  if ReflectedArrayRightAuxiliary A then
    (Matrix.of (fun i j : Fin N => f i (reflectedArrayTop A j))).det else 0

def rightInterlacingArrayTest {N : ℕ} (f : Fin N → ℝ → ℝ) (A : ReflectedArray N) : ℝ :=
  if ReflectedArrayInterlaces A then
    (Matrix.of (fun i j : Fin N => f i (reflectedArrayTop A j))).det else 0

theorem reflectedArrayRightAuxiliary_rightHistoryFlatten_succ_succ (n : ℕ)
    (h : RightArrayHistory (n + 2)) :
    ReflectedArrayRightAuxiliary (rightHistoryFlatten (n + 2) h) ↔
      ReflectedArrayRightAuxiliary (rightHistoryFlatten (n + 1) h.1) ∧
        RightColumnBoundsWeak (rightArrayHistoryTop (n + 1) h.1) h.2 := by
  constructor
  · intro hA
    constructor
    · intro r hr hrN
      have hi := hA r hr (by omega)
      simpa only [reflectedArrayRow_rightHistoryFlatten_lower (n + 1) h r (by omega),
        reflectedArrayRow_rightHistoryFlatten_lower (n + 1) h (r + 1) (by omega)] using hi
    · have hi := hA (n + 1) (by omega) (by omega)
      rw [reflectedArrayRow_rightHistoryFlatten_lower (n + 1) h (n + 1) le_rfl,
        reflectedArrayRow_rightHistoryFlatten_self] at hi
      simpa only [reflectedArrayRow_rightHistoryFlatten_self, rightArrayHistoryTop, RightColumnBoundsWeak] using! hi
  · rintro ⟨hl, ht⟩ r hr hrN
    by_cases hrl : r < n + 1
    · rw [reflectedArrayRow_rightHistoryFlatten_lower (n + 1) h r (by omega),
        reflectedArrayRow_rightHistoryFlatten_lower (n + 1) h (r + 1) (by omega)]
      exact hl r hr hrl
    · have he : r = n + 1 := by omega
      subst r
      rw [reflectedArrayRow_rightHistoryFlatten_lower (n + 1) h (n + 1) le_rfl,
        reflectedArrayRow_rightHistoryFlatten_self, reflectedArrayRow_rightHistoryFlatten_self]
      exact ht

theorem rightAuxiliaryHistoryDensity_eq_arrayIndicator (m : ℕ) (h : RightArrayHistory m) :
    rightAuxiliaryHistoryDensity m h =
      if ReflectedArrayRightAuxiliary (rightHistoryFlatten m h) then 1 else 0 := by
  induction m with
  | zero =>
    have ht : ReflectedArrayRightAuxiliary (rightHistoryFlatten 0 h) := by intro r hr hrN; omega
    simp only [rightAuxiliaryHistoryDensity, ite_eq_left ht]
  | succ m ih =>
    cases m with
    | zero =>
      have ht : ReflectedArrayRightAuxiliary (rightHistoryFlatten 1 h) := by intro r hr hrN; omega
      simp only [rightAuxiliaryHistoryDensity, ite_eq_left ht]
    | succ n =>
      change rightAuxiliaryHistoryDensity (n + 1) h.1 *
        (if RightColumnBoundsWeak h.1.2 h.2 then 1 else 0) =
        if ReflectedArrayRightAuxiliary (rightHistoryFlatten (n + 2) h) then 1 else 0
      rw [ih h.1, reflectedArrayRightAuxiliary_rightHistoryFlatten_succ_succ]
      by_cases hl : ReflectedArrayRightAuxiliary (rightHistoryFlatten (n + 1) h.1)
      all_goals by_cases ht : RightColumnBoundsWeak h.1.2 h.2
      all_goals simp only [hl, ht, rightArrayHistoryTop, ite_true, ite_false,
        true_and, false_and, one_mul, zero_mul]

theorem rightAuxiliaryArrayTest_rightHistoryFlatten (m : ℕ) (f : Fin m → ℝ → ℝ)
    (h : RightArrayHistory m) :
    rightAuxiliaryArrayTest f (rightHistoryFlatten m h) = rightAuxiliaryHistoryTest m f h := by
  rw [rightAuxiliaryHistoryTest, rightAuxiliaryHistoryDensity_eq_arrayIndicator]
  have htop : reflectedArrayTop (rightHistoryFlatten m h) = rightArrayHistoryTop m h :=
    reflectedArrayRow_rightHistoryFlatten_self m h
  simp only [rightAuxiliaryArrayTest, htop]
  split_ifs <;> simp only [one_mul, zero_mul]

theorem rightInterlacingArrayTest_rightHistoryFlatten (m : ℕ) (f : Fin m → ℝ → ℝ)
    (h : RightArrayHistory m) :
    rightInterlacingArrayTest f (rightHistoryFlatten m h) = rightInterlacingHistoryTest m f h := by
  rw [rightInterlacingHistoryTest, rightInterlacingHistoryDensity_eq_arrayIndicator]
  have htop : reflectedArrayTop (rightHistoryFlatten m h) = rightArrayHistoryTop m h :=
    reflectedArrayRow_rightHistoryFlatten_self m h
  simp only [rightInterlacingArrayTest, htop]
  split_ifs <;> simp only [one_mul, zero_mul]

/-- The source's right-edge `D′ → D` cancellation in the actual ReflectedArray
coordinates and actual pinned scalar product reference. -/
theorem integral_rightAuxiliaryArray_eq_interlacing
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ] (edges : ℕ → ℝ)
    {N : ℕ} (f : Fin N → ℝ → ℝ) (hEdges : MonotoneOn edges (Iio N))
    (hInt : RightHistoryStageIntegrability μ edges f) :
    (∫ A, rightAuxiliaryArrayTest f A ∂rightPinnedArrayReference N μ edges) =
      ∫ A, rightInterlacingArrayTest f A ∂rightPinnedArrayReference N μ edges := by
  rw [← integral_rightHistoryFlatten N μ edges, ← integral_rightHistoryFlatten N μ edges]
  simp_rw [rightAuxiliaryArrayTest_rightHistoryFlatten, rightInterlacingArrayTest_rightHistoryFlatten]
  exact integral_rightAuxiliaryHistory_eq_interlacing_aeTails μ edges f hEdges hInt

/-- Exact common-density marginal reduction at a fixed right-edge vector.
The prefactor is literally (45), and the auxiliary domain is literally (47).
The stagewise joint L¹ package remains explicit. -/
theorem integral_reflectedArrayDensity_eq_rightAuxiliary
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (x : Fin N → ℝ) (t : ℝ) (edges : ℕ → ℝ)
    (hEdges : MonotoneOn edges (Iio N)) (hInterior : ∀ k < N, edges k ∈ I.carrier)
    (hInt : RightHistoryStageIntegrability (volume.restrict I.carrier) edges
      (reflectedArrayTerminalFunctions p x t)) :
    (∫ A, reflectedArrayDensity p x t A
      ∂rightPinnedArrayReference N (volume.restrict I.carrier) edges) =
      reflectedArrayPrefactor C₀ N t * ∫ A,
        rightAuxiliaryArrayTest (reflectedArrayTerminalFunctions p x t) A
          ∂rightPinnedArrayReference N (volume.restrict I.carrier) edges := by
  have he : reflectedArrayDensity p x t =ᵐ[rightPinnedArrayReference N (volume.restrict I.carrier) edges]
      fun A => reflectedArrayPrefactor C₀ N t * rightInterlacingArrayTest (reflectedArrayTerminalFunctions p x t) A := by
    filter_upwards [rightPinnedArray_mem_carrier_ae I N edges hInterior] with A hA
    have hs : ReflectedArraySupport I A ↔ ReflectedArrayInterlaces A :=
      ⟨And.right, fun hi => ⟨hA, hi⟩⟩
    simp only [reflectedArrayDensity, reflectedArrayDeterminantDensity, hs, rightInterlacingArrayTest]
  rw [integral_congr_ae he, integral_const_mul,
    ← integral_rightAuxiliaryArray_eq_interlacing (volume.restrict I.carrier) edges
      (reflectedArrayTerminalFunctions p x t) hEdges hInt]

theorem ReflectedArrayInterlaces.rightAuxiliary {N : ℕ} {A : ReflectedArray N}
    (hA : ReflectedArrayInterlaces A) : ReflectedArrayRightAuxiliary A := by
  intro m hm hmN j
  exact ((hA m hm hmN) j).1.le

theorem measurableSet_reflectedArrayInterlaces (N : ℕ) :
    MeasurableSet {A : ReflectedArray N | ReflectedArrayInterlaces A} := by
  change MeasurableSet {A : ReflectedArray N | ∀ m : ℕ, 1 ≤ m → m < N →
    ∀ i : Fin m, reflectedArrayRow A (m + 1) i.castSucc < reflectedArrayRow A m i ∧
      reflectedArrayRow A m i ≤ reflectedArrayRow A (m + 1) i.succ}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun i =>
      (measurableSet_lt (measurable_reflectedArrayRow (m + 1) i.castSucc)
        (measurable_reflectedArrayRow m i)).inter
      (measurableSet_le (measurable_reflectedArrayRow m i)
        (measurable_reflectedArrayRow (m + 1) i.succ))

theorem rightInterlacingHistoryTest_eq_indicator_auxiliary (m : ℕ) (f : Fin m → ℝ → ℝ) :
    rightInterlacingHistoryTest m f =
      {h | ReflectedArrayInterlaces (rightHistoryFlatten m h)}.indicator
        (rightAuxiliaryHistoryTest m f) := by
  funext h
  rw [rightInterlacingHistoryTest, rightInterlacingHistoryDensity_eq_arrayIndicator]
  by_cases hi : ReflectedArrayInterlaces (rightHistoryFlatten m h)
  · rw [indicator_of_mem hi, rightAuxiliaryHistoryTest, rightAuxiliaryHistoryDensity_eq_arrayIndicator,
      ite_eq_left hi, ite_eq_left hi.rightAuxiliary]
  · rw [indicator_of_notMem hi, ite_eq_right hi, zero_mul]

/-- True-domain absolute integrability is inherited from the auxiliary-domain
test by a Borel indicator. No independent signed Fubini premise is necessary. -/
theorem integrable_rightInterlacingHistoryTest_of_auxiliary
    (m : ℕ) (f : Fin m → ℝ → ℝ) (μ : Measure ℝ) (edges : ℕ → ℝ)
    (hAux : Integrable (rightAuxiliaryHistoryTest m f) (rightArrayHistoryMeasure μ edges m)) :
    Integrable (rightInterlacingHistoryTest m f) (rightArrayHistoryMeasure μ edges m) := by
  rw [rightInterlacingHistoryTest_eq_indicator_auxiliary]
  exact hAux.indicator ((measurableSet_reflectedArrayInterlaces m).preimage (measurable_rightHistoryFlatten m))

/-- Only one-sided joint L¹ tests remain once scalar moments are known:
the true-domain tests are proved by the preceding Borel restriction. -/
theorem rightHistoryStageIntegrability_of_moments_auxiliary
    (I : Interval) (edges : ℕ → ℝ) {N : ℕ} (f : Fin N → ℝ → ℝ)
    (hMoments : ∀ i, PolynomialWeightIntegrable I (f i))
    (hEdges : ∀ k < N, edges k ∈ I.carrier)
    (hAux : ∀ m d : ℕ, m + d = N → ∀ e : Fin m ↪ Fin N,
      Integrable (rightAuxiliaryHistoryTest m
        (fun i => iteratedLowerTail (volume.restrict I.carrier) d (f (e i))))
        (rightArrayHistoryMeasure (volume.restrict I.carrier) edges m)) :
    RightHistoryStageIntegrability (volume.restrict I.carrier) edges f := by
  apply rightHistoryStageIntegrability_of_moments I edges f hMoments hEdges
  intro m d hsum e
  exact ⟨hAux m d hsum e, integrable_rightInterlacingHistoryTest_of_auxiliary _ _ _ _ (hAux m d hsum e)⟩

/-- Scalar-product counterpart of the one-sided row contraction, valid also
for a row of size one. It is used for absolute-integrability induction. -/
theorem integral_rightGrowingRow_auxiliary_product {m : ℕ} (x : Fin m → ℝ)
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (g : Fin (m + 1) → ℝ → ℝ) (hg : ∀ j : Fin m, IntegrableOn (g j.castSucc) (Iio (x j)) μ)
    (B : ℝ) :
    Integrable (fun y : Fin (m + 1) → ℝ =>
      if ∀ j : Fin m, y j.castSucc ≤ x j then ∏ k, g k (y k) else 0) (rightGrowingRowMeasure μ B m) ∧
    (∫ y : Fin (m + 1) → ℝ,
      (if ∀ j : Fin m, y j.castSucc ≤ x j then ∏ k, g k (y k) else 0)
        ∂rightGrowingRowMeasure μ B m) =
      g (Fin.last m) B * ∏ j : Fin m, lowerTailIntegral μ (g j.castSucc) (x j) := by
  let ν : Fin (m + 1) → Measure ℝ := Fin.lastCases (Measure.dirac B) (fun _ : Fin m => μ)
  have : ∀ k, SigmaFinite (ν k) := by
    intro k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simpa only [ν, Fin.lastCases_last] using inferInstanceAs (SigmaFinite (Measure.dirac B))
    · simpa only [ν, Fin.lastCases_castSucc] using inferInstanceAs (SigmaFinite μ)
  let G : Fin (m + 1) → ℝ → ℝ := Fin.lastCases (motive := fun _ => ℝ → ℝ)
    (g (Fin.last m)) (fun j : Fin m => fun u => if u ≤ x j then g j.castSucc u else 0)
  have hG : ∀ k, Integrable (G k) (ν k) := by
    intro k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simpa only [G, ν, Fin.lastCases_last] using
        (integrable_dirac (by simp) : Integrable (g (Fin.last m)) (Measure.dirac B))
    · have hj : IntegrableOn (g j.castSucc) (Iic (x j)) μ :=
        (integrableOn_congr_set_ae Iio_ae_eq_Iic).mp (hg j)
      simpa only [G, ν, Fin.lastCases_castSucc, Set.indicator_apply, mem_Iic] using!
        hj.integrable_indicator measurableSet_Iic
  have he : (fun y : Fin (m + 1) → ℝ =>
      if ∀ j : Fin m, y j.castSucc ≤ x j then ∏ k, g k (y k) else 0) =
      fun y => ∏ k, G k (y k) := by
    funext y
    by_cases hx : ∀ j : Fin m, y j.castSucc ≤ x j
    · rw [ite_eq_left hx]
      apply Finset.prod_congr rfl
      intro k _
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp only [G, Fin.lastCases_last]
      · simp only [G, Fin.lastCases_castSucc, ite_eq_left (hx j)]
    · rw [ite_eq_right hx]
      obtain ⟨j, hj⟩ := not_forall.mp hx
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j.castSucc)
        (by simp only [G, Fin.lastCases_castSucc, ite_eq_right hj])
  have hc (j : Fin m) : (∫ u, G j.castSucc u ∂ν j.castSucc) =
      lowerTailIntegral μ (g j.castSucc) (x j) := by
    simp only [G, ν, Fin.lastCases_castSucc]
    change (∫ u, (Iic (x j)).indicator (g j.castSucc) u ∂μ) = _
    rw [integral_indicator measurableSet_Iic, integral_Iic_eq_integral_Iio]
    rfl
  constructor
  · rw [he]
    exact Integrable.fintype_prod hG
  · rw [he]
    change (∫ y : Fin (m + 1) → ℝ, ∏ k, G k (y k) ∂Measure.pi ν) = _
    rw [integral_fintype_prod_eq_prod, Fin.prod_univ_castSucc]
    simp_rw [hc]
    simp only [G, ν, Fin.lastCases_last, integral_dirac]
    rw [mul_comm]

def rightAuxiliaryHistoryProduct (m : ℕ) (g : Fin m → ℝ → ℝ) (h : RightArrayHistory m) : ℝ :=
  rightAuxiliaryHistoryDensity m h * ∏ j : Fin m, g j (rightArrayHistoryTop m h j)

theorem rightAuxiliaryHistoryDensity_nonnegative (m : ℕ) (h : RightArrayHistory m) :
    0 ≤ rightAuxiliaryHistoryDensity m h := by
  rw [rightAuxiliaryHistoryDensity_eq_arrayIndicator]
  split_ifs <;> norm_num

theorem measurable_rightArrayHistoryTop (m : ℕ) : Measurable (rightArrayHistoryTop m) := by
  cases m with
  | zero => exact measurable_const
  | succ m => exact measurable_snd

theorem measurableSet_reflectedArrayRightAuxiliary (N : ℕ) :
    MeasurableSet {A : ReflectedArray N | ReflectedArrayRightAuxiliary A} := by
  change MeasurableSet {A : ReflectedArray N | ∀ m : ℕ, 1 ≤ m → m < N →
    ∀ j : Fin m, reflectedArrayRow A (m + 1) j.castSucc ≤ reflectedArrayRow A m j}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun j =>
      measurableSet_le (measurable_reflectedArrayRow (m + 1) j.castSucc) (measurable_reflectedArrayRow m j)

theorem measurable_rightAuxiliaryHistoryDensity (m : ℕ) : Measurable (rightAuxiliaryHistoryDensity m) := by
  have he : rightAuxiliaryHistoryDensity m = fun h =>
      if ReflectedArrayRightAuxiliary (rightHistoryFlatten m h) then (1 : ℝ) else 0 := by
    funext h
    exact rightAuxiliaryHistoryDensity_eq_arrayIndicator m h
  rw [he]
  exact measurable_const.ite
    ((measurableSet_reflectedArrayRightAuxiliary m).preimage (measurable_rightHistoryFlatten m)) measurable_const

theorem rightAuxiliaryHistoryProduct_succ (m : ℕ) (g : Fin (m + 1) → ℝ → ℝ) :
    rightAuxiliaryHistoryProduct (m + 1) g =
      fun z : RightArrayHistory m × (Fin (m + 1) → ℝ) =>
        rightAuxiliaryHistoryDensity m z.1 *
          (if ∀ j : Fin m, z.2 j.castSucc ≤ rightArrayHistoryTop m z.1 j then ∏ k, g k (z.2 k) else 0) := by
  funext z
  cases m with
  | zero => simp [rightAuxiliaryHistoryProduct, rightAuxiliaryHistoryDensity, rightArrayHistoryTop]
  | succ n =>
    dsimp only [rightAuxiliaryHistoryProduct, rightAuxiliaryHistoryDensity, rightArrayHistoryTop]
    by_cases h : ∀ j : Fin (n + 1), z.2 j.castSucc ≤ z.1.2 j
    · simp [RightColumnBoundsWeak, h]
    · simp [RightColumnBoundsWeak, h]

/-- Positive scalar-product induction gives actual joint L¹ from scalar tail
bounds alone. Independent columns are used only after their absolute
integrability has been proved. -/
theorem integrable_rightAuxiliaryHistoryProduct_tailFamily
    (I : Interval) (edges : ℕ → ℝ) {N : ℕ} (ψ : ℕ → Fin N → ℝ → ℝ)
    (hψnonneg : ∀ d ≤ N, ∀ i u, 0 ≤ ψ d i u)
    (hψmeas : ∀ d ≤ N, ∀ i, Measurable (ψ d i))
    (hNext : ∀ d < N, ∀ i, ψ (d + 1) i = lowerTailIntegral (volume.restrict I.carrier) (ψ d i))
    (hTail : ∀ d ≤ N, ∀ i b, b ∈ I.carrier → IntegrableOn (ψ d i) (Iio b) (volume.restrict I.carrier))
    (hEdges : ∀ k < N, edges k ∈ I.carrier) :
    ∀ m d : ℕ, m + d ≤ N → ∀ label : Fin m → Fin N,
      Integrable (rightAuxiliaryHistoryProduct m (fun j => ψ d (label j)))
        (rightArrayHistoryMeasure (volume.restrict I.carrier) edges m) := by
  intro m
  induction m with
  | zero =>
    intro d hmd label
    have he : rightAuxiliaryHistoryProduct 0 (fun j => ψ d (label j)) = (fun _ : Unit => (1 : ℝ)) := by
      funext h
      simp [rightAuxiliaryHistoryProduct, rightAuxiliaryHistoryDensity]
    rw [he]
    exact (integrable_const (1 : ℝ) : Integrable (fun _ : Unit => (1 : ℝ)) (Measure.dirac ()))
  | succ m ih =>
    intro d hmd label
    let μ := volume.restrict I.carrier
    let ν := rightArrayHistoryMeasure μ edges m
    let κ := rightGrowingRowMeasure μ (edges m) m
    let X := rightArrayHistoryTop m
    let ρ := rightAuxiliaryHistoryDensity m
    let Φ : RightArrayHistory m × (Fin (m + 1) → ℝ) → ℝ := fun z => ρ z.1 *
      (if ∀ j : Fin m, z.2 j.castSucc ≤ X z.1 j then ∏ k, ψ d (label k) (z.2 k) else 0)
    rw [rightAuxiliaryHistoryProduct_succ]
    change Integrable Φ (ν.prod κ)
    have hBound : MeasurableSet {z : RightArrayHistory m × (Fin (m + 1) → ℝ) |
        ∀ j : Fin m, z.2 j.castSucc ≤ X z.1 j} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le
        ((measurable_pi_apply j.castSucc).comp measurable_snd)
        (((measurable_pi_apply j).comp (measurable_rightArrayHistoryTop m)).comp measurable_fst)
    have hΦ : Measurable Φ := by
      apply ((measurable_rightAuxiliaryHistoryDensity m).comp measurable_fst).mul
      exact (Finset.measurable_prod _ (fun k _ => (hψmeas d (by omega) (label k)).comp
        ((measurable_pi_apply k).comp measurable_snd))).ite hBound measurable_const
    apply (integrable_prod_iff hΦ.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [rightArrayHistoryTop_mem_carrier_ae I m edges
        (fun k hk => hEdges k (by omega))] with h hh
      exact (integral_rightGrowingRow_auxiliary_product (X h) μ (fun k => ψ d (label k))
        (fun j => hTail d (by omega) (label j.castSucc) (X h j) (hh j)) (edges m)).1.const_mul (ρ h)
    · have hOuter : (fun h : RightArrayHistory m => ∫ y, ‖Φ (h, y)‖ ∂κ) =ᵐ[ν]
          (fun h => ψ d (label (Fin.last m)) (edges m) *
            rightAuxiliaryHistoryProduct m (fun j => ψ (d + 1) (label j.castSucc)) h) := by
        filter_upwards [rightArrayHistoryTop_mem_carrier_ae I m edges
          (fun k hk => hEdges k (by omega))] with h hh
        have hnorm : (fun y : Fin (m + 1) → ℝ => ‖Φ (h, y)‖) =
            (fun y => ρ h * (if ∀ j : Fin m, y j.castSucc ≤ X h j then
              ∏ k, ψ d (label k) (y k) else 0)) := by
          funext y
          apply Real.norm_of_nonneg
          apply mul_nonneg (rightAuxiliaryHistoryDensity_nonnegative m h)
          split_ifs
          · exact Finset.prod_nonneg (fun k _ => hψnonneg d (by omega) (label k) (y k))
          · exact le_refl 0
        rw [hnorm, integral_const_mul,
          (integral_rightGrowingRow_auxiliary_product (X h) μ (fun k => ψ d (label k))
            (fun j => hTail d (by omega) (label j.castSucc) (X h j) (hh j)) (edges m)).2]
        have he (j : Fin m) : lowerTailIntegral μ (ψ d (label j.castSucc)) (X h j) =
            ψ (d + 1) (label j.castSucc) (X h j) := by
          rw [hNext d (by omega) (label j.castSucc)]
        simp_rw [he]
        dsimp only [rightAuxiliaryHistoryProduct, X, ρ]
        ring
      exact ((ih (d + 1) (by omega) (fun j => label j.castSucc)).const_mul
        (ψ d (label (Fin.last m)) (edges m))).congr hOuter.symm

theorem measurable_lowerTailIntegral (μ : Measure ℝ) [SigmaFinite μ]
    (f : ℝ → ℝ) (hf : Measurable f) : Measurable (lowerTailIntegral μ f) := by
  have hm : Measurable (fun p : ℝ × ℝ => if p.2 < p.1 then f p.2 else 0) :=
    (hf.comp measurable_snd).ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
  have hi := hm.stronglyMeasurable.integral_prod_right' (ν := μ)
  have he : lowerTailIntegral μ f = fun x : ℝ => ∫ y, if y < x then f y else 0 ∂μ := by
    funext x
    rw [lowerTailIntegral, ← integral_indicator measurableSet_Iio]
    simp only [Set.indicator_apply, mem_Iio]
  rw [he]
  exact hi.measurable

theorem measurable_iteratedLowerTail (μ : Measure ℝ) [SigmaFinite μ]
    (f : ℝ → ℝ) (hf : Measurable f) (d : ℕ) : Measurable (iteratedLowerTail μ d f) := by
  induction d with
  | zero => exact hf
  | succ d ih => rw [iteratedLowerTail_succ]; exact measurable_lowerTailIntegral μ _ ih

theorem iteratedLowerTail_nonnegative (μ : Measure ℝ) (f : ℝ → ℝ)
    (hf : ∀ u, 0 ≤ f u) (d : ℕ) : ∀ u, 0 ≤ iteratedLowerTail μ d f u := by
  induction d with
  | zero => exact hf
  | succ d ih =>
    intro u
    rw [iteratedLowerTail_succ]
    exact integral_nonneg (fun y => ih y)

theorem PolynomialWeightIntegrable.norm_of_measurable {I : Interval} {f : ℝ → ℝ}
    (hMoments : PolynomialWeightIntegrable I f) (hf : Measurable f) :
    PolynomialWeightIntegrable I (fun u => ‖f u‖) := by
  intro d
  apply (hMoments d).norm.mono' ((measurable_id.pow_const d).mul hf.norm).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro u
  change ‖u ^ d * ‖f u‖‖ ≤ ‖u ^ d * f u‖
  simp only [norm_mul, norm_norm, le_refl]

theorem norm_iteratedLowerTail_le (I : Interval) (f : ℝ → ℝ) (hf : Measurable f)
    (hMoments : PolynomialWeightIntegrable I f) (d : ℕ) :
    ∀ u ∈ I.carrier, ‖iteratedLowerTail (volume.restrict I.carrier) d f u‖ ≤
      iteratedLowerTail (volume.restrict I.carrier) d (fun v => ‖f v‖) u := by
  have hAbs := hMoments.norm_of_measurable hf
  induction d with
  | zero => intro u hu; rfl
  | succ d ih =>
    intro u hu
    rw [iteratedLowerTail_succ, iteratedLowerTail_succ]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono_ae
      (iteratedLowerTail_integrableOn_tail I f hMoments d u hu).norm
      (iteratedLowerTail_integrableOn_tail I (fun v => ‖f v‖) hAbs d u hu)
    filter_upwards [ae_restrict_of_ae (ae_restrict_mem I.measurableSet_carrier
      (μ := (volume : Measure ℝ)))] with v hv
    exact ih v hv

theorem integrable_rightAuxiliaryHistoryProduct_of_moments
    (I : Interval) (edges : ℕ → ℝ) {N : ℕ} (f : Fin N → ℝ → ℝ)
    (hf : ∀ i, Measurable (f i)) (hMoments : ∀ i, PolynomialWeightIntegrable I (f i))
    (hEdges : ∀ k < N, edges k ∈ I.carrier) :
    ∀ m d : ℕ, m + d ≤ N → ∀ label : Fin m → Fin N,
      Integrable (rightAuxiliaryHistoryProduct m
        (fun j => iteratedLowerTail (volume.restrict I.carrier) d (fun u => ‖f (label j) u‖)))
        (rightArrayHistoryMeasure (volume.restrict I.carrier) edges m) := by
  apply integrable_rightAuxiliaryHistoryProduct_tailFamily I edges
    (fun d i => iteratedLowerTail (volume.restrict I.carrier) d (fun u => ‖f i u‖))
  · intro d hd i u
    exact iteratedLowerTail_nonnegative _ _ (fun v => norm_nonneg _) d u
  · intro d hd i
    exact measurable_iteratedLowerTail _ _ (hf i).norm d
  · intro d hd i
    exact iteratedLowerTail_succ _ d _
  · intro d hd i b hb
    exact iteratedLowerTail_integrableOn_tail I _ ((hMoments i).norm_of_measurable (hf i)) d b hb
  · exact hEdges

/-- Actual one-sided joint determinant L¹, proved from scalar polynomial
moments by domination with the nonnegative product induction. -/
theorem integrable_rightAuxiliaryHistoryTest_of_measurable_moments
    (I : Interval) (edges : ℕ → ℝ) {N : ℕ} (f : Fin N → ℝ → ℝ)
    (hf : ∀ i, Measurable (f i)) (hMoments : ∀ i, PolynomialWeightIntegrable I (f i))
    (hEdges : ∀ k < N, edges k ∈ I.carrier)
    (m d : ℕ) (hmd : m + d ≤ N) (e : Fin m ↪ Fin N) :
    Integrable (rightAuxiliaryHistoryTest m (fun i => iteratedLowerTail (volume.restrict I.carrier) d (f (e i))))
      (rightArrayHistoryMeasure (volume.restrict I.carrier) edges m) := by
  let μ := volume.restrict I.carrier
  let g : Fin m → ℝ → ℝ := fun i => iteratedLowerTail μ d (f (e i))
  have hgMeas : Measurable (rightAuxiliaryHistoryTest m g) := by
    change Measurable (fun h => rightAuxiliaryHistoryDensity m h *
      (Matrix.of (fun i j : Fin m => g i (rightArrayHistoryTop m h j))).det)
    apply (measurable_rightAuxiliaryHistoryDensity m).mul
    simp_rw [Matrix.det_apply', Matrix.of_apply]
    apply Finset.measurable_sum
    intro σ _
    apply measurable_const.mul
    exact Finset.measurable_prod _ (fun j _ =>
      (measurable_iteratedLowerTail μ (f (e (σ j))) (hf _) d).comp
        ((measurable_pi_apply j).comp (measurable_rightArrayHistoryTop m)))
  have hmaj : Integrable (fun h : RightArrayHistory m => ∑ σ : Equiv.Perm (Fin m),
      rightAuxiliaryHistoryProduct m (fun j =>
        iteratedLowerTail μ d (fun u => ‖f (e (σ j)) u‖)) h)
      (rightArrayHistoryMeasure μ edges m) := by
    apply integrable_finsetSum
    intro σ _
    exact integrable_rightAuxiliaryHistoryProduct_of_moments I edges f hf hMoments hEdges
      m d hmd (fun j => e (σ j))
  apply hmaj.mono' hgMeas.aestronglyMeasurable
  filter_upwards [rightArrayHistoryTop_mem_carrier_ae I m edges
    (fun k hk => hEdges k (by omega))] with h hh
  change ‖rightAuxiliaryHistoryDensity m h *
    (Matrix.of (fun i j : Fin m => g i (rightArrayHistoryTop m h j))).det‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (rightAuxiliaryHistoryDensity_nonnegative m h)]
  refine (mul_le_mul_of_nonneg_left (norm_det_le_sum_permutation_products _)
    (rightAuxiliaryHistoryDensity_nonnegative m h)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  apply mul_le_mul_of_nonneg_left _ (rightAuxiliaryHistoryDensity_nonnegative m h)
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j _
  exact norm_iteratedLowerTail_le I (f (e (σ j))) (hf _) (hMoments _) d _ (hh j)

/-- The complete stagewise analytic package is discharged from scalar
measurability, polynomial absolute moments, and interior fixed edges. -/
theorem rightHistoryStageIntegrability_of_measurable_moments
    (I : Interval) (edges : ℕ → ℝ) {N : ℕ} (f : Fin N → ℝ → ℝ)
    (hf : ∀ i, Measurable (f i)) (hMoments : ∀ i, PolynomialWeightIntegrable I (f i))
    (hEdges : ∀ k < N, edges k ∈ I.carrier) :
    RightHistoryStageIntegrability (volume.restrict I.carrier) edges f := by
  apply rightHistoryStageIntegrability_of_moments_auxiliary I edges f hMoments hEdges
  intro m d hsum e
  exact integrable_rightAuxiliaryHistoryTest_of_measurable_moments I edges f hf hMoments hEdges
    m d (by omega) e

theorem measurable_intervalIndicator_of_continuousOn (I : Interval) (f : ℝ → ℝ)
    (hf : ContinuousOn f I.carrier) : Measurable (I.carrier.indicator f) := by
  have h := hf.measurable_piecewise (g := fun _ : ℝ => (0 : ℝ)) continuousOn_const I.measurableSet_carrier
  simpa only [Set.piecewise, Set.indicator] using! h

theorem PolynomialWeightIntegrable.indicator_self {I : Interval} {f : ℝ → ℝ}
    (hMoments : PolynomialWeightIntegrable I f) :
    PolynomialWeightIntegrable I (I.carrier.indicator f) := by
  intro d
  apply (hMoments d).congr_fun _ I.measurableSet_carrier
  intro u hu
  change u ^ d * f u = u ^ d * I.carrier.indicator f u
  rw [Set.indicator_of_mem hu]

theorem iteratedLowerTail_congr_on (I : Interval) (f g : ℝ → ℝ) (hfg : EqOn f g I.carrier)
    (d : ℕ) : EqOn (iteratedLowerTail (volume.restrict I.carrier) d f)
      (iteratedLowerTail (volume.restrict I.carrier) d g) I.carrier := by
  induction d with
  | zero => exact hfg
  | succ d ih =>
    intro b hb
    rw [iteratedLowerTail_succ, iteratedLowerTail_succ,
      lowerTailIntegral_restrict_eq_leftIntegral, lowerTailIntegral_restrict_eq_leftIntegral]
    exact leftIntegral_congr_on I ih 1 b hb

theorem rightAuxiliaryHistoryTest_congr_on (I : Interval) (edges : ℕ → ℝ) (m : ℕ)
    (f g : Fin m → ℝ → ℝ) (hfg : ∀ i, EqOn (f i) (g i) I.carrier)
    (hEdges : ∀ k < m, edges k ∈ I.carrier) :
    rightAuxiliaryHistoryTest m f =ᵐ[rightArrayHistoryMeasure (volume.restrict I.carrier) edges m]
      rightAuxiliaryHistoryTest m g := by
  filter_upwards [rightArrayHistoryTop_mem_carrier_ae I m edges hEdges] with h hh
  unfold rightAuxiliaryHistoryTest
  apply congrArg (fun a : ℝ => rightAuxiliaryHistoryDensity m h * a)
  apply congrArg Matrix.det
  funext i j
  exact hfg i (hh j)

/-- Interior continuity gives a measurable zero extension, so no global
regularity of arbitrarily specified off-interval kernel values is required.
All stagewise signed Fubini bounds are conclusions of this theorem. -/
theorem rightHistoryStageIntegrability_of_local_scalar_bounds
    (I : Interval) (edges : ℕ → ℝ) {N : ℕ} (f : Fin N → ℝ → ℝ)
    (hCont : ∀ i, ContinuousOn (f i) I.carrier)
    (hMoments : ∀ i, PolynomialWeightIntegrable I (f i))
    (hEdges : ∀ k < N, edges k ∈ I.carrier) :
    RightHistoryStageIntegrability (volume.restrict I.carrier) edges f := by
  let g : Fin N → ℝ → ℝ := fun i => I.carrier.indicator (f i)
  have hgMeas : ∀ i, Measurable (g i) := fun i =>
    measurable_intervalIndicator_of_continuousOn I (f i) (hCont i)
  have hgMom : ∀ i, PolynomialWeightIntegrable I (g i) := fun i => (hMoments i).indicator_self
  have hgInt := rightHistoryStageIntegrability_of_measurable_moments I edges g hgMeas hgMom hEdges
  apply rightHistoryStageIntegrability_of_moments_auxiliary I edges f hMoments hEdges
  intro m d hsum e
  have heq : ∀ i : Fin m, EqOn (iteratedLowerTail (volume.restrict I.carrier) d (g (e i)))
      (iteratedLowerTail (volume.restrict I.carrier) d (f (e i))) I.carrier := by
    intro i
    apply iteratedLowerTail_congr_on I _ _ _ d
    intro u hu
    exact Set.indicator_of_mem hu (f (e i))
  exact (hgInt.stages m d hsum e).1.congr
    (rightAuxiliaryHistoryTest_congr_on I edges m _ _ heq (fun k hk => hEdges k (by omega)))

/-- The actual terminal Ψ functions meet the finite-array analytic package
under the existing named scalar derivative estimates. -/
theorem rightHistoryStageIntegrability_reflectedTerminal
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hBounds : ReflectedStartDerivativeBounds p) (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier)
    (t : ℝ) (ht : 0 < t) (edges : ℕ → ℝ) (hEdges : ∀ k < N, edges k ∈ I.carrier) :
    RightHistoryStageIntegrability (volume.restrict I.carrier) edges (reflectedArrayTerminalFunctions p x t) := by
  have hScalar (i : Fin N) :
      PolynomialWeightIntegrable I (reflectedArrayTerminalFunctions p x t i) ∧
      ContinuousOn (reflectedArrayTerminalFunctions p x t i) I.carrier := by
    have hN : 1 ≤ N := by have := i.isLt; omega
    have h := hBounds N (N - (i.val + 1)) hN le_rfl t ht (x i) (hx i)
    have heq : reflectedArrayTerminalFunctions p x t i =
        levelStartDerivative p N (N - (i.val + 1)) t (x i) := by
      funext y
      exact reflectedArrayTerminalFunctions_eq_derivative p x t i y
    rw [heq]
    exact h
  exact rightHistoryStageIntegrability_of_local_scalar_bounds I edges _
    (fun i => (hScalar i).2) (fun i => (hScalar i).1) hEdges

/-- Complete fixed-right-edge common-density reduction for Proposition 4.4:
all finite cancellation, coordinate pushforward and stagewise signed Fubini
requirements are proved from the named scalar derivative bounds. -/
theorem integral_reflectedArrayDensity_eq_rightAuxiliary_of_startDerivativeBounds
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hBounds : ReflectedStartDerivativeBounds p) (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier)
    (t : ℝ) (ht : 0 < t) (edges : ℕ → ℝ)
    (hEdges : MonotoneOn edges (Iio N)) (hInterior : ∀ k < N, edges k ∈ I.carrier) :
    (∫ A, reflectedArrayDensity p x t A
      ∂rightPinnedArrayReference N (volume.restrict I.carrier) edges) =
      reflectedArrayPrefactor C₀ N t * ∫ A,
        rightAuxiliaryArrayTest (reflectedArrayTerminalFunctions p x t) A
          ∂rightPinnedArrayReference N (volume.restrict I.carrier) edges :=
  integral_reflectedArrayDensity_eq_rightAuxiliary p x t edges hEdges hInterior
    (rightHistoryStageIntegrability_reflectedTerminal p hBounds x hx t ht edges hInterior)

/-- Size-one auxiliary history is evaluation at its fixed edge. -/
theorem integral_rightAuxiliaryHistoryTest_one (μ : Measure ℝ) [SigmaFinite μ]
    [NullSingletonClass μ] (edges : ℕ → ℝ) (g : Fin 1 → ℝ → ℝ)
    (hg : Integrable (rightAuxiliaryHistoryTest 1 g) (rightArrayHistoryMeasure μ edges 1)) :
    (∫ h, rightAuxiliaryHistoryTest 1 g h ∂rightArrayHistoryMeasure μ edges 1) = g 0 (edges 0) := by
  have hr := integral_rightGrowingRow_auxiliary_product (fun i : Fin 0 => Fin.elim0 i) μ g
    (fun j => Fin.elim0 j) (edges 0)
  have he : (fun y : Fin 1 → ℝ =>
      if ∀ j : Fin 0, y j.castSucc ≤ (Fin.elim0 j : ℝ) then ∏ k, g k (y k) else 0) =
      (fun y => g 0 (y 0)) := by
    funext y
    simp
  have hv : (∫ y : Fin 1 → ℝ, g 0 (y 0) ∂rightGrowingRowMeasure μ (edges 0) 0) =
      g 0 (edges 0) := by
    simpa only [he, Fin.prod_univ_zero, mul_one, Fin.last_zero] using! hr.2
  change (∫ h : Unit × (Fin 1 → ℝ),
    1 * (Matrix.of (fun i j : Fin 1 => g i (h.2 j))).det
      ∂(Measure.dirac ()).prod (rightGrowingRowMeasure μ (edges 0) 0)) = _
  have hgg : (fun h : Unit × (Fin 1 → ℝ) =>
      1 * (Matrix.of (fun i j : Fin 1 => g i (h.2 j))).det) = fun h => g 0 (h.2 0) := by
    funext h
    simp
  have hg' : Integrable (fun h : Unit × (Fin 1 → ℝ) =>
      1 * (Matrix.of (fun i j : Fin 1 => g i (h.2 j))).det)
      ((Measure.dirac ()).prod (rightGrowingRowMeasure μ (edges 0) 0)) := hg
  rw [hgg] at hg'
  rw [hgg, integral_prod _ hg']
  simp only [integral_dirac, hv]

set_option maxHeartbeats 1000000 in
/-- Explicit primitive-column determinant obtained by successive integrations
of the source's right auxiliary domain. This is the algebraic evaluation
following (47), and retains all finite sizes including the empty array. -/
theorem integral_rightAuxiliaryHistory_primitiveDet
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (edges : ℕ → ℝ) {N : ℕ} (f : Fin N → ℝ → ℝ)
    (hInt : RightHistoryStageIntegrability μ edges f) :
    ∀ m d : ℕ, m + d = N → ∀ e : Fin m ↪ Fin N,
      (∫ h, rightAuxiliaryHistoryTest m (fun i => iteratedLowerTail μ d (f (e i))) h
        ∂rightArrayHistoryMeasure μ edges m) =
      (Matrix.of (fun i j : Fin m =>
        iteratedLowerTail μ (d + (m - (j.val + 1))) (f (e i)) (edges j.val))).det := by
  intro m
  induction m with
  | zero =>
    intro d hsum e
    simp [rightAuxiliaryHistoryTest, rightAuxiliaryHistoryDensity, rightArrayHistoryMeasure]
  | succ m ih =>
    intro d hsum e
    cases m with
    | zero =>
      rw [integral_rightAuxiliaryHistoryTest_one μ edges _ (hInt.stages 1 d hsum e).1]
      simp
    | succ n =>
      let F : Fin (n + 2) → ℝ → ℝ := fun i => iteratedLowerTail μ d (f (e i))
      let ν := rightArrayHistoryMeasure μ edges (n + 1)
      let X := rightArrayHistoryTop (n + 1)
      let ρ := rightAuxiliaryHistoryDensity (n + 1)
      have hFunction (r : Fin (n + 2)) :
          (fun i : Fin (n + 1) => lowerTailIntegral μ (F (r.succAbove i))) =
          (fun i : Fin (n + 1) => iteratedLowerTail μ (d + 1)
            (f (((Fin.succAboveEmb r).trans e) i))) := by
        funext i
        rw [iteratedLowerTail_succ]
        rfl
      have hCof (r : Fin (n + 2)) : Integrable (fun h => ρ h *
          (Matrix.of (fun i j : Fin (n + 1) =>
            lowerTailIntegral μ (F (r.succAbove i)) (X h j))).det) ν := by
        change Integrable (rightAuxiliaryHistoryTest (n + 1)
          (fun i => lowerTailIntegral μ (F (r.succAbove i)))) ν
        rw [hFunction]
        exact (hInt.stages (n + 1) (d + 1) (by omega) ((Fin.succAboveEmb r).trans e)).1
      have hJoint : Integrable (fun z : RightArrayHistory (n + 1) × (Fin (n + 2) → ℝ) =>
          ρ z.1 * rightAuxiliaryStep (X z.1) F z.2)
          (ν.prod (Measure.pi (rightPinnedRowMeasures n μ (edges (n + 1))))) := by
        have h := (hInt.stages (n + 2) d hsum e).1
        simpa only [rightAuxiliaryHistoryTest_succ_succ, rightArrayHistoryMeasure_succ_succ] using! h
      rw [rightAuxiliaryHistoryTest_succ_succ, rightArrayHistoryMeasure_succ_succ]
      change (∫ z, ρ z.1 * rightAuxiliaryStep (X z.1) F z.2
        ∂ν.prod (Measure.pi (rightPinnedRowMeasures n μ (edges (n + 1))))) = _
      rw [integral_prod _ hJoint]
      have hInner : (fun h => ∫ y, ρ h * rightAuxiliaryStep (X h) F y
          ∂Measure.pi (rightPinnedRowMeasures n μ (edges (n + 1)))) =ᵐ[ν]
          (fun h => ρ h * lastColumnBorderDet (fun i => lowerTailIntegral μ (F i))
            (fun i => F i (edges (n + 1))) (X h)) := by
        filter_upwards [hInt.tails n d hsum e] with h hh
        rw [integral_const_mul, integral_rightAuxiliaryStep (X h) μ F hh (edges (n + 1))]
      rw [integral_congr_ae hInner,
        (integral_density_lastColumnBorderDet ν ρ X
          (fun i => lowerTailIntegral μ (F i)) (fun i => F i (edges (n + 1))) hCof).2]
      conv_rhs => rw [Matrix.det_succ_column _ (Fin.last (n + 1))]
      apply Finset.sum_congr rfl
      intro r _
      simp only [Matrix.of_apply, Fin.val_last, Matrix.submatrix, Fin.succAbove_last]
      have hcof : (∫ h, ρ h * (Matrix.of (fun i j : Fin (n + 1) =>
          lowerTailIntegral μ (F (r.succAbove i)) (X h j))).det ∂ν) =
          (Matrix.of (fun i j : Fin (n + 1) =>
            iteratedLowerTail μ (d + (n + 2 - (j.castSucc.val + 1)))
              (f (e (r.succAbove i))) (edges j.castSucc.val))).det := by
        change (∫ h, rightAuxiliaryHistoryTest (n + 1)
          (fun i => lowerTailIntegral μ (F (r.succAbove i))) h ∂ν) = _
        rw [hFunction, ih (d + 1) (by omega) ((Fin.succAboveEmb r).trans e)]
        apply congrArg Matrix.det
        funext i j
        have hj := j.isLt
        change j.val < n + 1 at hj
        have hd : d + 1 + (n + 1 - (j.val + 1)) =
            d + (n + 2 - (j.castSucc.val + 1)) := by
          simp only [Fin.val_castSucc]
          omega
        simp only [Matrix.of_apply, hd]
        rfl
      rw [hcof]
      simp only [F, Nat.sub_self, Nat.add_zero]


/-- Auxiliary-array evaluation in the convolution primitives (12). -/
theorem integral_rightAuxiliaryArray_primitiveDet
    (I : Interval) (edges : ℕ → ℝ) {N : ℕ} (f : Fin N → ℝ → ℝ)
    (hMoments : ∀ i, PolynomialWeightIntegrable I (f i))
    (hInterior : ∀ k < N, edges k ∈ I.carrier)
    (hInt : RightHistoryStageIntegrability (volume.restrict I.carrier) edges f) :
    (∫ A, rightAuxiliaryArrayTest f A
      ∂rightPinnedArrayReference N (volume.restrict I.carrier) edges) =
      (Matrix.of (fun i j : Fin N => leftIntegral I (N - (j.val + 1)) (f i) (edges j.val))).det := by
  rw [← integral_rightHistoryFlatten N (volume.restrict I.carrier) edges]
  simp_rw [rightAuxiliaryArrayTest_rightHistoryFlatten]
  have h := integral_rightAuxiliaryHistory_primitiveDet (volume.restrict I.carrier) edges f hInt
    N 0 (by omega) (Function.Embedding.refl _)
  simp only [iteratedLowerTail, Function.iterate_zero, Function.id_def,
    Function.Embedding.refl_apply, Nat.zero_add] at h
  rw [h]
  apply congrArg Matrix.det
  funext i j
  exact iteratedLowerTail_eq_leftIntegral I (f i) (hMoments i) _ (hInterior j.val j.isLt)

/-- Full fixed-right-edge marginal of the actual common signed density (45):
the columns have exactly the source primitive orders `N-j-1`, with the
source exponential and triangular sign prefactor unchanged. -/
theorem integral_reflectedArrayDensity_rightEdge_primitiveDet
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hBounds : ReflectedStartDerivativeBounds p) (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier)
    (t : ℝ) (ht : 0 < t) (edges : ℕ → ℝ)
    (hEdges : MonotoneOn edges (Iio N)) (hInterior : ∀ k < N, edges k ∈ I.carrier) :
    (∫ A, reflectedArrayDensity p x t A
      ∂rightPinnedArrayReference N (volume.restrict I.carrier) edges) =
      reflectedArrayPrefactor C₀ N t *
        (Matrix.of (fun i j : Fin N => leftIntegral I (N - (j.val + 1))
          (reflectedArrayTerminalFunctions p x t i) (edges j.val))).det := by
  rw [integral_reflectedArrayDensity_eq_rightAuxiliary_of_startDerivativeBounds
    p hBounds x hx t ht edges hEdges hInterior]
  congr 1
  apply integral_rightAuxiliaryArray_primitiveDet I edges _ _ hInterior
    (rightHistoryStageIntegrability_reflectedTerminal p hBounds x hx t ht edges hInterior)
  intro i
  have hN : 1 ≤ N := by have := i.isLt; omega
  have h := (hBounds N (N - (i.val + 1)) hN le_rfl t ht (x i) (hx i)).1
  have heq : reflectedArrayTerminalFunctions p x t i =
      levelStartDerivative p N (N - (i.val + 1)) t (x i) := by
    funext y
    exact reflectedArrayTerminalFunctions_eq_derivative p x t i y
  rwa [heq]


/-- A finite product of point masses is the point mass at the product point. -/
theorem measure_pi_dirac_real {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    (Measure.pi (fun i => Measure.dirac (z i))) = Measure.dirac z := by
  apply Measure.pi_eq
  intro s hs
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [Set.indicator_apply, Pi.one_apply, mem_univ_pi]
  by_cases h : ∀ i, z i ∈ s i
  · rw [ite_eq_left h]
    symm
    apply Finset.prod_eq_one
    intro i _
    exact Measure.dirac_apply_of_mem (h i)
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Measure.dirac_apply' _ (hs i)]
    exact Set.indicator_of_notMem hi _

def pinnedPiFactor {ι : Type*} (μ : ι → Measure ℝ) (p : ι → Prop) [DecidablePred p]
    (z : {i // p i} → ℝ) (i : ι) : Measure ℝ :=
  if hi : p i then Measure.dirac (z ⟨i, hi⟩) else μ i

def pinnedPiMerge {ι : Type*} (p : ι → Prop) [DecidablePred p]
    (z : {i // p i} → ℝ) (w : {i // ¬p i} → ℝ) : ι → ℝ :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p).symm (z, w)

instance sigmaFinite_pinnedPiFactor {ι : Type*} (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (p : ι → Prop) [DecidablePred p] (z : {i // p i} → ℝ) (i : ι) :
    SigmaFinite (pinnedPiFactor μ p z i) := by
  unfold pinnedPiFactor
  split_ifs <;> infer_instance

/-- Conditional coordinate filling preserves the literal product reference
with the selected coordinates fixed by Dirac factors. -/
theorem measurePreserving_pinnedPiMerge {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (p : ι → Prop) [DecidablePred p] (z : {i // p i} → ℝ) :
    MeasurePreserving (pinnedPiMerge p z)
      (Measure.pi (fun i : {i // ¬p i} => μ i)) (Measure.pi (pinnedPiFactor μ p z)) := by
  have hpos : (fun i : {i // p i} => pinnedPiFactor μ p z i) =
      (fun i => Measure.dirac (z i)) := by
    funext i
    simp only [pinnedPiFactor, dite_eq_left i.property, Subtype.eta]
  have hneg : (fun i : {i // ¬p i} => pinnedPiFactor μ p z i) =
      (fun i : {i // ¬p i} => μ i) := by
    funext i
    simp only [pinnedPiFactor, dite_eq_right i.property]
  have hsplit := (measurePreserving_piEquivPiSubtypeProd (pinnedPiFactor μ p z) p).symm
  rw [hpos, hneg, measure_pi_dirac_real] at hsplit
  have hmk : MeasurePreserving (Prod.mk z) (Measure.pi (fun i : {i // ¬p i} => μ i))
      ((Measure.dirac z).prod (Measure.pi (fun i : {i // ¬p i} => μ i))) := by
    exact ⟨measurable_prodMk_left, (Measure.dirac_prod z).symm⟩
  exact hsplit.comp hmk

/-- Fubini disintegration of a finite product into selected fixed coordinates
and the corresponding literal pinned product fibres. -/
theorem integral_pi_eq_integral_pinned {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (p : ι → Prop) [DecidablePred p] (F : (ι → ℝ) → ℝ)
    (hF : Integrable F (Measure.pi μ)) :
    (∫ A, F A ∂Measure.pi μ) =
      ∫ z : {i // p i} → ℝ, (∫ A, F A ∂Measure.pi (pinnedPiFactor μ p z))
        ∂Measure.pi (fun i : {i // p i} => μ i) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  have hsplit := (measurePreserving_piEquivPiSubtypeProd μ p).symm
  have hInt : Integrable (fun zw => F (e.symm zw))
      ((Measure.pi (fun i : {i // p i} => μ i)).prod
        (Measure.pi (fun i : {i // ¬p i} => μ i))) := by
    exact hsplit.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hF
  rw [← hsplit.integral_comp' F, integral_prod _ hInt]
  apply integral_congr_ae
  filter_upwards [] with z
  have hm := measurePreserving_pinnedPiMerge μ p z
  exact hm.integral_comp
    (e.symm.measurableEmbedding.comp (measurableEmbedding_prodMk_left z)) F


abbrev ReflectedRightEdgeSite (N : ℕ) :=
  {a : ReflectedArraySite N // a.2.val = a.1.val}

def reflectedRightEdgeSite {N : ℕ} (j : Fin N) : ReflectedRightEdgeSite N :=
  ⟨⟨j, Fin.last j.val⟩, rfl⟩

def reflectedRightEdgeSiteEquiv (N : ℕ) : Fin N ≃ ReflectedRightEdgeSite N where
  toFun := reflectedRightEdgeSite
  invFun := fun a => a.val.1
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨r, c⟩, hc⟩
    apply Subtype.ext
    change (⟨r, Fin.last r.val⟩ : ReflectedArraySite N) = ⟨r, c⟩
    congr 1
    exact Fin.ext hc.symm

def finiteEdgeExtension {N : ℕ} (v : Fin N → ℝ) (k : ℕ) : ℝ :=
  if hk : k < N then v ⟨k, hk⟩ else 0

@[simp] theorem finiteEdgeExtension_apply {N : ℕ} (v : Fin N → ℝ) (j : Fin N) :
    finiteEdgeExtension v j.val = v j := by
  simp only [finiteEdgeExtension, dite_eq_left j.isLt]

theorem pinnedPiFactor_rightEdge {N : ℕ} (μ : Measure ℝ) (v : Fin N → ℝ) :
    pinnedPiFactor (fun _ : ReflectedArraySite N => μ)
      (fun a => a.2.val = a.1.val) (fun a : ReflectedRightEdgeSite N => v a.val.1) =
      rightPinnedArrayFactor μ (finiteEdgeExtension v) := by
  funext a
  unfold pinnedPiFactor rightPinnedArrayFactor
  split_ifs <;> simp only [finiteEdgeExtension_apply]

/-- Exact Fubini disintegration of the actual array reference into the row
right edges and the literal fixed-edge product references. -/
theorem integral_reflectedArrayReference_eq_pinned (I : Interval) (N : ℕ)
    (F : ReflectedArray N → ℝ) (hF : Integrable F (reflectedArrayReference I N)) :
    (∫ A, F A ∂reflectedArrayReference I N) =
      ∫ v : Fin N → ℝ, (∫ A, F A
        ∂rightPinnedArrayReference N (volume.restrict I.carrier) (finiteEdgeExtension v))
          ∂Measure.pi (fun _ : Fin N => volume.restrict I.carrier) := by
  rw [show reflectedArrayReference I N =
    Measure.pi (fun _ : ReflectedArraySite N => volume.restrict I.carrier) from rfl,
    integral_pi_eq_integral_pinned _ (fun a : ReflectedArraySite N => a.2.val = a.1.val) F hF]
  let e := MeasurableEquiv.piCongrLeft (fun _ : ReflectedRightEdgeSite N => ℝ)
    (reflectedRightEdgeSiteEquiv N)
  have he := measurePreserving_piCongrLeft
    (fun _ : ReflectedRightEdgeSite N => volume.restrict I.carrier) (reflectedRightEdgeSiteEquiv N)
  rw [← he.integral_comp' (fun z => ∫ A, F A ∂Measure.pi
    (pinnedPiFactor (fun _ : ReflectedArraySite N => volume.restrict I.carrier)
      (fun a => a.2.val = a.1.val) z))]
  apply integral_congr_ae
  filter_upwards [] with v
  have hv : e v = fun a : ReflectedRightEdgeSite N => v a.val.1 := by
    funext a
    have ha : reflectedRightEdgeSiteEquiv N (a.val.1) = a :=
      (reflectedRightEdgeSiteEquiv N).apply_symm_apply a
    rw [← ha]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ReflectedRightEdgeSite N => ℝ)
      (reflectedRightEdgeSiteEquiv N) v _
  change (∫ A, F A ∂Measure.pi (pinnedPiFactor _ _ (e v))) = _
  rw [hv, pinnedPiFactor_rightEdge]
  rfl

/-- Borel edge tests factor through the actual pinned references, with no
conditional law or disintegration identity left as an assumption. -/
theorem integral_reflectedArrayReference_edge_test (I : Interval) (N : ℕ)
    (ρ : ReflectedArray N → ℝ) (φ : (Fin N → ℝ) → ℝ)
    (hF : Integrable (fun A => ρ A * φ (reflectedArrayEdge .up A)) (reflectedArrayReference I N)) :
    (∫ A, ρ A * φ (reflectedArrayEdge .up A) ∂reflectedArrayReference I N) =
      ∫ v : Fin N → ℝ, (∫ A, ρ A
        ∂rightPinnedArrayReference N (volume.restrict I.carrier) (finiteEdgeExtension v)) * φ v
          ∂Measure.pi (fun _ : Fin N => volume.restrict I.carrier) := by
  rw [integral_reflectedArrayReference_eq_pinned I N _ hF]
  apply integral_congr_ae
  filter_upwards [] with v
  have hv : (fun j : Fin N => finiteEdgeExtension v j.val) = v := by
    funext j
    exact finiteEdgeExtension_apply v j
  rw [integral_rightPinnedArray_edge_test N (volume.restrict I.carrier)
    (finiteEdgeExtension v) ρ φ, hv, mul_comm]


/-- Interlacing orders the rightmost entries of successive rows weakly. -/
theorem ReflectedArrayInterlaces.rightEdge_monotone {N : ℕ} {A : ReflectedArray N}
    (hA : ReflectedArrayInterlaces A) : Monotone (reflectedArrayEdge .up A) := by
  cases N with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro j
    have h := ((hA (j.val + 1) (by omega) (by have := j.isLt; omega)) (Fin.last j.val)).2
    simpa only [reflectedArrayRow, reflectedArrayEntry, reflectedArrayEdge,
      Nat.add_sub_cancel_right, Fin.val_last, Fin.val_succ,
      dite_eq_left (show j.val < n + 1 ∧ j.val < j.val + 1 by have := j.isLt; omega),
      dite_eq_left (show j.val + 1 < n + 1 ∧ j.val + 1 < j.val + 1 + 1 by have := j.isLt; omega)] using! h

/-- The common density vanishes on every fibre whose fixed right edges are
not weakly ordered. Weak ties are retained. -/
theorem integral_reflectedArrayDensity_rightEdge_nonmonotone
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (x : Fin N → ℝ) (t : ℝ) (v : Fin N → ℝ) (hv : ¬Monotone v) :
    (∫ A, reflectedArrayDensity p x t A
      ∂rightPinnedArrayReference N (volume.restrict I.carrier) (finiteEdgeExtension v)) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [reflectedArrayEdge_up_pinned_ae N (volume.restrict I.carrier)
    (finiteEdgeExtension v)] with A hA
  have he : reflectedArrayEdge .up A = v := by simpa only [finiteEdgeExtension_apply] using! hA
  have hn : ¬ReflectedArraySupport I A := by
    intro h
    apply hv
    rw [← he]
    exact h.2.rightEdge_monotone
  simp only [reflectedArrayDensity, reflectedArrayDeterminantDensity, ite_eq_right hn, mul_zero, Pi.zero_apply]

def reflectedRightPrimitiveEdgeDensity {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ) (v : Fin N → ℝ) : ℝ :=
  if Monotone v then reflectedArrayPrefactor C₀ N t *
    (Matrix.of (fun i j : Fin N => leftIntegral I (N - (j.val + 1))
      (reflectedArrayTerminalFunctions p x t i) (v j))).det else 0

theorem integral_reflectedArrayDensity_rightEdge_eq_primitiveDensity
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hBounds : ReflectedStartDerivativeBounds p) (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier)
    (t : ℝ) (ht : 0 < t) (v : Fin N → ℝ) (hInterior : ∀ i, v i ∈ I.carrier) :
    (∫ A, reflectedArrayDensity p x t A
      ∂rightPinnedArrayReference N (volume.restrict I.carrier) (finiteEdgeExtension v)) =
      reflectedRightPrimitiveEdgeDensity p x t v := by
  unfold reflectedRightPrimitiveEdgeDensity
  split_ifs with hv
  · have hEdges : MonotoneOn (finiteEdgeExtension v) (Iio N) := by
      intro a ha b hb hab
      change a < N at ha
      change b < N at hb
      simp only [finiteEdgeExtension, dite_eq_left ha, dite_eq_left hb]
      exact hv hab
    have h := integral_reflectedArrayDensity_rightEdge_primitiveDet p hBounds x hx t ht
      (finiteEdgeExtension v) hEdges (fun k hk => by
        rw [show finiteEdgeExtension v k = v ⟨k, hk⟩ from finiteEdgeExtension_apply v ⟨k, hk⟩]
        exact hInterior _)
    simpa only [finiteEdgeExtension_apply] using! h
  · exact integral_reflectedArrayDensity_rightEdge_nonmonotone p x t v hv

/-- Signed Borel-set pushforward of the actual common array density to its
right edge, with an explicit primitive determinant and no marginal-law
premise. This is the analytic/algebraic part of Proposition 4.4. -/
theorem integral_reflectedArrayDensity_rightEdge_borel
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hBounds : ReflectedStartDerivativeBounds p) (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier)
    (t : ℝ) (ht : 0 < t) (B : Set (Fin N → ℝ)) (hB : MeasurableSet B) :
    (∫ A in (reflectedArrayEdge .up) ⁻¹' B, reflectedArrayDensity p x t A
      ∂reflectedArrayReference I N) =
      ∫ v in B, reflectedRightPrimitiveEdgeDensity p x t v
        ∂Measure.pi (fun _ : Fin N => volume.restrict I.carrier) := by
  have hEdge : Measurable (reflectedArrayEdge (N := N) .up) :=
    Measurable.of_eval (fun j => measurable_pi_apply (⟨j, Fin.last j.val⟩ : ReflectedArraySite N))
  have hρ := integrable_reflectedArrayDensity_of_startDerivativeBounds p hBounds x hx t ht
  have hF : Integrable (fun A => reflectedArrayDensity p x t A *
      B.indicator (fun _ => (1 : ℝ)) (reflectedArrayEdge .up A)) (reflectedArrayReference I N) := by
    have h := hρ.indicator (hB.preimage hEdge)
    apply h.congr
    filter_upwards [] with A
    by_cases hA : reflectedArrayEdge .up A ∈ B <;> simp [hA]
  have h := integral_reflectedArrayReference_edge_test I N (reflectedArrayDensity p x t)
    (B.indicator (fun _ => (1 : ℝ))) hF
  have heqLeft : (fun A => reflectedArrayDensity p x t A *
      B.indicator (fun _ => (1 : ℝ)) (reflectedArrayEdge .up A)) =
      ((reflectedArrayEdge .up) ⁻¹' B).indicator (reflectedArrayDensity p x t) := by
    funext A
    by_cases hA : reflectedArrayEdge .up A ∈ B <;> simp [hA]
  rw [heqLeft, integral_indicator (hB.preimage hEdge)] at h
  rw [h, ← integral_indicator hB]
  apply integral_congr_ae
  have hInterior : ∀ᵐ v : Fin N → ℝ ∂Measure.pi (fun _ : Fin N => volume.restrict I.carrier),
      ∀ i, v i ∈ I.carrier := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => volume.restrict I.carrier) (i := i)).eventually
      (ae_restrict_mem I.measurableSet_carrier)
  filter_upwards [hInterior] with v hv
  rw [integral_reflectedArrayDensity_rightEdge_eq_primitiveDensity p hBounds x hx t ht v hv]
  by_cases hV : v ∈ B <;> simp [hV]


/-- Weakly ordered finite coordinate vectors form a Borel set. -/
theorem measurableSet_monotone_vector (N : ℕ) :
    MeasurableSet {v : Fin N → ℝ | Monotone v} := by
  simp only [Monotone, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)

theorem reflectedTransitionMeasure_up_eq_restrict (I : Interval) (N : ℕ) :
    reflectedTransitionMeasure .up I N =
      (Measure.pi (fun _ : Fin N => volume.restrict I.carrier)).restrict
        {v : Fin N → ℝ | Monotone v} := by
  rw [← Measure.restrict_pi_pi, Measure.restrict_restrict (measurableSet_monotone_vector N)]
  unfold reflectedTransitionMeasure
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi, Direction.chamber]
  exact and_comm

/-- The exact scalar (62) representation identifies the computed primitive
edge density with the transition determinant (40) on its actual reference
measure, including the literal prefactor of (45). -/
theorem integral_reflectedRightPrimitiveEdgeDensity_eq_transition
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hRep : ReflectedPsi62Representation p) (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier)
    (t : ℝ) (ht : 0 < t) (B : Set (Fin N → ℝ)) (hB : MeasurableSet B) :
    (∫ v in B, reflectedRightPrimitiveEdgeDensity p x t v
      ∂Measure.pi (fun _ : Fin N => volume.restrict I.carrier)) =
      ∫ v in B, reflectedTransitionDeterminant .up p t x v ∂reflectedTransitionMeasure .up I N := by
  have hTop : reflectedArrayTerminalFunctions p x t = reflectedTopRowFunctions p t x := by
    funext i y
    exact reflectedArrayTerminalFunctions_eq_derivative p x t i y
  have hAE : reflectedRightPrimitiveEdgeDensity p x t =ᵐ[
      Measure.pi (fun _ : Fin N => volume.restrict I.carrier)]
      {v : Fin N → ℝ | Monotone v}.indicator (reflectedTransitionDeterminant .up p t x) := by
    have hInterior : ∀ᵐ v : Fin N → ℝ ∂Measure.pi (fun _ : Fin N => volume.restrict I.carrier),
        ∀ i, v i ∈ I.carrier := by
      rw [ae_all_iff]
      intro i
      exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => volume.restrict I.carrier) (i := i)).eventually
        (ae_restrict_mem I.measurableSet_carrier)
    filter_upwards [hInterior] with v hv
    by_cases hm : Monotone v
    · rw [Set.indicator_of_mem hm]
      unfold reflectedRightPrimitiveEdgeDensity
      rw [ite_eq_left hm]
      have hd := reflectedTransitionDeterminant_up_eq_topPrimitives hRep x v hx hv t ht
      rw [prod_reflectedTransitionRowFactor] at hd
      simpa only [reflectedArrayPrefactor, hTop, neg_mul] using! hd.symm
    · rw [Set.indicator_of_notMem hm]
      exact ite_eq_right hm
  rw [integral_congr_ae (ae_restrict_of_ae hAE), reflectedTransitionMeasure_up_eq_restrict,
    Measure.restrict_comm hB, ← integral_indicator (measurableSet_monotone_vector N)]

/-- Upward Proposition 4.4 for the actual common signed array density.
The array marginal calculation is proved; the independently specified
reflected process retains exactly its named Schütz determinant-law input. -/
theorem hasReflectedEdgeMarginal_up_of_psi62
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (hRep : ReflectedPsi62Representation p)
    (hBounds : ReflectedStartDerivativeBounds p) (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier)
    (P : Process Ω N) (t : ℝ≥0) (ht : 0 < t)
    (hlaw : HasReflectedDeterminantLaw .up p x P t) :
    HasReflectedEdgeMarginal (reflectedArrayReference I N) (reflectedArrayDensity p x t) .up P t := by
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  apply hasReflectedEdgeMarginal_of_determinant .up p x P t
    (reflectedArrayReference I N) (reflectedArrayDensity p x t) hlaw
  intro B hB
  have hEdge : Measurable (reflectedArrayEdge (N := N) .up) :=
    Measurable.of_eval (fun j => measurable_pi_apply (⟨j, Fin.last j.val⟩ : ReflectedArraySite N))
  have hρ := integrable_reflectedArrayDensity_of_startDerivativeBounds p hBounds x hx t htR
  have heq : (fun A => reflectedArrayDensity p x t A *
      B.indicator (fun _ => (1 : ℝ)) (reflectedArrayEdge .up A)) =
      ((reflectedArrayEdge .up) ⁻¹' B).indicator (reflectedArrayDensity p x t) := by
    funext A
    by_cases hA : reflectedArrayEdge .up A ∈ B <;> simp [hA]
  constructor
  · rw [heq]
    exact hρ.indicator (hB.preimage hEdge)
  · rw [heq, integral_indicator (hB.preimage hEdge),
      integral_reflectedArrayDensity_rightEdge_borel p hBounds x hx t htR B hB,
      integral_reflectedRightPrimitiveEdgeDensity_eq_transition p hRep x hx t htR B hB]

/-- The upward signed Borel marginal from the literal neighboring-kernel
identity (42), its precise differentiated primitive exchange, and scalar
weighted bounds. No array marginal identity is assumed. -/
theorem hasReflectedEdgeMarginal_up_of_adjacentIdentity
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (hAdjacent : ReflectedAdjacentKernelIdentity p)
    (hExchange : ReflectedLeftIntegralDerivativeExchange p)
    (hBounds : ReflectedStartDerivativeBounds p) (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier)
    (P : Process Ω N) (t : ℝ≥0) (ht : 0 < t)
    (hlaw : HasReflectedDeterminantLaw .up p x P t) :
    HasReflectedEdgeMarginal (reflectedArrayReference I N) (reflectedArrayDensity p x t) .up P t :=
  hasReflectedEdgeMarginal_up_of_psi62 p
    (reflectedPsi62Representation_of_adjacentIdentity p hAdjacent hExchange hBounds)
    hBounds x hx P t ht hlaw

/-- Dominated-parametric-integral version: the exchange in (39) is proved
from its local weighted majorants; (42) and the actual reflected process law
remain explicit. -/
theorem hasReflectedEdgeMarginal_up_of_localDomination
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (hAdjacent : ReflectedAdjacentKernelIdentity p)
    (hBounds : ReflectedStartDerivativeBounds p) (hLocal : ReflectedLeftIntegralLocalDomination p)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier)
    (P : Process Ω N) (t : ℝ≥0) (ht : 0 < t)
    (hlaw : HasReflectedDeterminantLaw .up p x P t) :
    HasReflectedEdgeMarginal (reflectedArrayReference I N) (reflectedArrayDensity p x t) .up P t :=
  hasReflectedEdgeMarginal_up_of_psi62 p
    (reflectedPsi62Representation_of_localDomination p hAdjacent hBounds hLocal)
    hBounds x hx P t ht hlaw


end
end ExactSolIPS
