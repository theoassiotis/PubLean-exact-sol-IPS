module

public import ExactSolIPS.ReflectedArrayAlgebra
public import ExactSolIPS.ReflectedGapReduction
public import ExactSolIPS.ReflectedPsiRepresentation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
The common signed triangular-array density (45), with the exact support (46),
from arXiv:2210.12450v2. Scalar polynomial absolute moments are kept explicit;
no edge-marginal or determinantal-process assertion is assumed here.
-/

@[expose] public section

open MeasureTheory Set Polynomial
open scoped BigOperators Topology

namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Natural row/column access to the finite array. Invalid indices are unused. -/
def reflectedArrayEntry {N : ℕ} (A : ReflectedArray N) (r c : ℕ) : ℝ :=
  if h : r < N ∧ c < r + 1 then A ⟨⟨r, h.1⟩, ⟨c, h.2⟩⟩ else 0

/-- The source row of size `m`, with source columns indexed from zero in Lean. -/
def reflectedArrayRow {N : ℕ} (A : ReflectedArray N) (m : ℕ) : Fin m → ℝ :=
  fun i => reflectedArrayEntry A (m - 1) i.val

def reflectedArrayTop {N : ℕ} (A : ReflectedArray N) : Fin N → ℝ :=
  reflectedArrayRow A N

/-- Exactly the adjacent inequalities in (46), including the strict lower
comparison and weak upper comparison. -/
def ReflectedArrayInterlaces {N : ℕ} (A : ReflectedArray N) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < N → TwoRowInterlaces (reflectedArrayRow A m) (reflectedArrayRow A (m + 1))

def ReflectedArraySupport (I : Interval) {N : ℕ} (A : ReflectedArray N) : Prop :=
  (∀ a, A a ∈ I.carrier) ∧ ReflectedArrayInterlaces A

/-- The exact prefactor multiplying the top determinant in (45). -/
def reflectedArrayPrefactor (C₀ : Coefficients) (N : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (N * (N - 1) / 2) *
    Real.exp (-t * ∑ k ∈ Finset.Ico 1 N, (k : ℝ) * C₀.c N k)

/-- The literal highest-level functions in (45), also the terminal Ψ from (58). -/
def reflectedArrayTerminalFunctions {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ) (i : Fin N) (y : ℝ) : ℝ :=
  reflectedPsi58 p x t N (i.val + 1) y

/-- Generic signed top-determinant density with the actual interlacing support. -/
def reflectedArrayDeterminantDensity (I : Interval) {N : ℕ}
    (f : Fin N → ℝ → ℝ) (A : ReflectedArray N) : ℝ :=
  if ReflectedArraySupport I A then
    (Matrix.of (fun i j : Fin N => f i (reflectedArrayTop A j))).det else 0

/-- The actual common signed density (45), used by both edge marginals. -/
def reflectedArrayDensity {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ) (A : ReflectedArray N) : ℝ :=
  reflectedArrayPrefactor C₀ N t *
    reflectedArrayDeterminantDensity I (reflectedArrayTerminalFunctions p x t) A

/-- The product scalar reference measure on all physical sites of the array. -/
def reflectedArrayReference (I : Interval) (N : ℕ) : Measure (ReflectedArray N) :=
  Measure.pi (fun _ : ReflectedArraySite N => volume.restrict I.carrier)

theorem reflectedArrayEntry_site {N : ℕ} (A : ReflectedArray N) (a : ReflectedArraySite N) :
    reflectedArrayEntry A a.1.val a.2.val = A a := by
  simp only [reflectedArrayEntry, dite_eq_left (And.intro a.1.isLt a.2.isLt)]

theorem reflectedArrayRow_site {N : ℕ} (A : ReflectedArray N) (a : ReflectedArraySite N) :
    reflectedArrayRow A (a.1.val + 1) a.2 = A a := by
  simpa only [reflectedArrayRow, Nat.add_sub_cancel_right] using reflectedArrayEntry_site A a

theorem reflectedArrayTerminalFunctions_eq_derivative {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ) (i : Fin N) (y : ℝ) :
    reflectedArrayTerminalFunctions p x t i y =
      iteratedDeriv (N - (i.val + 1)) (fun u : ℝ => levelDensity p N t u y) (x i) := by
  have hi : i.val + 1 ≤ N := by have := i.isLt; omega
  simp [reflectedArrayTerminalFunctions, reflectedPsi58, leftIntegral, particle, hi]

/-- A uniform quadratic bound on the longer row propagates to the shorter
row by the exact interlacing inequalities. -/
theorem TwoRowInterlaces.one_add_sq_le {n : ℕ} {x : Fin n → ℝ} {y : Fin (n + 1) → ℝ}
    (h : TwoRowInterlaces x y) (R : ℝ) (hy : ∀ j, 1 + y j ^ 2 ≤ R) :
    ∀ i, 1 + x i ^ 2 ≤ R := by
  intro i
  by_cases hx : 0 ≤ x i
  · have hp := pow_le_pow_left₀ hx (h i).2 2
    linarith [hy i.succ]
  · have hneg : 0 ≤ -x i := by linarith
    have hp := pow_le_pow_left₀ hneg (neg_le_neg (h i).1.le) 2
    simp only [neg_sq] at hp
    linarith [hy i.castSucc]

/-- Every row lies in the top row's common quadratic range. -/
theorem ReflectedArrayInterlaces.row_one_add_sq_le {N : ℕ} {A : ReflectedArray N}
    (hA : ReflectedArrayInterlaces A) (R : ℝ)
    (hTop : ∀ j, 1 + reflectedArrayTop A j ^ 2 ≤ R)
    (m : ℕ) (hm : m ≤ N) : ∀ i, 1 + reflectedArrayRow A m i ^ 2 ≤ R := by
  apply Nat.decreasingInduction (motive := fun m _ => ∀ i, 1 + reflectedArrayRow A m i ^ 2 ≤ R)
    (n := N) ?_ hTop hm
  intro k hk hsucc i
  by_cases hk0 : k = 0
  · subst k
    exact Fin.elim0 i
  · exact (hA k (by omega) hk).one_add_sq_le R hsucc i

/-- The finite polynomial range bound controlling all lower coordinates. -/
def reflectedTopQuadraticRange {N : ℕ} (A : ReflectedArray N) : ℝ :=
  ∏ j : Fin N, (1 + reflectedArrayTop A j ^ 2)

theorem reflectedTopQuadraticRange_factor_le {N : ℕ} (A : ReflectedArray N) (i : Fin N) :
    1 + reflectedArrayTop A i ^ 2 ≤ reflectedTopQuadraticRange A := by
  have hp : ∀ j : Fin N, (1 : ℝ) ≤ 1 + reflectedArrayTop A j ^ 2 := by
    intro j
    nlinarith [sq_nonneg (reflectedArrayTop A j)]
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun j : Fin N => if j = i then 1 + reflectedArrayTop A i ^ 2 else 1)
    (g := fun j : Fin N => 1 + reflectedArrayTop A j ^ 2)
    (by intro j hj; split_ifs <;> positivity) (by intro j hj; split_ifs <;> simp_all)
  simpa only [Finset.prod_ite_eq', Finset.mem_univ, ite_true, reflectedTopQuadraticRange] using! h

theorem ReflectedArrayInterlaces.site_one_add_sq_le {N : ℕ} {A : ReflectedArray N}
    (hA : ReflectedArrayInterlaces A) (a : ReflectedArraySite N) :
    1 + A a ^ 2 ≤ reflectedTopQuadraticRange A := by
  have h := hA.row_one_add_sq_le (reflectedTopQuadraticRange A)
    (reflectedTopQuadraticRange_factor_le A) (a.1.val + 1) (by omega) a.2
  simpa only [reflectedArrayRow_site] using h

abbrev ReflectedTopSite (N : ℕ) := {a : ReflectedArraySite N // a.1.val + 1 = N}
abbrev ReflectedLowerSite (N : ℕ) := {a : ReflectedArraySite N // a.1.val + 1 ≠ N}

def reflectedTopSite {N : ℕ} (i : Fin N) : ReflectedTopSite N :=
  ⟨⟨⟨N - 1, by have := i.isLt; omega⟩,
      ⟨i.val, by change i.val < N - 1 + 1; have := i.isLt; omega⟩⟩,
    by change N - 1 + 1 = N; have := i.isLt; omega⟩

def reflectedTopSiteEquiv (N : ℕ) : Fin N ≃ ReflectedTopSite N where
  toFun := reflectedTopSite
  invFun a := ⟨a.val.2.val, by have := a.property; have := a.val.2.isLt; omega⟩
  left_inv i := by apply Fin.ext; simp only [reflectedTopSite]
  right_inv a := by
    apply Subtype.ext
    rcases a with ⟨⟨r, c⟩, h⟩
    change (reflectedTopSite (⟨c.val, _⟩ : Fin N)).val = ⟨r, c⟩
    change r.val + 1 = N at h
    dsimp only [reflectedTopSite]
    have hr : r.val = N - 1 := by omega
    have hc : c.val < N := by omega
    apply Sigma.ext (Fin.ext hr.symm)
    apply (Fin.heq_ext_iff (show N - 1 + 1 = r.val + 1 by omega)).mpr
    rfl

theorem reflectedArrayTop_eq_site {N : ℕ} (A : ReflectedArray N) (i : Fin N) :
    reflectedArrayTop A i = A (reflectedTopSite i).val := by
  have hi := i.isLt
  simp only [reflectedArrayTop, reflectedArrayRow, reflectedArrayEntry,
    dite_eq_left (And.intro (by omega : N - 1 < N) (by omega : i.val < N - 1 + 1)),
    reflectedTopSite]

theorem measurable_reflectedArrayEntry {N : ℕ} (r c : ℕ) :
    Measurable (fun A : ReflectedArray N => reflectedArrayEntry A r c) := by
  by_cases h : r < N ∧ c < r + 1
  · simpa only [reflectedArrayEntry, dite_eq_left h] using
      (measurable_pi_apply (⟨⟨r, h.1⟩, ⟨c, h.2⟩⟩ : ReflectedArraySite N))
  · simpa only [reflectedArrayEntry, dite_eq_right h] using
      (measurable_const : Measurable (fun _ : ReflectedArray N => (0 : ℝ)))

theorem measurable_reflectedArrayRow {N : ℕ} (m : ℕ) (i : Fin m) :
    Measurable (fun A : ReflectedArray N => reflectedArrayRow A m i) :=
  measurable_reflectedArrayEntry (m - 1) i.val

theorem measurableSet_reflectedArraySupport (I : Interval) (N : ℕ) :
    MeasurableSet {A : ReflectedArray N | ReflectedArraySupport I A} := by
  have hs : MeasurableSet {A : ReflectedArray N | ∀ a, A a ∈ I.carrier} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => (measurable_pi_apply a) I.measurableSet_carrier
  have hi : MeasurableSet {A : ReflectedArray N | ReflectedArrayInterlaces A} := by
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
  exact hs.inter hi

/-- A separable integrable majorant: Cauchy weights on lower sites and a
polynomially weighted scalar density on top sites. -/
def reflectedArrayMajorantWeight {N : ℕ} (f : Fin N → ℝ → ℝ)
    (σ : Equiv.Perm (Fin N)) (a : ReflectedArraySite N) (u : ℝ) : ℝ :=
  if h : a.1.val + 1 = N then
    (1 + u ^ 2) ^ Fintype.card (ReflectedLowerSite N) *
      ‖f (σ ⟨a.2.val, by have := a.2.isLt; omega⟩) u‖
  else (1 + u ^ 2)⁻¹

theorem reflectedArrayMajorantWeight_integrable {I : Interval} {N : ℕ}
    (f : Fin N → ℝ → ℝ) (hMoments : ∀ i, PolynomialWeightIntegrable I (f i))
    (σ : Equiv.Perm (Fin N)) (a : ReflectedArraySite N) :
    IntegrableOn (reflectedArrayMajorantWeight f σ a) I.carrier volume := by
  change IntegrableOn (fun u => reflectedArrayMajorantWeight f σ a u) I.carrier volume
  dsimp only [reflectedArrayMajorantWeight]
  by_cases h : a.1.val + 1 = N
  · let j : Fin N := ⟨a.2.val, by have := a.2.isLt; omega⟩
    have hi := ((hMoments (σ j)).polynomial_mul
      ((1 + Polynomial.X ^ 2) ^ Fintype.card (ReflectedLowerSite N))).norm
    have heq : (fun u : ℝ => ‖((1 + Polynomial.X ^ 2) ^
        Fintype.card (ReflectedLowerSite N) : Polynomial ℝ).eval u * f (σ j) u‖) =
        (fun u : ℝ => (1 + u ^ 2) ^ Fintype.card (ReflectedLowerSite N) * ‖f (σ j) u‖) := by
      funext u
      simp only [eval_pow, eval_add, eval_one, eval_X, norm_mul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + u ^ 2) ^
          Fintype.card (ReflectedLowerSite N))]
    rw [heq] at hi
    simpa only [dite_eq_left h, j] using! hi
  · simpa only [dite_eq_right h] using!
      (integrable_inv_one_add_sq.integrableOn (s := I.carrier))

theorem reflectedArrayMajorantWeight_top {N : ℕ} (f : Fin N → ℝ → ℝ)
    (σ : Equiv.Perm (Fin N)) (j : Fin N) (u : ℝ) :
    reflectedArrayMajorantWeight f σ (reflectedTopSite j).val u =
      (1 + u ^ 2) ^ Fintype.card (ReflectedLowerSite N) * ‖f (σ j) u‖ := by
  unfold reflectedArrayMajorantWeight
  rw [dite_eq_left (reflectedTopSite j).property]
  rfl

theorem reflectedArrayMajorant_product {N : ℕ} (f : Fin N → ℝ → ℝ)
    (σ : Equiv.Perm (Fin N)) (A : ReflectedArray N) :
    (∏ a : ReflectedArraySite N, reflectedArrayMajorantWeight f σ a (A a)) =
      (reflectedTopQuadraticRange A ^ Fintype.card (ReflectedLowerSite N) *
        ∏ j : Fin N, ‖f (σ j) (reflectedArrayTop A j)‖) *
        ∏ a : ReflectedLowerSite N, (1 + A a.val ^ 2)⁻¹ := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun a : ReflectedArraySite N => a.1.val + 1 = N)]
  have htop : (∏ a : ReflectedTopSite N, reflectedArrayMajorantWeight f σ a.val (A a.val)) =
      ∏ j : Fin N, (1 + reflectedArrayTop A j ^ 2) ^ Fintype.card (ReflectedLowerSite N) *
        ‖f (σ j) (reflectedArrayTop A j)‖ := by
    symm
    apply Fintype.prod_equiv (reflectedTopSiteEquiv N)
    intro j
    change _ = reflectedArrayMajorantWeight f σ (reflectedTopSite j).val (A (reflectedTopSite j).val)
    rw [reflectedArrayMajorantWeight_top, ← reflectedArrayTop_eq_site A j]
  have hlow : (∏ a : ReflectedLowerSite N, reflectedArrayMajorantWeight f σ a.val (A a.val)) =
      ∏ a : ReflectedLowerSite N, (1 + A a.val ^ 2)⁻¹ := by
    apply Finset.prod_congr rfl
    intro a _
    exact dite_eq_right a.property
  rw [htop, hlow, Finset.prod_mul_distrib, Finset.prod_pow]
  rfl

/-- The range bound turns the indicator of a bounded interlacing fibre into
a separable polynomial-times-Cauchy majorant, avoiding any formal Fubini step. -/
theorem reflectedArrayMajorant_term_bound {N : ℕ} (f : Fin N → ℝ → ℝ)
    (σ : Equiv.Perm (Fin N)) (A : ReflectedArray N) (hA : ReflectedArrayInterlaces A) :
    (∏ j : Fin N, ‖f (σ j) (reflectedArrayTop A j)‖) ≤
      ∏ a : ReflectedArraySite N, reflectedArrayMajorantWeight f σ a (A a) := by
  let L : ℝ := ∏ a : ReflectedLowerSite N, (1 + A a.val ^ 2)
  have hpos : 0 < L := Finset.prod_pos (fun _ _ => by positivity)
  have hbound : L ≤ reflectedTopQuadraticRange A ^ Fintype.card (ReflectedLowerSite N) := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun a : ReflectedLowerSite N => 1 + A a.val ^ 2)
      (g := fun _ : ReflectedLowerSite N => reflectedTopQuadraticRange A)
      (by intro a ha; positivity) (fun a _ => hA.site_one_add_sq_le a.val)
    simpa only [Finset.prod_const, Finset.card_univ, L] using! h
  have hratio : 1 ≤ reflectedTopQuadraticRange A ^ Fintype.card (ReflectedLowerSite N) / L :=
    (le_div_iff₀ hpos).mpr (by simpa only [one_mul] using hbound)
  rw [reflectedArrayMajorant_product]
  calc
    (∏ j : Fin N, ‖f (σ j) (reflectedArrayTop A j)‖) =
        1 * ∏ j : Fin N, ‖f (σ j) (reflectedArrayTop A j)‖ := by rw [one_mul]
    _ ≤ (reflectedTopQuadraticRange A ^ Fintype.card (ReflectedLowerSite N) / L) *
        ∏ j : Fin N, ‖f (σ j) (reflectedArrayTop A j)‖ :=
      mul_le_mul_of_nonneg_right hratio (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    _ = _ := by rw [Finset.prod_inv_distrib]; dsimp only [L]; ring

theorem reflectedArrayMajorantWeight_nonnegative {N : ℕ} (f : Fin N → ℝ → ℝ)
    (σ : Equiv.Perm (Fin N)) (a : ReflectedArraySite N) (u : ℝ) :
    0 ≤ reflectedArrayMajorantWeight f σ a u := by
  unfold reflectedArrayMajorantWeight
  split_ifs <;> positivity

theorem measurable_reflectedArrayDeterminantDensity {N : ℕ} (I : Interval)
    (f : Fin N → ℝ → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (reflectedArrayDeterminantDensity I f) := by
  have hd : Measurable (fun A : ReflectedArray N =>
      (Matrix.of (fun i j : Fin N => f i (reflectedArrayTop A j))).det) := by
    simp_rw [Matrix.det_apply', Matrix.of_apply]
    apply Finset.measurable_sum
    intro σ _
    apply measurable_const.mul
    exact Finset.measurable_prod _ (fun j _ =>
      (hf (σ j)).comp (measurable_reflectedArrayRow N j))
  exact hd.ite (measurableSet_reflectedArraySupport I N) measurable_const

theorem norm_det_le_sum_permutation_products {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    ‖M.det‖ ≤ ∑ σ : Equiv.Perm (Fin N), ∏ j : Fin N, ‖M (σ j) j‖ := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro σ _
  have hsquare : (((Equiv.Perm.sign σ : ℤ) : ℝ)) * (((Equiv.Perm.sign σ : ℤ) : ℝ)) = 1 := by
    norm_cast
    simp
  have hnormsquare : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ * ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
    rw [← norm_mul, hsquare, norm_one]
  have hnorm : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
    nlinarith [norm_nonneg (((Equiv.Perm.sign σ : ℤ) : ℝ))]
  simp only [norm_mul, hnorm, one_mul, norm_prod, le_refl]

theorem reflectedArrayDeterminantDensity_norm_bound {N : ℕ} (I : Interval)
    (f : Fin N → ℝ → ℝ) (A : ReflectedArray N) :
    ‖reflectedArrayDeterminantDensity I f A‖ ≤
      ∑ σ : Equiv.Perm (Fin N),
        ∏ a : ReflectedArraySite N, reflectedArrayMajorantWeight f σ a (A a) := by
  by_cases hA : ReflectedArraySupport I A
  · rw [reflectedArrayDeterminantDensity, ite_eq_left hA]
    refine (norm_det_le_sum_permutation_products _).trans ?_
    apply Finset.sum_le_sum
    intro σ _
    exact reflectedArrayMajorant_term_bound f σ A hA.2
  · rw [reflectedArrayDeterminantDensity, ite_eq_right hA, norm_zero]
    apply Finset.sum_nonneg
    intro σ _
    exact Finset.prod_nonneg (fun a _ => reflectedArrayMajorantWeight_nonnegative f σ a (A a))

/-- Polynomial absolute moments of the scalar top-row functions imply
absolute integrability of the actual signed array density. The proof uses a
finite sum of separable Cauchy majorants derived from the bounded fibre; no
all-level signed Fubini exchange is assumed. -/
theorem integrable_reflectedArrayDeterminantDensity {N : ℕ} (I : Interval)
    (f : Fin N → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    (hMoments : ∀ i, PolynomialWeightIntegrable I (f i)) :
    Integrable (reflectedArrayDeterminantDensity I f) (reflectedArrayReference I N) := by
  have hmaj : Integrable (fun A : ReflectedArray N =>
      ∑ σ : Equiv.Perm (Fin N), ∏ a : ReflectedArraySite N,
        reflectedArrayMajorantWeight f σ a (A a)) (reflectedArrayReference I N) := by
    apply integrable_finsetSum
    intro σ _
    exact Integrable.fintype_prod (fun a => reflectedArrayMajorantWeight_integrable f hMoments σ a)
  exact hmaj.mono' (measurable_reflectedArrayDeterminantDensity I f hf).aestronglyMeasurable
    (Filter.Eventually.of_forall (reflectedArrayDeterminantDensity_norm_bound I f))

/-- Measurable scalar versions remove the extra global measurability premise.
Polynomial absolute moments alone suffice; equality of versions is transported
through the actual finite product measure at every top-row coordinate. -/
theorem integrable_reflectedArrayDeterminantDensity_of_moments {N : ℕ} (I : Interval)
    (f : Fin N → ℝ → ℝ) (hMoments : ∀ i, PolynomialWeightIntegrable I (f i)) :
    Integrable (reflectedArrayDeterminantDensity I f) (reflectedArrayReference I N) := by
  have hInt (i : Fin N) : Integrable (f i) (volume.restrict I.carrier) := by
    simpa only [pow_zero, one_mul] using! (hMoments i 0)
  let g : Fin N → ℝ → ℝ := fun i => (hInt i).aestronglyMeasurable.mk (f i)
  have hEq (i : Fin N) : f i =ᵐ[volume.restrict I.carrier] g i :=
    (hInt i).aestronglyMeasurable.ae_eq_mk
  have hgMeas : ∀ i, Measurable (g i) := fun i =>
    (hInt i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgMoments : ∀ i, PolynomialWeightIntegrable I (g i) := by
    intro i d
    exact (hMoments i d).congr (by
      filter_upwards [hEq i] with u hu
      rw [hu])
  have hVersions : ∀ᵐ A ∂reflectedArrayReference I N, ∀ i j : Fin N,
      f i (reflectedArrayTop A j) = g i (reflectedArrayTop A j) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    have h := (Measure.tendsto_eval_ae_ae
      (μ := fun _ : ReflectedArraySite N => volume.restrict I.carrier)
      (i := (reflectedTopSite j).val)).eventually (hEq i)
    simpa only [reflectedArrayTop_eq_site, reflectedArrayReference] using h
  have hDensity : reflectedArrayDeterminantDensity I g =ᵐ[reflectedArrayReference I N]
      reflectedArrayDeterminantDensity I f := by
    filter_upwards [hVersions] with A hA
    unfold reflectedArrayDeterminantDensity
    split_ifs
    · congr 1
      ext i j
      exact (hA i j).symm
    · rfl
  exact (integrable_reflectedArrayDeterminantDensity I g hgMeas hgMoments).congr hDensity

/-- Absolute integrability of the actual common signed density (45), from
precisely the top-row starting-derivative polynomial absolute moments. -/
theorem integrable_reflectedArrayDensity {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ)
    (hMoments : ∀ i, PolynomialWeightIntegrable I (reflectedArrayTerminalFunctions p x t i)) :
    Integrable (reflectedArrayDensity p x t) (reflectedArrayReference I N) :=
  (integrable_reflectedArrayDeterminantDensity_of_moments I
    (reflectedArrayTerminalFunctions p x t) hMoments).const_mul (reflectedArrayPrefactor C₀ N t)

/-- The existing named scalar derivative bounds provide the exact required
top-row moments. No new array-density or marginal assumption is introduced. -/
theorem integrable_reflectedArrayDensity_of_startDerivativeBounds
    {I : Interval} {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hBounds : ReflectedStartDerivativeBounds p) (x : Fin N → ℝ)
    (hx : ∀ i, x i ∈ I.carrier) (t : ℝ) (ht : 0 < t) :
    Integrable (reflectedArrayDensity p x t) (reflectedArrayReference I N) := by
  apply integrable_reflectedArrayDensity p x t
  intro i
  have hN : 1 ≤ N := by have := i.isLt; omega
  have h := (hBounds N (N - (i.val + 1)) hN le_rfl t ht (x i) (hx i)).1
  have heq : reflectedArrayTerminalFunctions p x t i =
      levelStartDerivative p N (N - (i.val + 1)) t (x i) := by
    funext y
    exact reflectedArrayTerminalFunctions_eq_derivative p x t i y
  rw [heq]
  exact h

theorem ReflectedArrayInterlaces.row_monotone {N : ℕ} {A : ReflectedArray N}
    (hA : ReflectedArrayInterlaces A) (m : ℕ) (hm0 : 1 ≤ m) (hmN : m ≤ N) :
    Monotone (reflectedArrayRow A m) := by
  by_cases hm : m < N
  · exact (hA m hm0 hm).strictMono_left.monotone
  · by_cases hm1 : m = 1
    · subst m
      intro i j _
      have hij : i = j := Subsingleton.elim _ _
      rw [hij]
    · have h := (hA (m - 1) (by omega) (by omega)).strictMono_right.monotone
      exact (show m - 1 + 1 = m by omega) ▸ h

theorem ReflectedArrayInterlaces.ordered {N : ℕ} {A : ReflectedArray N}
    (hA : ReflectedArrayInterlaces A) : ReflectedArrayOrdered A := by
  intro r i j hij
  have h := hA.row_monotone (r.val + 1) (by omega) (by have := r.isLt; omega) hij
  simpa only [reflectedArrayRow_site A ⟨r, i⟩, reflectedArrayRow_site A ⟨r, j⟩] using h

theorem reflectedArrayDensity_supported {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ) :
    ReflectedArrayDensitySupported (reflectedArrayReference I N) (reflectedArrayDensity p x t) := by
  apply Filter.Eventually.of_forall
  intro A hρ
  have hSupport : ReflectedArraySupport I A := by
    by_contra h
    apply hρ
    simp only [reflectedArrayDensity, reflectedArrayDeterminantDensity, ite_eq_right h, mul_zero]
  exact hSupport.2.ordered

end
end ExactSolIPS
