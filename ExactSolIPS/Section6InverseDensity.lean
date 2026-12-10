module

public import ExactSolIPS.ReflectedArrayDensity
public import ExactSolIPS.DoobTilt
public import ExactSolIPS.EntranceFeller
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! The right-edge differential operator and density cancellation in
arXiv:2210.12450v2, equations (102), (104), and (105). -/

@[expose] public section

open Filter Set MeasureTheory
open scoped BigOperators ContDiff Topology

namespace ExactSolIPS
noncomputable section

/-- Differentiate with respect to the first `k` coordinates, each with its
prescribed order. The values outside `k ≤ N` are unused. -/
def coordinateDerivativeProduct {N : ℕ} (orders : Fin N → ℕ) :
    ℕ → ((Fin N → ℝ) → ℝ) → (Fin N → ℝ) → ℝ
  | 0, g, x => g x
  | k + 1, g, x =>
    if hk : k < N then
      iteratedDeriv (orders ⟨k, hk⟩)
        (fun s => coordinateDerivativeProduct orders k g (Function.update x ⟨k, hk⟩ s))
        (x ⟨k, hk⟩)
    else coordinateDerivativeProduct orders k g x

private theorem continuous_update_value {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    Continuous (fun s : ℝ => Function.update x i s) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact continuous_id
  · simpa only [Function.update_of_ne h] using
      (continuous_const : Continuous (fun _ : ℝ => x j))

/-- The product of coordinate derivatives respects local identities on an
open set, including the strict chamber used in the Doob formula. -/
theorem coordinateDerivativeProduct_congrOn {N : ℕ} (orders : Fin N → ℕ)
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {f g : (Fin N → ℝ) → ℝ} (h : EqOn f g U)
    (k : ℕ) : EqOn (coordinateDerivativeProduct orders k f)
      (coordinateDerivativeProduct orders k g) U := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro x hx
    by_cases hk : k < N
    · rw [coordinateDerivativeProduct, coordinateDerivativeProduct, dite_eq_left hk, dite_eq_left hk]
      apply Filter.EventuallyEq.iteratedDeriv_eq
      let i : Fin N := ⟨k, hk⟩
      have hu : ∀ᶠ s in 𝓝 (x i), Function.update x i s ∈ U :=
        (continuous_update_value x i).continuousAt.preimage_mem_nhds
          (hU.mem_nhds (by simpa using hx))
      filter_upwards [hu] with s hs
      exact ih hs
    · simp only [coordinateDerivativeProduct, dite_eq_right hk]
      exact ih hx

private theorem rowDet_expand {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i) := by
  simpa only [Matrix.det_transpose, Matrix.transpose_apply] using Matrix.det_apply' M.transpose

/-- Repeated derivatives in one coordinate differentiate only the corresponding row. -/
theorem iteratedDeriv_update_row_det {N : ℕ} (f : Fin N → Fin N → ℝ → ℝ)
    (x : Fin N → ℝ) (k : Fin N) (m : ℕ)
    (hf : ∀ j, ContDiffAt ℝ m (f k j) (x k)) :
    iteratedDeriv m (fun s => (Matrix.of (fun i j => f i j (Function.update x k s i))).det)
      (x k) =
      (Matrix.of (fun i j => if i = k then iteratedDeriv m (f i j) (x i) else f i j (x i))).det := by
  classical
  let c : Equiv.Perm (Fin N) → ℝ := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i ∈ Finset.univ.erase k, f i (σ i) (x i)
  have hprod (σ : Equiv.Perm (Fin N)) (s : ℝ) :
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i, f i (σ i) (Function.update x k s i)) =
        c σ * f k (σ k) s := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), Function.update_self]
    simp only [c, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hdet : (fun s => (Matrix.of (fun i j => f i j (Function.update x k s i))).det) =
      fun s => ∑ σ : Equiv.Perm (Fin N), c σ * f k (σ k) s := by
    funext s
    rw [rowDet_expand]
    apply Finset.sum_congr rfl
    intro σ _
    exact hprod σ s
  have hsmooth (σ : Equiv.Perm (Fin N)) :
      ContDiffAt ℝ m (fun s => c σ * f k (σ k) s) (x k) :=
    contDiffAt_const.mul (hf (σ k))
  rw [hdet, iteratedDeriv_fun_sum (fun σ _ => hsmooth σ), rowDet_expand]
  apply Finset.sum_congr rfl
  intro σ _
  rw [iteratedDeriv_const_mul (c σ) (hf (σ k))]
  simp only [Matrix.of_apply]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), ite_eq_left rfl]
  simp only [c, mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  rw [ite_eq_right (Finset.ne_of_mem_erase hi)]

/-- An initial segment of the coordinate product produces the corresponding
rowwise derivative orders. Smoothness is needed only at interior points of
one open coordinate carrier. -/
theorem coordinateDerivativeProduct_det {N : ℕ} {U : Set ℝ} (hU : IsOpen U)
    (f : Fin N → Fin N → ℝ → ℝ) (orders : Fin N → ℕ)
    (hf : ∀ i j, ContDiffOn ℝ (orders i) (f i j) U) (k : ℕ) (hk : k ≤ N) :
    ∀ x : Fin N → ℝ, (∀ i, x i ∈ U) →
      coordinateDerivativeProduct orders k (fun z => (Matrix.of (fun i j => f i j (z i))).det) x =
        (Matrix.of (fun i j => if i.val < k then iteratedDeriv (orders i) (f i j) (x i)
          else f i j (x i))).det := by
  induction k with
  | zero => simp [coordinateDerivativeProduct]
  | succ k ih =>
    intro x hx
    have hkN : k < N := hk
    let b : Fin N := ⟨k, hkN⟩
    let g : Fin N → Fin N → ℝ → ℝ := fun i j =>
      if (i.val < k) then iteratedDeriv (orders i) (f i j) else f i j
    rw [coordinateDerivativeProduct, dite_eq_left hkN]
    have he : (fun s => coordinateDerivativeProduct orders k
          (fun z => (Matrix.of (fun i j => f i j (z i))).det) (Function.update x b s))
        =ᶠ[𝓝 (x b)] (fun s => (Matrix.of (fun i j => g i j (Function.update x b s i))).det) := by
      filter_upwards [hU.mem_nhds (hx b)] with s hs
      rw [ih (by omega) (Function.update x b s) (by
        intro i
        by_cases hi : i = b
        · subst i
          simpa using hs
        · simpa only [Function.update_of_ne hi] using hx i)]
      congr 1
      ext i j
      simp only [Matrix.of_apply, g, ite_apply]
    rw [he.iteratedDeriv_eq]
    have hg (j : Fin N) : ContDiffAt ℝ (orders b) (g b j) (x b) := by
      simpa only [g, b, lt_self_iff_false, ite_false] using
        (hf b j).contDiffAt (hU.mem_nhds (hx b))
    rw [iteratedDeriv_update_row_det g x b (orders b) hg]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    by_cases hi : i = b
    · subst i
      simp [g, b]
    · rw [ite_eq_right hi]
      have hlt : i.val < k + 1 ↔ i.val < k := by
        have hv : i.val ≠ k := fun h => hi (Fin.ext h)
        omega
      simp only [hlt, g, ite_apply]

/-- Multiplication by constants commutes with the coordinate derivative product. -/
theorem coordinateDerivativeProduct_const_mul {N : ℕ} (orders : Fin N → ℕ)
    (c : ℝ) (g : (Fin N → ℝ) → ℝ) (k : ℕ) (x : Fin N → ℝ) :
    coordinateDerivativeProduct orders k (fun a => c * g a) x =
      c * coordinateDerivativeProduct orders k g x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < N
    · simp only [coordinateDerivativeProduct, dite_eq_left hk]
      simp_rw [ih]
      exact iteratedDeriv_const_mul_field c _
    · simpa only [coordinateDerivativeProduct, dite_eq_right hk] using ih x

/-- The derivative order for the source coordinate `i+1` in (102). -/
def rightEdgeDerivativeOrders {N : ℕ} (i : Fin N) : ℕ := N - (i.val + 1)

theorem sum_rightEdgeDerivativeOrders (N : ℕ) :
    (∑ i : Fin N, rightEdgeDerivativeOrders i) = N * (N - 1) / 2 := by
  simp_rw [rightEdgeDerivativeOrders, ← Fin.val_rev]
  change (∑ i : Fin N, (Fin.revPerm i).val) = _
  rw [Equiv.sum_comp Fin.revPerm, ← Finset.sum_range_id]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => j) N

/-- The factorial normalization of the uniform array fibre in (96). -/
def section6FibreNormalizer (N : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico 1 N, (j.factorial : ℝ)

theorem section6FibreNormalizer_pos (N : ℕ) : 0 < section6FibreNormalizer N := by
  unfold section6FibreNormalizer
  exact Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos j)

/-- The normalized product in (102) acting on the profile after multiplication by
the Vandermonde. -/
def section6NormalizedNegativeDerivatives {N : ℕ}
    (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  ((-1 : ℝ) ^ (∑ i : Fin N, rightEdgeDerivativeOrders i) / section6FibreNormalizer N) *
    coordinateDerivativeProduct rightEdgeDerivativeOrders N f x

/-- The differential inverse (102) on a scalar profile of the starting row. -/
def section6RightEdgeInverse {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  section6NormalizedNegativeDerivatives (fun z => g z * vandermonde z) x

private theorem sum_range_real_nat (N : ℕ) :
    (∑ k ∈ Finset.range N, (k : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The exponential in (45) is the same exponential as in the Doob law (24). -/
theorem section6_level_exponent_eq_vandermondeEigenvalue (C : Coefficients) (N : ℕ) :
    (∑ k ∈ Finset.Ico 1 N, (k : ℝ) * C.c N k) = vandermondeEigenvalue C N := by
  cases N with
  | zero => simp [vandermondeEigenvalue]
  | succ N =>
    rw [Finset.sum_Ico_eq_sub _ (Nat.succ_pos N)]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    have hsum (n : ℕ) :
        (∑ k ∈ Finset.range n, (k : ℝ) * C.c n k) = vandermondeEigenvalue C n := by
      induction n with
      | zero => simp [vandermondeEigenvalue]
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hs : (∑ k ∈ Finset.range n, (k : ℝ) * C.c (n + 1) k) =
            (∑ k ∈ Finset.range n, (k : ℝ) * C.c n k) +
              2 * C.a₂ * ∑ k ∈ Finset.range n, (k : ℝ) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          unfold Coefficients.c
          push_cast
          ring
        rw [hs, ih, sum_range_real_nat]
        unfold vandermondeEigenvalue Coefficients.c
        push_cast
        ring
    exact hsum _

/-- The explicit Doob and uniform-fibre density which occurs inside the
right-edge inverse in (105). `ReflectedArraySupport` uses (46). -/
def section6DoobGibbsDensity {I : Interval} {C : Coefficients} {N : ℕ}
    (p : LevelTransitions I C N) (t : ℝ) (x : Fin N → ℝ) (A : ReflectedArray N) : ℝ := by
  classical
  exact if ReflectedArraySupport I A then
    doobDensity C (levelDensity p N) t x (reflectedArrayTop A) *
      (section6FibreNormalizer N / vandermonde (reflectedArrayTop A))
  else 0

/-- The half-open inequalities in (46) force the top row to be strict. -/
theorem ReflectedArrayInterlaces.strictMono_top {N : ℕ} {A : ReflectedArray N}
    (hA : ReflectedArrayInterlaces A) : StrictMono (reflectedArrayTop A) := by
  cases N with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hn : 1 ≤ n := by have := i.isLt; omega
    have hi := hA n hn (Nat.lt_succ_self _) i
    exact hi.1.trans_le hi.2

/-- After cancelling the Vandermondes, the profile inside (105) has this
smooth representative on the whole interior product, including coincident starts. -/
def section6CancelledDoobGibbsProfile {I : Interval} {C : Coefficients} {N : ℕ}
    (p : LevelTransitions I C N) (t : ℝ) (x : Fin N → ℝ) (A : ReflectedArray N) : ℝ :=
  (Real.exp (-t * vandermondeEigenvalue C N) * section6FibreNormalizer N) *
    reflectedArrayDeterminantDensity I (fun i => levelDensity p N t (x i)) A

theorem section6DoobGibbsDensity_mul_vandermonde {I : Interval} {C : Coefficients} {N : ℕ}
    (p : LevelTransitions I C N) (t : ℝ) (A : ReflectedArray N) :
    Set.EqOn (fun z => section6DoobGibbsDensity p t z A * vandermonde z)
      (fun z => section6CancelledDoobGibbsProfile p t z A) {z | strictChamber I z} := by
  classical
  intro z hz
  change section6DoobGibbsDensity p t z A * vandermonde z = section6CancelledDoobGibbsProfile p t z A
  unfold section6DoobGibbsDensity section6CancelledDoobGibbsProfile reflectedArrayDeterminantDensity
  by_cases hA : ReflectedArraySupport I A
  · rw [ite_eq_left hA, ite_eq_left hA]
    have hzv := (vandermonde_pos_of_strictMono hz.2).ne'
    have hyv := (vandermonde_pos_of_strictMono hA.2.strictMono_top).ne'
    let D := (Matrix.of fun i j : Fin N => levelDensity p N t (z i) (reflectedArrayTop A j)).det
    change (Real.exp (-t * vandermondeEigenvalue C N) * vandermonde (reflectedArrayTop A) /
        vandermonde z * D) * (section6FibreNormalizer N / vandermonde (reflectedArrayTop A)) *
        vandermonde z = Real.exp (-t * vandermondeEigenvalue C N) * section6FibreNormalizer N * D
    field_simp [hzv, hyv]
  · rw [ite_eq_right hA, ite_eq_right hA, mul_zero, zero_mul]

/-- The continuation of (105) prescribed in the paper by first cancelling the
Vandermondes. It also matches (45) at weakly ordered or colliding starts. -/
theorem section6NormalizedNegativeDerivatives_cancelledDoobGibbsProfile
    {I : Interval} {C : Coefficients} {N : ℕ} (p : LevelTransitions I C N)
    (hN : 0 < N) (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier)
    (A : ReflectedArray N) :
    section6NormalizedNegativeDerivatives (fun z => section6CancelledDoobGibbsProfile p t z A) x =
      reflectedArrayDensity p x t A := by
  classical
  by_cases hA : ReflectedArraySupport I A
  · let y := reflectedArrayTop A
    let c := Real.exp (-t * vandermondeEigenvalue C N) * section6FibreNormalizer N
    let f : Fin N → Fin N → ℝ → ℝ := fun _ j s => levelDensity p N t s (y j)
    have hProfile : (fun z => section6CancelledDoobGibbsProfile p t z A) =
        fun z => c * (Matrix.of (fun i j => f i j (z i))).det := by
      funext z
      rw [section6CancelledDoobGibbsProfile, reflectedArrayDeterminantDensity, ite_eq_left hA]
    have hP : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => levelDensity p N t z.1 z.2)
        (I.carrier ×ˢ I.carrier) := by
      unfold levelDensity
      rw [dite_eq_left ⟨hN, le_rfl⟩]
      exact (p ⟨N - 1, by omega⟩).smooth t ht
    have hyI (j : Fin N) : y j ∈ I.carrier := by
      let a : ReflectedArraySite N := ⟨⟨N - 1, by omega⟩,
        ⟨j.val, by change j.val < N - 1 + 1; have := j.isLt; omega⟩⟩
      change reflectedArrayEntry A (N - 1) j.val ∈ I.carrier
      rw [show reflectedArrayEntry A (N - 1) j.val = A a from reflectedArrayEntry_site A a]
      exact hA.1 a
    have hF (i j : Fin N) : ContDiffOn ℝ (rightEdgeDerivativeOrders i) (f i j) I.carrier := by
      have hg : ContDiff ℝ ∞ (fun s : ℝ => (s, y j)) := contDiff_id.prodMk contDiff_const
      apply (hP.comp hg.contDiffOn (fun z hz => ⟨hz, hyI j⟩)).of_le
      exact WithTop.coe_le_coe.mpr le_top
    unfold section6NormalizedNegativeDerivatives
    rw [hProfile, coordinateDerivativeProduct_const_mul,
      coordinateDerivativeProduct_det I.isOpen_carrier f rightEdgeDerivativeOrders hF N le_rfl x hx,
      sum_rightEdgeDerivativeOrders]
    unfold reflectedArrayDensity reflectedArrayDeterminantDensity reflectedArrayPrefactor
    rw [ite_eq_left hA, section6_level_exponent_eq_vandermondeEigenvalue]
    simp_rw [reflectedArrayTerminalFunctions_eq_derivative]
    have hM : (Matrix.of (fun i j : Fin N => if i.val < N then
          iteratedDeriv (rightEdgeDerivativeOrders i) (f i j) (x i) else f i j (x i))).det =
        (Matrix.of (fun i j : Fin N => iteratedDeriv (N - (i.val + 1))
          (fun u : ℝ => levelDensity p N t u (reflectedArrayTop A j)) (x i))).det := by
      congr 1
      ext i j
      simp [f, y, rightEdgeDerivativeOrders]
    rw [hM]
    dsimp [c]
    field_simp [(section6FibreNormalizer_pos N).ne']
  · simp only [section6NormalizedNegativeDerivatives, section6CancelledDoobGibbsProfile,
      ite_eq_right hA, reflectedArrayDensity, reflectedArrayDeterminantDensity, mul_zero]
    have hz : coordinateDerivativeProduct (N := N) rightEdgeDerivativeOrders N (fun _ => 0) x = 0 :=
      by simpa only [zero_mul] using
        (coordinateDerivativeProduct_const_mul rightEdgeDerivativeOrders
          (0 : ℝ) (fun _ : Fin N → ℝ => 0) N x)
    rw [hz, mul_zero]

/-- The exact pointwise calculation in Proposition 6.7 on a strict starting row. -/
theorem section6RightEdgeInverse_doobGibbsDensity {I : Interval} {C : Coefficients} {N : ℕ}
    (p : LevelTransitions I C N) (hN : 0 < N) (t : ℝ) (ht : 0 < t)
    (x : Fin N → ℝ) (hx : strictChamber I x) (A : ReflectedArray N) :
    section6RightEdgeInverse (fun z => section6DoobGibbsDensity p t z A) x =
      reflectedArrayDensity p x t A := by
  unfold section6RightEdgeInverse
  rw [section6NormalizedNegativeDerivatives, coordinateDerivativeProduct_congrOn
    rightEdgeDerivativeOrders (isOpen_strictChamber I N)
      (section6DoobGibbsDensity_mul_vandermonde p t A) N hx]
  exact section6NormalizedNegativeDerivatives_cancelledDoobGibbsProfile p hN t ht x hx.1 A

/-- The integral of the explicit inverse density defines exactly the signed
measure (45). The named scalar derivative bounds supply finite variation. -/
theorem section6RightEdgeInverse_doobGibbs_signedMeasure {I : Interval} {C : Coefficients} {N : ℕ}
    (p : LevelTransitions I C N) (hBounds : ReflectedStartDerivativeBounds p)
    (hN : 0 < N) (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ) (hx : strictChamber I x) :
    let inverseDensity := fun A : ReflectedArray N =>
      section6RightEdgeInverse (fun z => section6DoobGibbsDensity p t z A) x
    Integrable inverseDensity (reflectedArrayReference I N) ∧
      (reflectedArrayReference I N).withDensityᵥ inverseDensity =
        (reflectedArrayReference I N).withDensityᵥ (reflectedArrayDensity p x t) := by
  dsimp only
  simp_rw [section6RightEdgeInverse_doobGibbsDensity p hN t ht x hx]
  exact ⟨integrable_reflectedArrayDensity_of_startDerivativeBounds p hBounds x hx.1 t ht, trivial⟩

end
end ExactSolIPS
