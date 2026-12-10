import ExactSolIPS.TransitionExpectations
import InfiniteDyson.FiniteMarkedTransfer
import InfiniteDyson.FiniteGaussianAndreiefChain

open MeasureTheory
open scoped BigOperators Classical Matrix

namespace ExactSolIPS

noncomputable section

/-- Lebesgue reference on the physical interval with selected Dirac
insertions at this observation level. -/
def markedScalarMeasure {ι : Type*} (I : Interval) (S : Finset ι)
    (level : ι → ℕ) (z : ι → ℝ) (a : ℕ) : Measure ℝ :=
  volume.restrict I.carrier + ∑ i ∈ S.filter (fun i => level i = a), Measure.dirac (z i)

instance sigmaFinite_markedScalarMeasure {ι : Type*} (I : Interval) (S : Finset ι)
    (level : ι → ℕ) (z : ι → ℝ) (a : ℕ) :
    SigmaFinite (markedScalarMeasure I S level z a) := by
  unfold markedScalarMeasure
  infer_instance

theorem integral_markedScalarMeasure {ι : Type*} (I : Interval) (S : Finset ι)
    (level : ι → ℕ) (z : ι → ℝ) (a : ℕ) (f : ℝ → ℝ)
    (hf : IntegrableOn f I.carrier volume) :
    Integrable f (markedScalarMeasure I S level z a) ∧
      (∫ y, f y ∂markedScalarMeasure I S level z a) =
        (∫ y in I.carrier, f y) + ∑ i ∈ S.filter (fun i => level i = a), f (z i) := by
  let E := S.filter (fun i => level i = a)
  have hd (i : ι) : Integrable f (Measure.dirac (z i)) := integrable_dirac enorm_lt_top
  have hs : Integrable f (∑ i ∈ E, Measure.dirac (z i)) :=
    integrable_finsetSum_measure.2 (fun i _ => hd i)
  refine ⟨Integrable.add_measure hf hs, ?_⟩
  unfold markedScalarMeasure
  rw [integral_add_measure hf hs, integral_finsetSum_measure (fun i _ => hd i)]
  simp only [integral_dirac, E]

/-- Marked rows remain supported on the physical interval. -/
theorem ae_mem_markedScalarMeasure {ι : Type*} (I : Interval) (S : Finset ι)
    (level : ι → ℕ) (z : ι → ℝ) (hz : ∀ i ∈ S, z i ∈ I.carrier) (a : ℕ) :
    ∀ᵐ y ∂markedScalarMeasure I S level z a, y ∈ I.carrier := by
  have hI := I.measurableSet_carrier
  change markedScalarMeasure I S level z a I.carrierᶜ = 0
  unfold markedScalarMeasure
  rw [Measure.add_apply, Measure.restrict_apply hI.compl, Set.compl_inter_self, measure_empty,
    Measure.finsetSum_apply _ _ _, zero_add]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Measure.dirac_apply' _ hI.compl, Set.indicator_of_notMem]
  simpa using hz i (Finset.mem_filter.mp hi).1

/-- The terminal scalar function at a given level, with a contribution
from every selected later mark. -/
def markedContinuation {ι : Type*} (P : ℕ → ℝ → ℝ) (p : ℕ → ℕ → ℝ → ℝ → ℝ)
    (S : Finset ι) (level : ι → ℕ) (z c : ι → ℝ) (a : ℕ) (x : ℝ) : ℝ :=
  P a x + ∑ i ∈ S.filter (fun i => a < level i), p a (level i) x (z i) * c i

/-- The scalar one-step pairing with marks follows from ordinary backward
propagation and scalar Chapman–Kolmogorov, with their product integrability
stated at the exact levels used. -/
theorem integral_markedContinuation_step {ι : Type*} (I : Interval)
    (P : ℕ → ℝ → ℝ) (p : ℕ → ℕ → ℝ → ℝ → ℝ)
    (S : Finset ι) (level : ι → ℕ) (z c : ι → ℝ)
    (hrec : ∀ i ∈ S, c i = markedContinuation P p S level z c (level i) (z i))
    (a : ℕ) (x : ℝ)
    (hP : IntegrableOn (fun y => p a (a+1) x y * P (a+1) y) I.carrier volume ∧
      (∫ y in I.carrier, p a (a+1) x y * P (a+1) y) = P a x)
    (hprop : ∀ i ∈ S, a+1 < level i →
      IntegrableOn (fun y => p a (a+1) x y * p (a+1) (level i) y (z i)) I.carrier volume ∧
      (∫ y in I.carrier, p a (a+1) x y * p (a+1) (level i) y (z i)) =
        p a (level i) x (z i)) :
    let f := fun y => p a (a+1) x y * markedContinuation P p S level z c (a+1) y
    Integrable f (markedScalarMeasure I S level z (a+1)) ∧
      (∫ y, f y ∂markedScalarMeasure I S level z (a+1)) = markedContinuation P p S level z c a x := by
  let ν : Measure ℝ := volume.restrict I.carrier
  let E := S.filter (fun i => level i = a+1)
  let L := S.filter (fun i => a+1 < level i)
  let F (y : ℝ) := p a (a+1) x y * markedContinuation P p S level z c (a+1) y
  let G (i : ι) (y : ℝ) := (p a (a+1) x y * p (a+1) (level i) y (z i)) * c i
  have hF : F = fun y => p a (a+1) x y * P (a+1) y + ∑ i ∈ L, G i y := by
    funext y
    simp only [F, G, L, markedContinuation, mul_add, Finset.mul_sum, mul_assoc]
  have hG (i : ι) (hi : i ∈ L) : Integrable (G i) ν ∧
      (∫ y, G i y ∂ν) = p a (level i) x (z i) * c i := by
    have h := hprop i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    refine ⟨h.1.mul_const _, ?_⟩
    change (∫ y in I.carrier, (p a (a+1) x y * p (a+1) (level i) y (z i)) * c i) = _
    rw [integral_mul_const, h.2]
  have hL : Integrable (fun y => ∑ i ∈ L, G i y) ν :=
    integrable_finsetSum L (fun i hi => (hG i hi).1)
  have hvol : Integrable F ν := hF ▸ hP.1.add hL
  have hsum := integral_markedScalarMeasure I S level z (a+1) F hvol
  refine ⟨hsum.1, ?_⟩
  change (∫ y, F y ∂markedScalarMeasure I S level z (a+1)) = _
  rw [hsum.2]
  have hE (i : ι) (hi : i ∈ E) :
      F (z i) = p a (level i) x (z i) * c i := by
    have hmem := Finset.mem_filter.mp hi
    have h := hrec i hmem.1
    rw [hmem.2] at h
    rw [hmem.2]
    simp only [F, ← h]
  have hν : (∫ y, F y ∂ν) = P a x + ∑ i ∈ L, p a (level i) x (z i) * c i := by
    rw [hF, integral_add hP.1 hL, integral_finsetSum L (fun i hi => (hG i hi).1)]
    change (∫ y in I.carrier, p a (a+1) x y * P (a+1) y) + _ = _
    rw [hP.2]
    exact congrArg (P a x + ·) (Finset.sum_congr rfl fun i hi => (hG i hi).2)
  have hdisj : Disjoint L E := by
    apply Finset.disjoint_left.mpr
    intro i hLi hEi
    have hl := (Finset.mem_filter.mp hLi).2
    have he := (Finset.mem_filter.mp hEi).2
    omega
  have hunion : L ∪ E = S.filter (fun i => a < level i) := by
    ext i
    simp only [L, E, Finset.mem_union, Finset.mem_filter, ← and_or_left]
    exact and_congr_right (fun _ => by omega)
  rw [hν, Finset.sum_congr rfl hE, add_assoc, ← Finset.sum_union hdisj, hunion]
  rfl

/-- The backward contraction of the actual scalar links. The argument counts
contractions completed from the terminal observation at index `m`. -/
def markedBackwardFold {ι : Type*} (I : Interval) (p : ℕ → ℕ → ℝ → ℝ → ℝ)
    (S : Finset ι) (level : ι → ℕ) (z : ι → ℝ) (m : ℕ)
    (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => g
  | d + 1 => fun x =>
      ∫ y, p (m - d - 1) (m - d) x y * markedBackwardFold I p S level z m g d y
        ∂markedScalarMeasure I S level z (m - d)

/-- All scalar contractions agree with the continuation determined by
the marks. The terminal row includes its marks when it is integrated by
the preceding link or by the initial pairing in a one-time observation. -/
theorem markedBackwardFold_eq_continuation {ι : Type*} (I : Interval)
    (P : ℕ → ℝ → ℝ) (p : ℕ → ℕ → ℝ → ℝ → ℝ)
    (S : Finset ι) (level : ι → ℕ) (z c : ι → ℝ) (m : ℕ)
    (hz : ∀ i ∈ S, z i ∈ I.carrier) (hlev : ∀ i ∈ S, level i ≤ m)
    (hrec : ∀ i ∈ S, c i = markedContinuation P p S level z c (level i) (z i))
    (hP : ∀ a < m, ∀ x ∈ I.carrier,
      IntegrableOn (fun y => p a (a+1) x y * P (a+1) y) I.carrier volume ∧
      (∫ y in I.carrier, p a (a+1) x y * P (a+1) y) = P a x)
    (hprop : ∀ a < m, ∀ x ∈ I.carrier, ∀ i ∈ S, a+1 < level i →
      IntegrableOn (fun y => p a (a+1) x y * p (a+1) (level i) y (z i)) I.carrier volume ∧
      (∫ y in I.carrier, p a (a+1) x y * p (a+1) (level i) y (z i)) =
        p a (level i) x (z i))
    (d : ℕ) (hd : d ≤ m) (x : ℝ) (hx : x ∈ I.carrier) :
    markedBackwardFold I p S level z m (P m) d x =
      markedContinuation P p S level z c (m - d) x := by
  induction d generalizing x with
  | zero =>
      have hEmpty : S.filter (fun i => m < level i) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i hi => not_lt_of_ge (hlev i hi)
      simp [markedBackwardFold, markedContinuation, hEmpty]
  | succ d ih =>
      let a := m - d - 1
      have ha : a + 1 = m - d := by dsimp [a]; omega
      have ham : a < m := by dsimp [a]; omega
      have hstep := integral_markedContinuation_step I P p S level z c hrec a x
        (hP a ham x hx) (hprop a ham x hx)
      rw [ha] at hstep
      calc
        _ = ∫ y, p a (m - d) x y * markedContinuation P p S level z c (m - d) y
              ∂markedScalarMeasure I S level z (m - d) := by
          rw [markedBackwardFold]
          apply integral_congr_ae
          filter_upwards [ae_mem_markedScalarMeasure I S level z hz (m-d)] with y hy
          rw [ih (by omega) y hy]
        _ = _ := hstep.2

/-- Pairing the initial row with the marked continuation gives the
unmarked Gram entry plus one contribution for each selected mark. -/
theorem integral_initial_markedContinuation {ι : Type*} (I : Interval)
    (P : ℕ → ℝ → ℝ) (p : ℕ → ℕ → ℝ → ℝ → ℝ)
    (S : Finset ι) (level : ι → ℕ) (z c u : ι → ℝ) (f : ℝ → ℝ)
    (hrec : ∀ i ∈ S, c i = markedContinuation P p S level z c (level i) (z i))
    (b : ℝ)
    (hbase : IntegrableOn (fun y => f y * P 0 y) I.carrier volume ∧
      (∫ y in I.carrier, f y * P 0 y) = b)
    (hforward : ∀ i ∈ S, 0 < level i →
      IntegrableOn (fun y => f y * p 0 (level i) y (z i)) I.carrier volume ∧
      (∫ y in I.carrier, f y * p 0 (level i) y (z i)) = u i)
    (hnow : ∀ i ∈ S, level i = 0 → f (z i) = u i) :
    let F := fun y => f y * markedContinuation P p S level z c 0 y
    Integrable F (markedScalarMeasure I S level z 0) ∧
      (∫ y, F y ∂markedScalarMeasure I S level z 0) = b + ∑ i ∈ S, u i * c i := by
  let ν : Measure ℝ := volume.restrict I.carrier
  let E := S.filter (fun i => level i = 0)
  let L := S.filter (fun i => 0 < level i)
  let F (y : ℝ) := f y * markedContinuation P p S level z c 0 y
  let G (i : ι) (y : ℝ) := (f y * p 0 (level i) y (z i)) * c i
  have hF : F = fun y => f y * P 0 y + ∑ i ∈ L, G i y := by
    funext y
    simp only [F, G, L, markedContinuation, mul_add, Finset.mul_sum, mul_assoc]
  have hG (i : ι) (hi : i ∈ L) : Integrable (G i) ν ∧ (∫ y, G i y ∂ν) = u i * c i := by
    have h := hforward i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    refine ⟨h.1.mul_const _, ?_⟩
    change (∫ y in I.carrier, (f y * p 0 (level i) y (z i)) * c i) = _
    rw [integral_mul_const, h.2]
  have hL : Integrable (fun y => ∑ i ∈ L, G i y) ν :=
    integrable_finsetSum L (fun i hi => (hG i hi).1)
  have hsum := integral_markedScalarMeasure I S level z 0 F (hF ▸ hbase.1.add hL)
  refine ⟨hsum.1, ?_⟩
  change (∫ y, F y ∂markedScalarMeasure I S level z 0) = _
  rw [hsum.2]
  have hE (i : ι) (hi : i ∈ E) : F (z i) = u i * c i := by
    have hh := Finset.mem_filter.mp hi
    have hs := hrec i hh.1
    rw [hh.2] at hs
    simp only [F, ← hs, hnow i hh.1 hh.2]
  have hν : (∫ y, F y ∂ν) = b + ∑ i ∈ L, u i * c i := by
    rw [hF, integral_add hbase.1 hL, integral_finsetSum L (fun i hi => (hG i hi).1)]
    change (∫ y in I.carrier, f y * P 0 y) + _ = _
    rw [hbase.2]
    exact congrArg (b + ·) (Finset.sum_congr rfl fun i hi => (hG i hi).2)
  have hdisj : Disjoint L E := by
    apply Finset.disjoint_left.mpr
    intro i hLi hEi
    exact (Nat.ne_of_gt (Finset.mem_filter.mp hLi).2) (Finset.mem_filter.mp hEi).2
  have hunion : L ∪ E = S := by
    ext i
    simp only [L, E, Finset.mem_union, Finset.mem_filter, ← and_or_left, and_iff_left_iff_imp]
    omega
  rw [hν, Finset.sum_congr rfl hE, add_assoc, ← Finset.sum_union hdisj, hunion]

/-- The forward transfer matrix has support only on strictly later marks. -/
def markedForwardMatrix {m k : ℕ} (p : ℕ → ℕ → ℝ → ℝ → ℝ)
    (level : Fin k → Fin m) (z : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => if level i < level j then p (level i).val (level j).val (z i) (z j) else 0

/-- Solving the finite strictly forward system gives the continuation
at each active mark. This is also used for positive norm envelopes. -/
theorem markedContinuation_resolvent {N m k : ℕ}
    (P : ℕ → Fin N → ℝ → ℝ) (p : ℕ → ℕ → ℝ → ℝ → ℝ)
    (S : Finset (Fin k)) (level : Fin k → Fin m) (z : Fin k → ℝ) :
    let D := Matrix.diagonal (fun i => if i ∈ S then (1 : ℝ) else 0)
    let V := Matrix.of (fun a j => P (level a).val j (z a))
    let W := markedForwardMatrix p level z
    let R := (1 - W * D)⁻¹ * V
    ∀ j a, a ∈ S → R a j =
      markedContinuation (fun l => P l j) p S (fun i => (level i).val) z
        (fun i => R i j) (level a).val (z a) := by
  let lev (a : Fin k) := (level a).val
  let d (a : Fin k) := if a ∈ S then (1 : ℝ) else 0
  let D := Matrix.diagonal d
  let V := Matrix.of (fun a j => P (lev a) j (z a))
  let W := markedForwardMatrix p level z
  let R := (1 - W * D)⁻¹ * V
  have hWD (i j : Fin k) (hij : ¬ level i < level j) : (W * D) i j = 0 := by
    rw [Matrix.mul_diagonal]
    simp [W, markedForwardMatrix, hij]
  have hunit : IsUnit (1 - W * D).det :=
    InfiniteDyson.strictLevelTransfer_det_one_sub level (W * D) hWD ▸ isUnit_one
  have hsolve : (1 - W * D) * R = V := by
    unfold R
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
  have hrec' : R = V + (W * D) * R := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at hsolve
    exact hsolve
  have hWDentry (a i : Fin k) : (W * D) a i = W a i * d i := by
    rw [Matrix.mul_diagonal]
  change ∀ (j : Fin N) (a : Fin k), a ∈ S → R a j =
    markedContinuation (fun l => P l j) p S lev z (fun i => R i j) (lev a) (z a)
  intro j a _ha
  have h := congrArg (fun M : Matrix (Fin k) (Fin N) ℝ => M a j) hrec'
  simp only [Matrix.add_apply, V, Matrix.of_apply] at h
  rw [h, markedContinuation]
  congr 1
  rw [Matrix.mul_apply]
  simp_rw [hWDentry]
  rw [Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [d, hi])]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [W, markedForwardMatrix, Matrix.of_apply, d, lev, Fin.lt_def, ite_eq_left hi, mul_one]
  by_cases hlt : (level a).val < (level i).val <;> simp [hlt]

/-- The marked Gram matrix for the fixed-row continuum chain in (88).
It uses only scalar propagation, the first-time biorthogonality and the
chronological finite transfer. -/
theorem markedBackwardGram_eq {N m k : ℕ} (I : Interval)
    (Q P : ℕ → Fin N → ℝ → ℝ) (p : ℕ → ℕ → ℝ → ℝ → ℝ)
    (S : Finset (Fin k)) (level : Fin k → Fin (m+1)) (z : Fin k → ℝ)
    (hz : ∀ i ∈ S, z i ∈ I.carrier)
    (hback : ∀ j a, a < m → ∀ x ∈ I.carrier,
      IntegrableOn (fun y => p a (a+1) x y * P (a+1) j y) I.carrier volume ∧
      (∫ y in I.carrier, p a (a+1) x y * P (a+1) j y) = P a j x)
    (hprop : ∀ a < m, ∀ x ∈ I.carrier, ∀ i ∈ S, a+1 < (level i).val →
      IntegrableOn (fun y => p a (a+1) x y * p (a+1) (level i).val y (z i)) I.carrier volume ∧
      (∫ y in I.carrier, p a (a+1) x y * p (a+1) (level i).val y (z i)) =
        p a (level i).val x (z i))
    (hGram : ∀ i j, IntegrableOn (fun y => Q 0 i y * P 0 j y) I.carrier volume ∧
      (∫ y in I.carrier, Q 0 i y * P 0 j y) = (1 : Matrix (Fin N) (Fin N) ℝ) i j)
    (hforward : ∀ i a, a ∈ S → 0 < (level a).val →
      IntegrableOn (fun y => Q 0 i y * p 0 (level a).val y (z a)) I.carrier volume ∧
      (∫ y in I.carrier, Q 0 i y * p 0 (level a).val y (z a)) = Q (level a).val i (z a)) :
    let μ := markedScalarMeasure I S (fun i => (level i).val) z
    let D := Matrix.diagonal (fun i => if i ∈ S then (1 : ℝ) else 0)
    let U := Matrix.of (fun i a => Q (level a).val i (z a))
    let V := Matrix.of (fun a j => P (level a).val j (z a))
    let W := markedForwardMatrix p level z
    (∀ i j, Integrable (fun y =>
      Q 0 i y * markedBackwardFold I p S (fun a => (level a).val) z m
        (P m j) m y) (μ 0)) ∧
    (Matrix.of fun i j => ∫ y, Q 0 i y * markedBackwardFold I p S
      (fun a => (level a).val) z m (P m j) m y ∂μ 0) =
      1 + (U * D) * ((1 - W * D)⁻¹ * V) := by
  let lev (a : Fin k) := (level a).val
  let d (a : Fin k) := if a ∈ S then (1 : ℝ) else 0
  let D := Matrix.diagonal d
  let U := Matrix.of (fun i a => Q (lev a) i (z a))
  let V := Matrix.of (fun a j => P (lev a) j (z a))
  let W := markedForwardMatrix p level z
  let R := (1 - W * D)⁻¹ * V
  have hrec (j : Fin N) (a : Fin k) (ha : a ∈ S) :
      R a j = markedContinuation (fun l => P l j) p S lev z (fun i => R i j) (lev a) (z a) :=
    markedContinuation_resolvent P p S level z j a ha
  let F (i j : Fin N) (y : ℝ) :=
    Q 0 i y * markedBackwardFold I p S lev z m (P m j) m y
  have hEq (i j : Fin N) :
      F i j =ᵐ[markedScalarMeasure I S lev z 0]
        fun y => Q 0 i y * markedContinuation (fun l => P l j) p S lev z (fun a => R a j) 0 y := by
    filter_upwards [ae_mem_markedScalarMeasure I S lev z hz 0] with y hy
    unfold F
    rw [markedBackwardFold_eq_continuation I (fun l => P l j) p S lev z
      (fun a => R a j) m hz (fun a _ => by
        change (level a).val ≤ m
        exact Nat.le_of_lt_succ (level a).isLt)
      (hrec j) (hback j) hprop m le_rfl y hy, Nat.sub_self]
  have hinit (i j : Fin N) := integral_initial_markedContinuation I (fun l => P l j) p S lev z
    (fun a => R a j) (fun a => U i a) (Q 0 i) (hrec j) _ (hGram i j) (hforward i)
    (fun a _ ha => by simp [U, ha])
  refine ⟨fun i j => (hinit i j).1.congr (hEq i j).symm, ?_⟩
  change (Matrix.of fun i j => ∫ y, F i j y ∂markedScalarMeasure I S lev z 0) =
    1 + (U * D) * R
  ext i j
  rw [Matrix.of_apply, integral_congr_ae (hEq i j), (hinit i j).2,
    Matrix.add_apply, Matrix.mul_apply]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun a _ ha => by
    rw [Matrix.mul_diagonal]; simp [d, ha])]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Matrix.mul_diagonal]
  simp [d, ha]

                                                                         
                                                                              
theorem markedBackwardResolvent_det_eq {N m k : ℕ} (level : Fin k → Fin m)
    (U : Matrix (Fin N) (Fin k) ℝ) (V : Matrix (Fin k) (Fin N) ℝ)
    (W : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    (hW : ∀ i j, ¬ level i < level j → W i j = 0) :
    let D := Matrix.diagonal d
    (1 + (U * D) * ((1 - W * D)⁻¹ * V)).det =
      (1 + U * ((1 - D * W)⁻¹ * D) * V).det := by
  let D := Matrix.diagonal d
  have hWD (i j : Fin k) (hij : ¬ level i < level j) : (W * D) i j = 0 := by
    rw [Matrix.mul_diagonal, hW _ _ hij, zero_mul]
  have hDW (i j : Fin k) (hij : ¬ level i < level j) : (D * W) i j = 0 := by
    rw [Matrix.diagonal_mul, hW _ _ hij, mul_zero]
  let A := 1 - D * W
  let B := 1 - W * D
  have ha : IsUnit A.det := InfiniteDyson.strictLevelTransfer_det_one_sub level _ hDW ▸ isUnit_one
  have hb : IsUnit B.det := InfiniteDyson.strictLevelTransfer_det_one_sub level _ hWD ▸ isUnit_one
  have hp : A * D = D * B := by
    dsimp only [A, B]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have he : D * B⁻¹ = A⁻¹ * D := by
    have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => A⁻¹ * M * B⁻¹) hp
    simpa only [← Matrix.mul_assoc A⁻¹ A D, Matrix.nonsing_inv_mul _ ha, Matrix.one_mul,
      Matrix.mul_assoc (A⁻¹ * D) B B⁻¹, Matrix.mul_nonsing_inv _ hb, Matrix.mul_one,
      ← Matrix.mul_assoc A⁻¹ D B] using h
  change (1 + (U * D) * (B⁻¹ * V)).det = (1 + U * (A⁻¹ * D) * V).det
  rw [← Matrix.mul_assoc (U * D), Matrix.mul_assoc U D, he]

#print axioms integral_markedContinuation_step
#print axioms markedBackwardFold_eq_continuation
#print axioms integral_initial_markedContinuation
#print axioms markedBackwardGram_eq
#print axioms markedBackwardResolvent_det_eq

end
end ExactSolIPS
