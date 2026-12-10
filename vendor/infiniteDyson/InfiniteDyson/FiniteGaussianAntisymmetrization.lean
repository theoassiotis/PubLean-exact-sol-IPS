module

public import InterlacingDiffusions.Analysis.KarlinMcGregor
public import InterlacingDiffusions.Analysis.GaussianDeterminantMass

/-!
Chamber antisymmetrization for the unshifted finite determinantal martingale
representation, Assiotis–Li arXiv:2609.26386v1, Theorem 4.5 at c = 0.
The chamber partition and coordinate measure preservation are reused from pinned
`InterlacingDiffusions.Analysis.OrderedChamberIntegral`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology Classical

namespace InfiniteDyson

/-- A full-space integral splits into all permuted copies of the strict chamber.
No symmetry hypothesis is needed. -/
theorem integral_eq_integral_strictChamber_sum_permutations {n : ℕ}
    (F : (Fin n → ℝ) → ℝ) (hF : Integrable F) :
    (∫ y, F y) = ∫ y in strictChamber n, ∑ σ : Equiv.Perm (Fin n), F (y ∘ σ) := by
  have hcover : ∀ᵐ y : Fin n → ℝ ∂volume,
      y ∈ ⋃ σ : Equiv.Perm (Fin n), permutedStrictChamber σ := by
    rw [iUnion_permutedStrictChamber, volume_pi]
    exact ae_injective_tuple volume n
  have hp (σ : Equiv.Perm (Fin n)) :
      (∫ y in permutedStrictChamber σ, F y) =
        ∫ y in strictChamber n, F (y ∘ σ.symm) := by
    have h := (measurePreserving_coordinatePerm volume σ).setIntegral_preimage_emb
      (coordinatePerm σ).measurableEmbedding (fun y => F (y ∘ σ.symm)) (strictChamber n)
    change (∫ y in permutedStrictChamber σ, F ((y ∘ σ) ∘ σ.symm)
      ∂Measure.pi (fun _ => (volume : Measure ℝ))) = _ at h
    simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, ← volume_pi] using h
  have hi (σ : Equiv.Perm (Fin n)) : IntegrableOn (fun y => F (y ∘ σ)) (strictChamber n) volume := by
    have h := (measurePreserving_coordinatePerm volume σ).integrable_comp_of_integrable hF
    change Integrable (fun y => F (y ∘ σ)) (Measure.pi (fun _ => (volume : Measure ℝ))) at h
    rw [volume_pi]
    exact h.integrableOn
  calc
    _ = ∫ y in ⋃ σ : Equiv.Perm (Fin n), permutedStrictChamber σ, F y := integral_eq_setIntegral hcover F
    _ = ∑ σ : Equiv.Perm (Fin n), ∫ y in permutedStrictChamber σ, F y :=
      integral_iUnion_fintype measurableSet_permutedStrictChamber
        (pairwise_disjoint_permutedStrictChamber n) (fun _ => hF.integrableOn)
    _ = ∑ σ : Equiv.Perm (Fin n), ∫ y in strictChamber n, F (y ∘ σ.symm) := by simp_rw [hp]
    _ = ∑ σ : Equiv.Perm (Fin n), ∫ y in strictChamber n, F (y ∘ σ) := by
      simpa using (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
        (fun σ => ∫ y in strictChamber n, F (y ∘ σ)))
    _ = _ := (integral_finsetSum _ (fun σ _ => hi σ)).symm

/-- All chronological rows lie in their strict ordered chambers. -/
def finiteRowStrictChamber (m n : ℕ) : Set (Fin m → Fin n → ℝ) :=
  {y | ∀ k, StrictMono (y k)}

def finitePermutedRowChamber {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    Set (Fin m → Fin n → ℝ) := {y | ∀ k, StrictMono (y k ∘ σ k)}

/-- Coordinate permutations may be chosen independently at each time. -/
def finiteRowCoordinatePerm {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    (Fin m → Fin n → ℝ) ≃ᵐ (Fin m → Fin n → ℝ) where
  toFun y k := y k ∘ σ k
  invFun y k := y k ∘ (σ k).symm
  left_inv y := by funext k i; simp
  right_inv y := by funext k i; simp
  measurable_toFun := by
    change Measurable (fun y : Fin m → Fin n → ℝ => fun k => y k ∘ σ k)
    exact measurable_pi_iff.mpr (fun k => measurable_pi_iff.mpr (fun i =>
      (measurable_pi_apply (σ k i)).comp (measurable_pi_apply k)))
  measurable_invFun := by
    change Measurable (fun y : Fin m → Fin n → ℝ => fun k => y k ∘ (σ k).symm)
    exact measurable_pi_iff.mpr (fun k => measurable_pi_iff.mpr (fun i =>
      (measurable_pi_apply ((σ k).symm i)).comp (measurable_pi_apply k)))

theorem measurePreserving_finiteRowCoordinatePerm {m n : ℕ}
    (σ : Fin m → Equiv.Perm (Fin n)) : MeasurePreserving (finiteRowCoordinatePerm σ) := by
  have h := volume_preserving_pi (fun k => measurePreserving_coordinatePerm volume (σ k))
  change MeasurePreserving (fun y : Fin m → Fin n → ℝ => fun k => y k ∘ σ k)
    (Measure.pi (fun _ => Measure.pi (fun _ => (volume : Measure ℝ))))
    (Measure.pi (fun _ => Measure.pi (fun _ => (volume : Measure ℝ)))) at h
  change MeasurePreserving (fun y : Fin m → Fin n → ℝ => fun k => y k ∘ σ k)
  simpa only [← volume_pi] using h

theorem measurableSet_finiteRowStrictChamber (m n : ℕ) :
    MeasurableSet (finiteRowStrictChamber m n) := by
  simp only [finiteRowStrictChamber, ofPred_forall]
  exact MeasurableSet.iInter (fun k : Fin m => (measurableSet_strictChamber n).preimage
    (measurable_pi_apply k))

theorem measurableSet_finitePermutedRowChamber {m n : ℕ}
    (σ : Fin m → Equiv.Perm (Fin n)) : MeasurableSet (finitePermutedRowChamber σ) := by
  exact (measurableSet_finiteRowStrictChamber m n).preimage (finiteRowCoordinatePerm σ).measurable

theorem pairwise_disjoint_finitePermutedRowChamber (m n : ℕ) :
    Pairwise (fun σ τ : Fin m → Equiv.Perm (Fin n) =>
      Disjoint (finitePermutedRowChamber σ) (finitePermutedRowChamber τ)) := by
  intro σ τ hστ
  apply Set.disjoint_left.mpr
  intro y hσ hτ
  apply hστ
  funext k
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_permutedStrictChamber n hne) (hσ k) (hτ k)

theorem iUnion_finitePermutedRowChamber (m n : ℕ) :
    (⋃ σ : Fin m → Equiv.Perm (Fin n), finitePermutedRowChamber σ) =
      {y | ∀ k, Function.Injective (y k)} := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, finitePermutedRowChamber]
  constructor
  · rintro ⟨σ, hσ⟩ k
    exact injective_of_mem_permutedStrictChamber (hσ k)
  · intro h
    refine ⟨fun k => Tuple.sort (y k), fun k => ?_⟩
    exact (Tuple.monotone_sort (y k)).strictMono_of_injective
      ((h k).comp (Tuple.sort (y k)).injective)

/-- Simultaneous chamber splitting for an arbitrary chronological-row integrand. -/
theorem integral_eq_integral_finiteRowStrictChamber_sum_permutations {m n : ℕ}
    (F : (Fin m → Fin n → ℝ) → ℝ) (hF : Integrable F) :
    (∫ y, F y) = ∫ y in finiteRowStrictChamber m n,
      ∑ σ : Fin m → Equiv.Perm (Fin n), F (finiteRowCoordinatePerm σ y) := by
  have hcover : ∀ᵐ y : Fin m → Fin n → ℝ ∂volume,
      y ∈ ⋃ σ : Fin m → Equiv.Perm (Fin n), finitePermutedRowChamber σ := by
    rw [iUnion_finitePermutedRowChamber]
    apply Filter.eventually_all.mpr
    intro k
    rw [volume_pi]
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin m =>
      (volume : Measure (Fin n → ℝ))) k).ae (by
        rw [volume_pi]
        exact ae_injective_tuple volume n)
  have hp (σ : Fin m → Equiv.Perm (Fin n)) :
      (∫ y in finitePermutedRowChamber σ, F y) =
        ∫ y in finiteRowStrictChamber m n, F ((finiteRowCoordinatePerm σ).symm y) := by
    have h := (measurePreserving_finiteRowCoordinatePerm σ).setIntegral_preimage_emb
      (finiteRowCoordinatePerm σ).measurableEmbedding
      (fun y => F ((finiteRowCoordinatePerm σ).symm y)) (finiteRowStrictChamber m n)
    change (∫ y in finitePermutedRowChamber σ,
      F ((finiteRowCoordinatePerm σ).symm (finiteRowCoordinatePerm σ y))) = _ at h
    simpa only [MeasurableEquiv.symm_apply_apply] using h
  have hi (σ : Fin m → Equiv.Perm (Fin n)) : IntegrableOn
      (fun y => F ((finiteRowCoordinatePerm σ).symm y)) (finiteRowStrictChamber m n) volume :=
    ((measurePreserving_finiteRowCoordinatePerm σ).symm.integrable_comp_of_integrable hF).integrableOn
  calc
    _ = ∫ y in ⋃ σ : Fin m → Equiv.Perm (Fin n), finitePermutedRowChamber σ, F y :=
      integral_eq_setIntegral hcover F
    _ = ∑ σ : Fin m → Equiv.Perm (Fin n), ∫ y in finitePermutedRowChamber σ, F y :=
      integral_iUnion_fintype measurableSet_finitePermutedRowChamber
        (pairwise_disjoint_finitePermutedRowChamber m n) (fun _ => hF.integrableOn)
    _ = ∑ σ : Fin m → Equiv.Perm (Fin n),
        ∫ y in finiteRowStrictChamber m n, F ((finiteRowCoordinatePerm σ).symm y) := by simp_rw [hp]
    _ = ∫ y in finiteRowStrictChamber m n,
        ∑ σ : Fin m → Equiv.Perm (Fin n), F ((finiteRowCoordinatePerm σ).symm y) :=
      (integral_finsetSum _ (fun σ _ => hi σ)).symm
    _ = _ := by
      apply setIntegral_congr_fun (measurableSet_finiteRowStrictChamber m n)
      intro y _
      change (∑ σ : Fin m → Equiv.Perm (Fin n), F (fun k => y k ∘ (σ k).symm)) = _
      exact Equiv.sum_comp (Equiv.piCongrRight (fun _ : Fin m => Equiv.inv (Equiv.Perm (Fin n))))
          (fun σ => F (fun k => y k ∘ σ k))

/-- A scalar kernel's labelled product density. -/
def finiteScalarProductKernel {n : ℕ} (p : ℝ → ℝ → ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∏ i, p (x i) (y i)

/-- The signed column-permutation sum is exactly the actual determinant. -/
theorem sum_sign_finiteProductKernel {n : ℕ} (p : ℝ → ℝ → ℝ) (x y : Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      finiteScalarProductKernel p x (y ∘ σ)) = determinantKernel p x y := by
  rw [determinantKernel, ← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- Integration of an alternating terminal weight changes a labelled scalar
product into the killed determinant on the strict chamber. -/
theorem integral_finiteProductKernel_alternating {n : ℕ}
    (p : ℝ → ℝ → ℝ) (x : Fin n → ℝ) (A : (Fin n → ℝ) → ℝ)
    (hA : ∀ (σ : Equiv.Perm (Fin n)) y,
      A (y ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * A y)
    (hint : Integrable (fun y => finiteScalarProductKernel p x y * A y)) :
    (∫ y, finiteScalarProductKernel p x y * A y) =
      ∫ y in strictChamber n, determinantKernel p x y * A y := by
  rw [integral_eq_integral_strictChamber_sum_permutations _ hint]
  apply setIntegral_congr_fun (measurableSet_strictChamber n)
  intro y _
  simp_rw [hA]
  calc
    _ = (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      finiteScalarProductKernel p x (y ∘ σ)) * A y := by rw [Finset.sum_mul]; congr 1; funext σ; ring
    _ = _ := by rw [sum_sign_finiteProductKernel]

/-- Vandermonde has precisely the required alternating coordinate action. -/
theorem finiteVandermonde_coordinatePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : Fin n → ℝ) :
    vandermonde (y ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * vandermonde y := by
  exact Matrix.det_permute σ (Matrix.vandermonde y)

/-- One-time antisymmetrization for an arbitrary symmetric observable. -/
theorem integral_finiteProductKernel_vandermonde_symmetric {n : ℕ}
    (p : ℝ → ℝ → ℝ) (x : Fin n → ℝ) (G : (Fin n → ℝ) → ℝ)
    (hG : ∀ (σ : Equiv.Perm (Fin n)) y, G (y ∘ σ) = G y)
    (hint : Integrable (fun y => finiteScalarProductKernel p x y * (vandermonde y * G y))) :
    (∫ y, finiteScalarProductKernel p x y * (vandermonde y * G y)) =
      ∫ y in strictChamber n, determinantKernel p x y * (vandermonde y * G y) := by
  apply integral_finiteProductKernel_alternating p x (fun y => vandermonde y * G y) _ hint
  intro σ y
  rw [finiteVandermonde_coordinatePerm, hG]
  ring

/-- The initial row, followed by the preceding chronological observation row. -/
def finiteChronologicalPreviousRow {m n : ℕ} (x : Fin n → ℝ)
    (ys : Fin m → Fin n → ℝ) (k : Fin m) : Fin n → ℝ :=
  if h : k.val = 0 then x else ys ⟨k.val - 1, by omega⟩

/-- A chronological chain of row kernels, with the actual terminal Vandermonde. -/
def finiteRowKernelChainWeight {n : ℕ} : (m : ℕ) →
    (Fin m → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) →
    (Fin n → ℝ) → (Fin m → Fin n → ℝ) → ℝ
  | 0, _, x, _ => vandermonde x
  | m + 1, K, x, ys => K 0 x (ys 0) *
      finiteRowKernelChainWeight m (Fin.tail K) (ys 0) (Fin.tail ys)

def finiteScalarChainWeight {m n : ℕ} (p : Fin m → ℝ → ℝ → ℝ)
    (x : Fin n → ℝ) (ys : Fin m → Fin n → ℝ) : ℝ :=
  finiteRowKernelChainWeight m (fun k => finiteScalarProductKernel (p k)) x ys

def finiteKilledChainWeight {m n : ℕ} (p : Fin m → ℝ → ℝ → ℝ)
    (x : Fin n → ℝ) (ys : Fin m → Fin n → ℝ) : ℝ :=
  finiteRowKernelChainWeight m (fun k => determinantKernel (p k)) x ys

theorem determinantKernel_coordinatePerm_left {n : ℕ} (p : ℝ → ℝ → ℝ)
    (σ : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) :
    determinantKernel p (x ∘ σ) y = ((Equiv.Perm.sign σ : ℤ) : ℝ) * determinantKernel p x y := by
  exact Matrix.det_permute σ (Matrix.of (fun i j => p (x i) (y j)))

/-- All intermediate permutation signs telescope to the terminal Vandermonde.
Consequently each scalar transition product becomes a determinant, without an
extra factorial at any observation time. -/
theorem sum_finiteScalarChainWeight_permutations {m n : ℕ}
    (p : Fin m → ℝ → ℝ → ℝ) (x : Fin n → ℝ) (ys : Fin m → Fin n → ℝ)
    (ρ : Equiv.Perm (Fin n)) :
    (∑ σ : Fin m → Equiv.Perm (Fin n),
      finiteScalarChainWeight p (x ∘ ρ) (finiteRowCoordinatePerm σ ys)) =
      ((Equiv.Perm.sign ρ : ℤ) : ℝ) * finiteKilledChainWeight p x ys := by
  induction m generalizing x ρ with
  | zero =>
      simpa [finiteScalarChainWeight, finiteKilledChainWeight, finiteRowKernelChainWeight] using
        finiteVandermonde_coordinatePerm ρ x
  | succ m ih =>
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => Equiv.Perm (Fin n)))]
      rw [Fintype.sum_prod_type]
      change (∑ a : Equiv.Perm (Fin n), ∑ b : Fin m → Equiv.Perm (Fin n),
        finiteScalarProductKernel (p 0) (x ∘ ρ) (ys 0 ∘ a) *
          finiteScalarChainWeight (Fin.tail p) (ys 0 ∘ a)
            (finiteRowCoordinatePerm b (Fin.tail ys))) = _
      simp_rw [← Finset.mul_sum, ih]
      calc
        _ = (∑ a : Equiv.Perm (Fin n), ((Equiv.Perm.sign a : ℤ) : ℝ) *
          finiteScalarProductKernel (p 0) (x ∘ ρ) (ys 0 ∘ a)) *
            finiteKilledChainWeight (Fin.tail p) (ys 0) (Fin.tail ys) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          ring
        _ = _ := by
          rw [sum_sign_finiteProductKernel, determinantKernel_coordinatePerm_left]
          exact mul_assoc _ _ _

/-- A separately symmetric chronological observable admits exact chamber
antisymmetrization for an arbitrary scalar transition family. -/
theorem integral_finiteScalarChainWeight_symmetric {m n : ℕ}
    (p : Fin m → ℝ → ℝ → ℝ) (x : Fin n → ℝ)
    (G : (Fin m → Fin n → ℝ) → ℝ)
    (hG : ∀ (σ : Fin m → Equiv.Perm (Fin n)) y,
      G (finiteRowCoordinatePerm σ y) = G y)
    (hint : Integrable (fun y => finiteScalarChainWeight p x y * G y)) :
    (∫ y, finiteScalarChainWeight p x y * G y) =
      ∫ y in finiteRowStrictChamber m n, finiteKilledChainWeight p x y * G y := by
  rw [integral_eq_integral_finiteRowStrictChamber_sum_permutations _ hint]
  apply setIntegral_congr_fun (measurableSet_finiteRowStrictChamber m n)
  intro y _
  simp_rw [hG]
  rw [← Finset.sum_mul]
  have h := sum_finiteScalarChainWeight_permutations p x y (Equiv.refl _)
  simpa only [Equiv.coe_refl, Function.comp_id, Equiv.Perm.sign_refl, Int.cast_one,
    Units.val_one, one_mul] using congrArg (fun a : ℝ => a * G y) h

@[simp] theorem finiteChronologicalPreviousRow_zero {m n : ℕ} (x : Fin n → ℝ)
    (ys : Fin (m + 1) → Fin n → ℝ) : finiteChronologicalPreviousRow x ys 0 = x := by
  simp [finiteChronologicalPreviousRow]

@[simp] theorem finiteChronologicalPreviousRow_succ {m n : ℕ} (x : Fin n → ℝ)
    (ys : Fin (m + 1) → Fin n → ℝ) (k : Fin m) :
    finiteChronologicalPreviousRow x ys k.succ =
      finiteChronologicalPreviousRow (ys 0) (Fin.tail ys) k := by
  unfold finiteChronologicalPreviousRow
  simp only [Fin.val_succ, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, dite_false]
  split_ifs with h
  · congr 1
    apply Fin.ext
    simp [h]
  · change ys ⟨k.val, _⟩ = ys (Fin.succ ⟨k.val - 1, _⟩)
    congr 1
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

/-- Terminal chronological row, with the initial row as the empty-chain value. -/
def finiteChronologicalTerminalRow {n : ℕ} : (m : ℕ) →
    (Fin n → ℝ) → (Fin m → Fin n → ℝ) → (Fin n → ℝ)
  | 0, x, _ => x
  | m + 1, _, ys => finiteChronologicalTerminalRow m (ys 0) (Fin.tail ys)

/-- The recursive chain is the usual chronological product of transition
kernels, followed by the terminal Vandermonde. -/
theorem finiteRowKernelChainWeight_eq_prod {m n : ℕ}
    (K : Fin m → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (ys : Fin m → Fin n → ℝ) :
    finiteRowKernelChainWeight m K x ys =
      (∏ k, K k (finiteChronologicalPreviousRow x ys k) (ys k)) *
        vandermonde (finiteChronologicalTerminalRow m x ys) := by
  induction m generalizing x with
  | zero => simp [finiteRowKernelChainWeight, finiteChronologicalTerminalRow]
  | succ m ih =>
      rw [finiteRowKernelChainWeight, ih, Fin.prod_univ_succ]
      simp only [finiteChronologicalPreviousRow_zero, finiteChronologicalPreviousRow_succ,
        finiteChronologicalTerminalRow]
      exact (mul_assoc _ _ _).symm

/-- The terminal row is the final observed row whenever there is an observation. -/
theorem finiteChronologicalTerminalRow_eq_last {m n : ℕ}
    (x : Fin n → ℝ) (ys : Fin (m + 1) → Fin n → ℝ) :
    finiteChronologicalTerminalRow (m + 1) x ys = ys (Fin.last m) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
      rw [finiteChronologicalTerminalRow, ih]
      rfl

theorem finiteScalarChainWeight_eq_prod {m n : ℕ} (p : Fin m → ℝ → ℝ → ℝ)
    (x : Fin n → ℝ) (ys : Fin m → Fin n → ℝ) :
    finiteScalarChainWeight p x ys =
      (∏ k, finiteScalarProductKernel (p k) (finiteChronologicalPreviousRow x ys k) (ys k)) *
        vandermonde (finiteChronologicalTerminalRow m x ys) :=
  finiteRowKernelChainWeight_eq_prod _ _ _

theorem finiteKilledChainWeight_eq_prod {m n : ℕ} (p : Fin m → ℝ → ℝ → ℝ)
    (x : Fin n → ℝ) (ys : Fin m → Fin n → ℝ) :
    finiteKilledChainWeight p x ys =
      (∏ k, determinantKernel (p k) (finiteChronologicalPreviousRow x ys k) (ys k)) *
        vandermonde (finiteChronologicalTerminalRow m x ys) :=
  finiteRowKernelChainWeight_eq_prod _ _ _

/-- Chamber integrability is a consequence of full-space integrability and
antisymmetrization, rather than a separate premise. -/
theorem integrableOn_finiteKilledChainWeight_symmetric {m n : ℕ}
    (p : Fin m → ℝ → ℝ → ℝ) (x : Fin n → ℝ)
    (G : (Fin m → Fin n → ℝ) → ℝ)
    (hG : ∀ (σ : Fin m → Equiv.Perm (Fin n)) y,
      G (finiteRowCoordinatePerm σ y) = G y)
    (hint : Integrable (fun y => finiteScalarChainWeight p x y * G y)) :
    IntegrableOn (fun y => finiteKilledChainWeight p x y * G y)
      (finiteRowStrictChamber m n) volume := by
  have hi (σ : Fin m → Equiv.Perm (Fin n)) : Integrable (fun y =>
      finiteScalarChainWeight p x (finiteRowCoordinatePerm σ y) *
        G (finiteRowCoordinatePerm σ y)) :=
    (measurePreserving_finiteRowCoordinatePerm σ).integrable_comp_of_integrable hint
  have hs := integrable_finsetSum Finset.univ (fun σ _ => hi σ)
  apply hs.integrableOn.congr
  exact Filter.Eventually.of_forall fun y => by
    simp_rw [hG]
    rw [← Finset.sum_mul]
    have h := sum_finiteScalarChainWeight_permutations p x y (Equiv.refl _)
    simpa only [Equiv.coe_refl, Function.comp_id, Equiv.Perm.sign_refl, Int.cast_one,
      Units.val_one, one_mul] using congrArg (fun a : ℝ => a * G y) h

/-- The exact terminal/initial Vandermonde ratio form, with the initial
normalization displayed inside each integral. -/
theorem integral_finiteScalarChainWeight_symmetric_ratio {m n : ℕ}
    (p : Fin m → ℝ → ℝ → ℝ) (x : Fin n → ℝ)
    (G : (Fin m → Fin n → ℝ) → ℝ)
    (hG : ∀ (σ : Fin m → Equiv.Perm (Fin n)) y,
      G (finiteRowCoordinatePerm σ y) = G y)
    (hint : Integrable (fun y => finiteScalarChainWeight p x y * G y)) :
    (∫ y, G y * (∏ k, finiteScalarProductKernel (p k)
      (finiteChronologicalPreviousRow x y k) (y k)) *
      vandermonde (finiteChronologicalTerminalRow m x y) / vandermonde x) =
    ∫ y in finiteRowStrictChamber m n, G y * (∏ k, determinantKernel (p k)
      (finiteChronologicalPreviousRow x y k) (y k)) *
      vandermonde (finiteChronologicalTerminalRow m x y) / vandermonde x := by
  have h := congrArg (fun a : ℝ => a / vandermonde x)
    (integral_finiteScalarChainWeight_symmetric p x G hG hint)
  simp_rw [← integral_div] at h
  simpa only [finiteScalarChainWeight_eq_prod, finiteKilledChainWeight_eq_prod,
    mul_comm, mul_left_comm, mul_assoc] using h

/-- Change of density under an actual measure-preserving measurable equivalence.
This is the substitution step for cumulative Gaussian coordinates. -/
theorem measurePreserving_equiv_withDensity {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (f : α → ℝ≥0∞) :
    MeasurePreserving e (μ.withDensity f) (ν.withDensity (fun y => f (e.symm y))) := by
  refine ⟨e.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  have h := he.setLIntegral_comp_preimage_emb e.measurableEmbedding (fun y => f (e.symm y)) s
  simpa only [MeasurableEquiv.symm_apply_apply] using h

                                                                          
theorem finiteChronologicalPreviousRow_eq_cons {m n : ℕ} (x : Fin n → ℝ)
    (ys : Fin m → Fin n → ℝ) (k : Fin m) :
    finiteChronologicalPreviousRow x ys k =
      (Fin.cons (α := fun _ : Fin (m + 1) => Fin n → ℝ) x ys) k.castSucc := by
  cases m with
  | zero => exact Fin.elim0 k
  | succ m =>
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [finiteChronologicalPreviousRow]
      · simp only [finiteChronologicalPreviousRow, Fin.val_succ,
          Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, dite_false, Nat.add_sub_cancel]
        rfl

theorem measurable_finiteChronologicalPreviousRow {m n : ℕ} (x : Fin n → ℝ) (k : Fin m) :
    Measurable (fun ys : Fin m → Fin n → ℝ => finiteChronologicalPreviousRow x ys k) := by
  unfold finiteChronologicalPreviousRow
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply _

theorem measurable_finiteChronologicalTerminalRow {m n : ℕ} (x : Fin n → ℝ) :
    Measurable (finiteChronologicalTerminalRow m x) := by
  cases m with
  | zero => exact measurable_const
  | succ m =>
      change Measurable (fun ys => finiteChronologicalTerminalRow (m + 1) x ys)
      simp_rw [finiteChronologicalTerminalRow_eq_last]
      exact measurable_pi_apply _

/-- Actual determinant-chain weights are Borel whenever every scalar kernel is Borel. -/
theorem measurable_finiteKilledChainWeight {m n : ℕ} (p : Fin m → ℝ → ℝ → ℝ)
    (x : Fin n → ℝ) (hp : ∀ k, Measurable (Function.uncurry (p k))) :
    Measurable (finiteKilledChainWeight p x) := by
  change Measurable (fun ys => finiteKilledChainWeight p x ys)
  simp_rw [finiteKilledChainWeight_eq_prod]
  apply Measurable.mul
  · apply Finset.measurable_fun_prod
    intro k _
    unfold determinantKernel
    simp_rw [Matrix.det_apply', Matrix.of_apply]
    apply Finset.measurable_fun_sum
    intro σ _
    apply measurable_const.mul
    apply Finset.measurable_fun_prod
    intro i _
    exact (hp k).comp
      (((measurable_pi_apply (σ i)).comp (measurable_finiteChronologicalPreviousRow x k)).prodMk
        ((measurable_pi_apply i).comp (measurable_pi_apply k)))
  · exact continuous_vandermonde.measurable.comp (measurable_finiteChronologicalTerminalRow x)

end InfiniteDyson
