module

public import ExactSolIPS.NoncollidingFactorization
public import ExactSolIPS.TransitionExpectations
public import Mathlib.Data.Fintype.Sort
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Continuous Andréief identities

The full-product proof is guided by the `InterlacingDiffusions.Analysis.Andreief` and `Analysis.IidVandermonde` proofs,
but the only imported mathematical dependencies here are Mathlib and this project.
Pairwise-product integrability is explicit throughout.
-/


@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem det_coordinate_rows_expansion {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  rfl

/-- Coordinatewise integrability suffices for integrability of an independent-row determinant. -/
theorem integrable_coordinate_rows_det {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → Fin n → ℝ → ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ i)) :
    Integrable (fun y : Fin n → ℝ => (Matrix.of (fun i j => f i j (y i))).det)
      (Measure.pi μ) := by
  simp_rw [det_coordinate_rows_expansion, Matrix.of_apply]
  apply integrable_finsetSum
  intro σ _
  exact (Integrable.fintype_prod (fun i => hf i (σ i))).const_mul _

/-- Independent-row determinants integrate to determinants of their row integrals. -/
theorem integral_coordinate_rows_det {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → Fin n → ℝ → ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ i)) :
    (∫ y : Fin n → ℝ, (Matrix.of (fun i j => f i j (y i))).det ∂Measure.pi μ) =
      (Matrix.of (fun i j => ∫ u, f i j u ∂μ i)).det := by
  simp_rw [det_coordinate_rows_expansion, Matrix.of_apply]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_fintype_prod_eq_prod]
  · intro σ _
    exact (Integrable.fintype_prod (fun i => hf i (σ i))).const_mul _

/-- Product of the two evaluation determinants in continuous Andréief. -/
def andreiefIntegrand {n : ℕ} (f g : Fin n → ℝ → ℝ) (y : Fin n → ℝ) : ℝ :=
  (Matrix.of (fun i j => f i (y j))).det * (Matrix.of (fun i j => g i (y j))).det

private theorem andreiefIntegrand_expansion {n : ℕ} (f g : Fin n → ℝ → ℝ) (y : Fin n → ℝ) :
    andreiefIntegrand f g y =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (Matrix.of (fun i j => f (σ j) (y j) * g i (y j))).det := by
  unfold andreiefIntegrand
  rw [Matrix.det_apply', Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [mul_assoc, ← Matrix.det_mul_row]
  rfl

private theorem andreief_term_integrable {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f g : Fin n → ℝ → ℝ) (hfg : ∀ i j, Integrable (fun u => f i u * g j u) μ)
    (σ : Equiv.Perm (Fin n)) :
    Integrable (fun y : Fin n → ℝ =>
      (Matrix.of (fun i j => f (σ j) (y j) * g i (y j))).det)
      (Measure.pi (fun _ : Fin n => μ)) := by
  have ht (y : Fin n → ℝ) :
      (Matrix.of (fun i j => f (σ j) (y j) * g i (y j))).det =
        (Matrix.of (fun i j => f (σ i) (y i) * g j (y i))).det := by
    rw [← Matrix.det_transpose]
    rfl
  simp_rw [ht]
  exact integrable_coordinate_rows_det (fun _ : Fin n => μ)
    (fun i j u => f (σ i) u * g j u) (fun i j => hfg (σ i) j)

/-- Actual absolute integrability of the Andréief determinant product. -/
theorem integrable_andreiefIntegrand {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f g : Fin n → ℝ → ℝ) (hfg : ∀ i j, Integrable (fun u => f i u * g j u) μ) :
    Integrable (andreiefIntegrand f g) (Measure.pi (fun _ : Fin n => μ)) := by
  change Integrable (fun y => andreiefIntegrand f g y) _
  simp_rw [andreiefIntegrand_expansion]
  apply integrable_finsetSum
  intro σ _
  exact (andreief_term_integrable μ f g hfg σ).const_mul _

private theorem andreief_term_integral {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f g : Fin n → ℝ → ℝ) (hfg : ∀ i j, Integrable (fun u => f i u * g j u) μ)
    (σ : Equiv.Perm (Fin n)) :
    (∫ y : Fin n → ℝ, (Matrix.of (fun i j => f (σ j) (y j) * g i (y j))).det
      ∂Measure.pi (fun _ : Fin n => μ)) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (Matrix.of (fun i j => ∫ u, f i u * g j u ∂μ)).det := by
  have ht (y : Fin n → ℝ) :
      (Matrix.of (fun i j => f (σ j) (y j) * g i (y j))).det =
        (Matrix.of (fun i j => f (σ i) (y i) * g j (y i))).det := by
    rw [← Matrix.det_transpose]
    rfl
  simp_rw [ht]
  rw [integral_coordinate_rows_det (fun _ : Fin n => μ)
    (fun i j u => f (σ i) u * g j u) (fun i j => hfg (σ i) j)]
  exact Matrix.det_permute σ (Matrix.of (fun i j => ∫ u, f i u * g j u ∂μ))

/-- Continuous Andréief on the actual full finite product measure, with the
exact `n!` coefficient and pairwise-product integrability. -/
theorem integral_andreief_full_product {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f g : Fin n → ℝ → ℝ) (hfg : ∀ i j, Integrable (fun u => f i u * g j u) μ) :
    (∫ y : Fin n → ℝ, andreiefIntegrand f g y ∂Measure.pi (fun _ : Fin n => μ)) =
      (n.factorial : ℝ) * (Matrix.of (fun i j => ∫ u, f i u * g j u ∂μ)).det := by
  simp_rw [andreiefIntegrand_expansion]
  rw [integral_finsetSum _ (fun σ _ => (andreief_term_integrable μ f g hfg σ).const_mul _)]
  simp_rw [integral_const_mul, andreief_term_integral μ f g hfg]
  have hsign (σ : Equiv.Perm (Fin n)) :
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
    norm_cast
    simp
  simp_rw [← mul_assoc, hsign, one_mul]
  simp [Fintype.card_perm]

/-- An injective finite real vector has exactly one increasing ordering. -/
theorem existsUnique_sorting_permutation {n : ℕ} (y : Fin n → ℝ)
    (hy : Function.Injective y) :
    ∃! σ : Equiv.Perm (Fin n), StrictMono (fun i => y (σ i)) := by
  classical
  let e : Fin n ≃ Set.range y := Equiv.ofInjective y hy
  let o : Fin n ≃o Set.range y := monoEquivOfFin _ (by
    rw [← Fintype.card_congr e]
    simp)
  let σ : Equiv.Perm (Fin n) := o.toEquiv.trans e.symm
  have he (i : Fin n) : y (σ i) = (o i).val := by
    exact congrArg Subtype.val (e.apply_symm_apply (o i))
  have hs : StrictMono (fun i => y (σ i)) := by
    intro i j hij
    have ho : StrictMono (fun k => ((o k : Set.range y) : ℝ)) :=
      (OrderEmbedding.subtype (Set.range y)).strictMono.comp o.strictMono
    simpa only [he] using ho hij
  refine ⟨σ, hs, ?_⟩
  intro τ hτ
  have hr : Set.range (fun i => y (τ i)) = Set.range (fun i => y (σ i)) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨σ.symm (τ i), by simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨τ.symm (σ i), by simp⟩
  have heq := (hτ.range_inj_of_wellFoundedLT hs).mp hr
  exact Equiv.ext (fun i => hy (congrFun heq i))

/-- A permuted strict ordering chamber. -/
def permutationChamber {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {y | StrictMono (fun i => y (σ i))}

/-- All permutation chambers are Borel sets. -/
theorem measurableSet_permutationChamber {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet (permutationChamber σ) := by
  unfold permutationChamber StrictMono
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter
    (fun j => MeasurableSet.iInter (fun _ =>
      measurableSet_lt (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j)))))

/-- Distinct permutation chambers are disjoint. -/
theorem pairwise_disjoint_permutationChambers (n : ℕ) :
    Pairwise (fun σ τ : Equiv.Perm (Fin n) => Disjoint (permutationChamber σ) (permutationChamber τ)) := by
  intro σ τ hne
  apply Set.disjoint_left.mpr
  intro y hσ hτ
  have hy : Function.Injective y := by
    intro i j hij
    have hh : σ.symm i = σ.symm j := hσ.injective (by simpa using hij)
    exact σ.symm.injective hh
  obtain ⟨ρ, hρ, huniq⟩ := existsUnique_sorting_permutation y hy
  exact hne ((huniq σ hσ).trans (huniq τ hτ).symm)

/-- The chambers partition exactly the collision-free vectors. -/
theorem iUnion_permutationChambers (n : ℕ) :
    (⋃ σ : Equiv.Perm (Fin n), permutationChamber σ) = {y | Function.Injective y} := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, hσ⟩ i j hij
    have hh : σ.symm i = σ.symm j := hσ.injective (by simpa using hij)
    exact σ.symm.injective hh
  · intro hy
    obtain ⟨σ, hσ, _⟩ := existsUnique_sorting_permutation y hy
    exact ⟨σ, hσ⟩

/-- Coordinate permutations preserve common product measure. -/
theorem integral_comp_coordinate_permutation {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (σ : Equiv.Perm (Fin n)) (F : (Fin n → ℝ) → ℝ) :
    (∫ y, F (fun i => y (σ i)) ∂Measure.pi (fun _ : Fin n => μ)) =
      ∫ y, F y ∂Measure.pi (fun _ : Fin n => μ) := by
  have h := (measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ.symm).integral_comp' F
  have heq (y : Fin n → ℝ) :
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm) y = fun i => y (σ i) := by
    funext i
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) σ.symm y (σ i)
    simpa using hh
  simpa only [heq] using h

/-- For a symmetric integrand every permutation chamber contributes equally. -/
theorem integral_permutationChamber {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (F : (Fin n → ℝ) → ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) y, F (fun i => y (σ i)) = F y)
    (σ : Equiv.Perm (Fin n)) :
    (∫ y in permutationChamber σ, F y ∂Measure.pi (fun _ : Fin n => μ)) =
      ∫ y in {y | StrictMono y}, F y ∂Measure.pi (fun _ : Fin n => μ) := by
  rw [← integral_indicator (measurableSet_permutationChamber σ)]
  have hset : MeasurableSet {y : Fin n → ℝ | StrictMono y} := by
    simpa [permutationChamber] using measurableSet_permutationChamber (1 : Equiv.Perm (Fin n))
  rw [← integral_indicator hset]
  have heq : (fun y => {z : Fin n → ℝ | StrictMono z}.indicator F (fun i => y (σ i))) =
      (permutationChamber σ).indicator F := by
    funext y
    by_cases hy : y ∈ permutationChamber σ
    · have hy' : StrictMono (fun i => y (σ i)) := hy
      rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy]
      exact hsym σ y
    · have hy' : ¬ StrictMono (fun i => y (σ i)) := hy
      rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]
  rw [← heq]
  exact integral_comp_coordinate_permutation μ σ _

/-- A symmetric integrable function vanishing on collisions has full-product
integral `n!` times its strict ordered-chamber integral. All permutation and
sorting inputs are proved above; no null-diagonal hypothesis is needed. -/
theorem integral_symmetric_eq_factorial_mul_ordered {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (F : (Fin n → ℝ) → ℝ) (hF : Integrable F (Measure.pi (fun _ : Fin n => μ)))
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) y, F (fun i => y (σ i)) = F y)
    (hzero : ∀ y, ¬ Function.Injective y → F y = 0) :
    (∫ y, F y ∂Measure.pi (fun _ : Fin n => μ)) =
      (n.factorial : ℝ) * ∫ y in {y | StrictMono y}, F y ∂Measure.pi (fun _ : Fin n => μ) := by
  classical
  have hmeas : MeasurableSet (⋃ σ : Equiv.Perm (Fin n), permutationChamber σ) :=
    MeasurableSet.iUnion measurableSet_permutationChamber
  have hrestrict :
      (∫ y in ⋃ σ : Equiv.Perm (Fin n), permutationChamber σ,
        F y ∂Measure.pi (fun _ : Fin n => μ)) =
      ∫ y, F y ∂Measure.pi (fun _ : Fin n => μ) := by
    rw [← integral_indicator hmeas]
    congr 1
    funext y
    by_cases hy : Function.Injective y
    · have hmem : y ∈ ⋃ σ : Equiv.Perm (Fin n), permutationChamber σ := by
        rw [iUnion_permutationChambers]
        exact hy
      rw [Set.indicator_of_mem hmem]
    · have hnot : y ∉ ⋃ σ : Equiv.Perm (Fin n), permutationChamber σ := by
        rw [iUnion_permutationChambers]
        exact hy
      rw [Set.indicator_of_notMem hnot, hzero y hy]
  rw [← hrestrict, integral_iUnion_fintype measurableSet_permutationChamber
    (pairwise_disjoint_permutationChambers n) (fun _ => hF.integrableOn)]
  simp_rw [integral_permutationChamber μ F hsym]
  simp [Fintype.card_perm]

/-- The determinant product is symmetric because both determinant signs cancel. -/
theorem andreiefIntegrand_permute {n : ℕ} (f g : Fin n → ℝ → ℝ)
    (σ : Equiv.Perm (Fin n)) (y : Fin n → ℝ) :
    andreiefIntegrand f g (fun i => y (σ i)) = andreiefIntegrand f g y := by
  have hf : (Matrix.of (fun i j => f i (y (σ j)))).det =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Matrix.of (fun i j => f i (y j))).det :=
    Matrix.det_permute' σ (Matrix.of (fun i j => f i (y j)))
  have hg : (Matrix.of (fun i j => g i (y (σ j)))).det =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Matrix.of (fun i j => g i (y j))).det :=
    Matrix.det_permute' σ (Matrix.of (fun i j => g i (y j)))
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
    norm_cast
    simp
  unfold andreiefIntegrand
  rw [hf, hg, mul_mul_mul_comm, hsign, one_mul]

/-- The determinant product vanishes pointwise on every collision diagonal. -/
theorem andreiefIntegrand_eq_zero_of_not_injective {n : ℕ} (f g : Fin n → ℝ → ℝ)
    (y : Fin n → ℝ) (hy : ¬ Function.Injective y) : andreiefIntegrand f g y = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hy
  have hf : (Matrix.of (fun i j => f i (y j))).det = 0 :=
    Matrix.det_zero_of_column_eq hne (fun k => by simp [hij])
  simp [andreiefIntegrand, hf]

/-- Actual continuous Andréief on the strict ordered chamber. Pairwise-product
integrability is the only analytic input, and the normalization is exactly one. -/
theorem integral_andreief_ordered {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f g : Fin n → ℝ → ℝ) (hfg : ∀ i j, Integrable (fun u => f i u * g j u) μ) :
    (∫ y in {y : Fin n → ℝ | StrictMono y}, andreiefIntegrand f g y
      ∂Measure.pi (fun _ : Fin n => μ)) =
        (Matrix.of (fun i j => ∫ u, f i u * g j u ∂μ)).det := by
  have hfull := integral_andreief_full_product μ f g hfg
  have horder := integral_symmetric_eq_factorial_mul_ordered μ (andreiefIntegrand f g)
    (integrable_andreiefIntegrand μ f g hfg) (andreiefIntegrand_permute f g)
    (andreiefIntegrand_eq_zero_of_not_injective f g)
  apply mul_left_cancel₀ (show (n.factorial : ℝ) ≠ 0 by positivity)
  exact horder.symm.trans hfull

/-- Product restriction to the scalar interval, followed by strict ordering,
is exactly the project's ordered-chamber reference measure. -/
theorem restricted_product_measure_strictChamber (I : Interval) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => volume.restrict I.carrier)).restrict {y | StrictMono y} =
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict {y | strictChamber I y} := by
  have hs : MeasurableSet {y : Fin n → ℝ | StrictMono y} := by
    simpa [permutationChamber] using measurableSet_permutationChamber (1 : Equiv.Perm (Fin n))
  rw [← Measure.restrict_pi_pi, Measure.restrict_restrict hs]
  congr 1
  ext y
  simp [strictChamber, and_comm]

/-- Actual continuous Andréief on the interval's strict ordered chamber, with
absolute integrability obtained from the pairwise scalar products. -/
theorem integral_andreief_ordered_interval {n : ℕ} (I : Interval)
    (f g : Fin n → ℝ → ℝ)
    (hfg : ∀ i j, IntegrableOn (fun u => f i u * g j u) I.carrier volume) :
    IntegrableOn (andreiefIntegrand f g) {y | strictChamber I y}
      (Measure.pi (fun _ : Fin n => volume)) ∧
    (∫ y in {y : Fin n → ℝ | strictChamber I y}, andreiefIntegrand f g y
      ∂Measure.pi (fun _ : Fin n => volume)) =
        (Matrix.of (fun i j => ∫ u in I.carrier, f i u * g j u)).det := by
  have hi := (integrable_andreiefIntegrand (volume.restrict I.carrier) f g hfg).integrableOn
    (s := {y : Fin n → ℝ | StrictMono y})
  have he := integral_andreief_ordered (volume.restrict I.carrier) f g hfg
  change Integrable _ ((Measure.pi (fun _ : Fin n => volume.restrict I.carrier)).restrict _) at hi
  change (∫ y, andreiefIntegrand f g y
    ∂((Measure.pi (fun _ : Fin n => volume.restrict I.carrier)).restrict {y | StrictMono y})) = _ at he
  rw [restricted_product_measure_strictChamber] at hi he
  exact ⟨hi, he⟩

/-- The monomial determinant in Andréief is the real Vandermonde. -/
theorem andreiefIntegrand_monomials {N : ℕ} (p : ScalarDensity) (t : ℝ)
    (x y : Fin N → ℝ) :
    andreiefIntegrand (fun i u => p t (x i) u) (fun j u => u ^ j.val) y =
      scalarTransitionDeterminant p t x y * vandermonde y := by
  classical
  have hm : (Matrix.of (fun i j : Fin N => y j ^ i.val)) = (Matrix.vandermonde y).transpose := rfl
  have hv : (Matrix.vandermonde y).det = vandermonde y := by
    have hset (i : Fin N) : Finset.Ioi i = Finset.univ.filter (fun j : Fin N => i < j) := by
      ext j
      simp
    simp only [Matrix.det_vandermonde, vandermonde, hset]
  unfold andreiefIntegrand
  rw [hm, Matrix.det_transpose, hv]
  rfl

/-- Pairwise scalar moment integrability implies the ordered monomial Andréief identity,
without separate permutation-invariance or null-set hypotheses. -/
theorem hasOrderedAndreiefMonomialIdentity_of_integrable {N : ℕ} (I : Interval)
    (p : ScalarDensity) (t : ℝ) (x : Fin N → ℝ)
    (hpair : ∀ i j : Fin N, IntegrableOn (fun u => p t (x i) u * u ^ j.val) I.carrier volume) :
    HasOrderedAndreiefMonomialIdentity I p t x := by
  classical
  have h := integral_andreief_ordered_interval I (fun i u => p t (x i) u)
    (fun j u => u ^ j.val) hpair
  have heq : andreiefIntegrand (fun i u => p t (x i) u) (fun j u => u ^ j.val) =
      fun y => scalarTransitionDeterminant p t x y * vandermonde y :=
    funext (andreiefIntegrand_monomials p t x)
  rw [heq] at h
  refine ⟨h.1, ?_⟩
  have hm : Complex.ofRealHom.mapMatrix
      (Matrix.of (fun i j : Fin N => ∫ u in I.carrier, p t (x i) u * u ^ j.val)) =
      Matrix.of (fun i j : Fin N =>
        ∫ u in I.carrier, (p t (x i) u : ℂ) * (u : ℂ) ^ j.val) := by
    ext i j
    simp only [Matrix.of_apply]
    change ((∫ u in I.carrier, p t (x i) u * u ^ j.val : ℝ) : ℂ) = _
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  have hd := Complex.ofRealHom.map_det
    (Matrix.of (fun i j : Fin N => ∫ u in I.carrier, p t (x i) u * u ^ j.val))
  rw [hm] at hd
  change ((Matrix.of (fun i j : Fin N =>
    ∫ u in I.carrier, p t (x i) u * u ^ j.val)).det : ℂ) = _ at hd
  simp only [← Complex.ofReal_mul]
  rw [integral_complex_ofReal, h.2]
  exact hd

/-- Scalar polynomial-density agreement supplies the required pairwise moments. -/
theorem hasOrderedAndreiefMonomialIdentity_of_polynomialDensityAgreement {N : ℕ}
    (I : Interval) (C₀ : Coefficients) (p : ScalarTransitions I C₀)
    (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier)
    (hmoment : PolynomialDensityAgreement I C₀ p) :
    HasOrderedAndreiefMonomialIdentity I p.density t x := by
  apply hasOrderedAndreiefMonomialIdentity_of_integrable
  intro i j
  have h := (hmoment (Polynomial.X ^ j.val) t ht (x i) (hx i)).1.re
  change IntegrableOn (fun u => ((p.density t (x i) u : ℂ) *
    (Polynomial.X ^ j.val).eval (u : ℂ)).re) I.carrier volume at h
  simpa only [Polynomial.eval_pow, Polynomial.eval_X, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re] using h

/-- The Vandermonde eigenrelation follows from scalar polynomial moments
and the continuous ordered Andréief identity. -/
theorem ordered_vandermonde_eigenrelation_of_polynomialDensityAgreement {N : ℕ}
    (I : Interval) (C₀ : Coefficients) (p : ScalarTransitions I C₀)
    (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier)
    (hmoment : PolynomialDensityAgreement I C₀ p) :
    (∫ y in {y | strictChamber I y}, scalarTransitionDeterminant p.density t x y * vandermonde y
      ∂Measure.pi (fun _ : Fin N => volume)) =
        Real.exp (t * vandermondeEigenvalue C₀ N) * vandermonde x :=
  ordered_vandermonde_eigenrelation I C₀ p t ht x hx hmoment
    (hasOrderedAndreiefMonomialIdentity_of_polynomialDensityAgreement I C₀ p t ht x hx hmoment)

/-- Actual strict-chamber Doob normalization from scalar polynomial moments.
The ordered continuous Andréief premise has been fully discharged. -/
theorem doobDensity_normalization_of_polynomialDensityAgreement {N : ℕ}
    (I : Interval) (C₀ : Coefficients) (p : ScalarTransitions I C₀)
    (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ) (hx : strictChamber I x)
    (hmoment : PolynomialDensityAgreement I C₀ p) :
    IntegrableOn (doobDensity C₀ p.density t x) {y | strictChamber I y}
      (Measure.pi fun _ : Fin N => volume) ∧
      (∫ y in {y | strictChamber I y}, doobDensity C₀ p.density t x y
        ∂Measure.pi fun _ : Fin N => volume) = 1 :=
  doobDensity_integral_eq_one_of_orderedAndreief I C₀ p t ht x hx hmoment
    (hasOrderedAndreiefMonomialIdentity_of_polynomialDensityAgreement I C₀ p t ht x hx.1 hmoment)

end
end ExactSolIPS
