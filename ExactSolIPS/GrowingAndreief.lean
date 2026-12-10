module

public import ExactSolIPS.ContinuousAndreief

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace ExactSolIPS

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A row-size increase by one adds a fixed virtual row to the link
determinant in (51). The variable sites occupy its other rows. -/
def growingLinkDeterminant {n : ℕ} (g : Fin (n+1) → ℝ → ℝ)
    (c : Fin (n+1) → ℝ) (x : Fin n → ℝ) : ℝ :=
  (Matrix.of fun i j => Fin.lastCases (c j) (fun k => g j (x k)) i).det

/-- One continuum contraction leaves the virtual row unchanged. -/
def growingPairingMatrix {n : ℕ} (μ : Measure ℝ) (f : Fin n → ℝ → ℝ)
    (g : Fin (n+1) → ℝ → ℝ) (c : Fin (n+1) → ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases (c j) (fun k => ∫ u, f k u * g j u ∂μ) i

private theorem growingLinkDeterminant_expansion {n : ℕ} (g : Fin (n+1) → ℝ → ℝ)
    (c : Fin (n+1) → ℝ) (x : Fin n → ℝ) :
    growingLinkDeterminant g c x =
      ∑ j : Fin (n+1), (-1 : ℝ)^(n+j.val) * c j *
        (Matrix.of fun i k : Fin n => g (j.succAbove i) (x k)).det := by
  rw [growingLinkDeterminant, Matrix.det_succ_row _ (Fin.last n)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.of_apply, Fin.lastCases_last, Fin.val_last, Matrix.submatrix,
    Fin.succAbove_last, Fin.lastCases_castSucc]
  have h : (Matrix.of fun i k : Fin n => g (j.succAbove k) (x i)) =
      (Matrix.of fun i k : Fin n => g (j.succAbove i) (x k)).transpose := rfl
  rw [h, Matrix.det_transpose]

private theorem growingPairingMatrix_det_expansion {n : ℕ} (μ : Measure ℝ)
    (f : Fin n → ℝ → ℝ) (g : Fin (n+1) → ℝ → ℝ) (c : Fin (n+1) → ℝ) :
    (growingPairingMatrix μ f g c).det =
      ∑ j : Fin (n+1), (-1 : ℝ)^(n+j.val) * c j *
        (Matrix.of fun i k : Fin n => ∫ u, f i u * g (j.succAbove k) u ∂μ).det := by
  rw [growingPairingMatrix, Matrix.det_succ_row _ (Fin.last n)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.of_apply, Fin.lastCases_last, Fin.val_last, Matrix.submatrix,
    Fin.succAbove_last, Fin.lastCases_castSucc]

/-- The bordered continuous Andréief contraction for Proposition 4.9.
All physical positions are integrated against the actual product measure;
in particular the proof applies to the mixed Lebesgue/Dirac measures used
for marked tests. The factorial counts only the (n) physical positions. -/
theorem integral_andreief_growing_row {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f : Fin n → ℝ → ℝ) (g : Fin (n+1) → ℝ → ℝ) (c : Fin (n+1) → ℝ)
    (hfg : ∀ i j, Integrable (fun u => f i u * g j u) μ) :
    let ν := Measure.pi fun _ : Fin n => μ
    let F := fun x => (Matrix.of fun i j => f i (x j)).det * growingLinkDeterminant g c x
    Integrable F ν ∧ (∫ x, F x ∂ν) = (n.factorial : ℝ) * (growingPairingMatrix μ f g c).det := by
  let ν := Measure.pi fun _ : Fin n => μ
  let K (j : Fin (n+1)) := (-1 : ℝ)^(n+j.val) * c j
  let G (j : Fin (n+1)) := andreiefIntegrand f (fun i => g (j.succAbove i))
  have hG (j : Fin (n+1)) : Integrable (G j) ν :=
    integrable_andreiefIntegrand μ f (fun i => g (j.succAbove i))
      (fun a b => hfg a (j.succAbove b))
  have hEq : (fun x => (Matrix.of fun i j => f i (x j)).det * growingLinkDeterminant g c x) =
      fun x => ∑ j, K j * G j x := by
    funext x
    rw [growingLinkDeterminant_expansion, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold K G andreiefIntegrand
    ring
  dsimp only
  rw [hEq]
  refine ⟨integrable_finsetSum _ (fun j _ => (hG j).const_mul _), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (hG j).const_mul _), growingPairingMatrix_det_expansion,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, integral_andreief_full_product μ f (fun i => g (j.succAbove i))
    (fun a b => hfg a (j.succAbove b))]
  unfold K
  ring

/-- Propagate each previously inserted virtual row through the next scalar
link and append the virtual row for that link. -/
def growingVirtualFunctions (μ : ℕ → Measure ℝ) (K : ℕ → ℝ → ℝ → ℝ)
    (v : ℕ → ℝ → ℝ) : (n : ℕ) → Fin n → ℝ → ℝ
  | 0 => Fin.elim0
  | n+1 => fun i y =>
      Fin.lastCases (v n y) (fun k => ∫ x, growingVirtualFunctions μ K v n k x * K n x y ∂μ n) i

/-- Successively integrate the physical rows of the determinant product,
keeping the last row fixed. This is the source integrand before contraction. -/
def growingRowFold (μ : ℕ → Measure ℝ) (K : ℕ → ℝ → ℝ → ℝ)
    (v : ℕ → ℝ → ℝ) : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0 => fun _ => 1
  | n+1 => fun y => ∫ x : Fin n → ℝ, growingRowFold μ K v n x *
      growingLinkDeterminant (fun j u => K n u (y j)) (fun j => v n (y j)) x
      ∂Measure.pi (fun _ : Fin n => μ n)

/-- The actual iterated contraction of the growing rows gives the
evaluation determinant of the propagated virtual functions. -/
theorem growingRowFold_eq_det (μ : ℕ → Measure ℝ) [∀ n, SigmaFinite (μ n)]
    (K : ℕ → ℝ → ℝ → ℝ) (v : ℕ → ℝ → ℝ) (n : ℕ)
    (hpair : ∀ k < n, ∀ i : Fin k, ∀ y,
      Integrable (fun x => growingVirtualFunctions μ K v k i x * K k x y) (μ k))
    (y : Fin n → ℝ) :
    growingRowFold μ K v n y =
      (∏ k ∈ Finset.range n, (k.factorial : ℝ)) *
        (Matrix.of fun i j => growingVirtualFunctions μ K v n i (y j)).det := by
  induction n with
  | zero => simp [growingRowFold]
  | succ n ih =>
    rw [growingRowFold]
    simp_rw [ih (fun k hk => hpair k (by omega)), mul_assoc]
    rw [integral_const_mul]
    have h := (integral_andreief_growing_row (μ n)
      (growingVirtualFunctions μ K v n) (fun j x => K n x (y j)) (fun j => v n (y j))
      (fun i j => hpair n (by omega) i (y j))).2
    rw [h, ← mul_assoc, Finset.prod_range_succ]
    rfl

/-- Terminal contraction of the growing chain uses one factorial for each
physical row. The remaining matrix is the endpoint pairing with all the
propagated virtual functions. -/
theorem integral_growingRowFold_terminal (μ : ℕ → Measure ℝ) [∀ n, SigmaFinite (μ n)]
    (K : ℕ → ℝ → ℝ → ℝ) (v : ℕ → ℝ → ℝ) (n : ℕ) (g : Fin n → ℝ → ℝ)
    (hpair : ∀ k < n, ∀ i : Fin k, ∀ y,
      Integrable (fun x => growingVirtualFunctions μ K v k i x * K k x y) (μ k))
    (hend : ∀ i j, Integrable (fun x => growingVirtualFunctions μ K v n i x * g j x) (μ n)) :
    let ν := Measure.pi fun _ : Fin n => μ n
    let F := fun y => growingRowFold μ K v n y * (Matrix.of fun i j => g i (y j)).det
    Integrable F ν ∧
    (∫ y, F y ∂ν) =
      (∏ k ∈ Finset.range (n+1), (k.factorial : ℝ)) *
        (Matrix.of fun i j => ∫ x, growingVirtualFunctions μ K v n i x * g j x ∂μ n).det := by
  dsimp only
  simp_rw [growingRowFold_eq_det μ K v n hpair, mul_assoc]
  refine ⟨(integrable_andreiefIntegrand _ _ _ hend).const_mul _, ?_⟩
  rw [integral_const_mul]
  change ((∏ k ∈ Finset.range n, (k.factorial : ℝ)) *
    (∫ y, andreiefIntegrand (growingVirtualFunctions μ K v n) g y
      ∂Measure.pi (fun _ : Fin n => μ n))) = _
  rw [integral_andreief_full_product _ _ _ hend,
    Finset.prod_range_succ, mul_assoc]

/-- Physical rows of sizes zero through `n - 1`, with a separate terminal
row of size `n`. -/
def GrowingHistory : ℕ → Type
  | 0 => Unit
  | n+1 => GrowingHistory n × (Fin n → ℝ)

instance growingHistoryMeasurableSpace : (n : ℕ) → MeasurableSpace (GrowingHistory n)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | n+1 => MeasurableSpace.prod (growingHistoryMeasurableSpace n) inferInstance

/-- Product reference measure for the physical rows of a growing chain. -/
def growingHistoryMeasure (μ : ℕ → Measure ℝ) : (n : ℕ) → Measure (GrowingHistory n)
  | 0 => Measure.dirac ()
  | n+1 => (growingHistoryMeasure μ n).prod (Measure.pi fun _ : Fin n => μ n)

instance sigmaFinite_growingHistoryMeasure (μ : ℕ → Measure ℝ) [∀ n, SigmaFinite (μ n)]
    (n : ℕ) : SigmaFinite (growingHistoryMeasure μ n) := by
  induction n with
  | zero =>
    change SigmaFinite (Measure.dirac () : Measure Unit)
    infer_instance
  | succ n ih =>
    let := ih
    change SigmaFinite ((growingHistoryMeasure μ n).prod (Measure.pi fun _ : Fin n => μ n))
    infer_instance

/-- Literal product of growing link determinants, with the terminal row
fixed. Only the physical sites are included in the product space. -/
def growingHistoryDensity (K : ℕ → ℝ → ℝ → ℝ) (v : ℕ → ℝ → ℝ) :
    (n : ℕ) → GrowingHistory n → (Fin n → ℝ) → ℝ
  | 0 => fun _ _ => 1
  | n+1 => fun h y => growingHistoryDensity K v n h.1 h.2 *
      growingLinkDeterminant (fun j u => K n u (y j)) (fun j => v n (y j)) h.2

/-- A Fubini input for the actual signed product with its last row fixed. -/
def HasIntegrableGrowingPrefixes (μ : ℕ → Measure ℝ) (K : ℕ → ℝ → ℝ → ℝ)
    (v : ℕ → ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ k ≤ n, ∀ y, Integrable (fun h => growingHistoryDensity K v k h y)
    (growingHistoryMeasure μ k)

theorem integral_growingHistoryDensity_eq_growingRowFold
    (μ : ℕ → Measure ℝ) [∀ n, SigmaFinite (μ n)]
    (K : ℕ → ℝ → ℝ → ℝ) (v : ℕ → ℝ → ℝ) (n : ℕ)
    (hprefix : HasIntegrableGrowingPrefixes μ K v n) (y : Fin n → ℝ) :
    (∫ h, growingHistoryDensity K v n h y ∂growingHistoryMeasure μ n) =
      growingRowFold μ K v n y := by
  induction n with
  | zero =>
    change (∫ _ : Unit, (1 : ℝ) ∂Measure.dirac ()) = 1
    rw [integral_dirac]
  | succ n ih =>
    have hint : Integrable (fun h : GrowingHistory n × (Fin n → ℝ) =>
        growingHistoryDensity K v n h.1 h.2 *
          growingLinkDeterminant (fun j u => K n u (y j)) (fun j => v n (y j)) h.2)
        ((growingHistoryMeasure μ n).prod (Measure.pi fun _ : Fin n => μ n)) :=
      hprefix (n+1) (by omega) y
    change (∫ h : GrowingHistory n × (Fin n → ℝ),
      growingHistoryDensity K v n h.1 h.2 *
        growingLinkDeterminant (fun j u => K n u (y j)) (fun j => v n (y j)) h.2
        ∂((growingHistoryMeasure μ n).prod (Measure.pi fun _ : Fin n => μ n))) = _
    rw [integral_prod_symm _ hint]
    simp_rw [integral_mul_const, ih (fun k hk => hprefix k (by omega))]
    rfl

/-- The physical determinant product through the terminal row of (51). -/
def growingChainDensity (K : ℕ → ℝ → ℝ → ℝ) (v : ℕ → ℝ → ℝ) (n : ℕ)
    (g : Fin n → ℝ → ℝ) (h : GrowingHistory n × (Fin n → ℝ)) : ℝ :=
  growingHistoryDensity K v n h.1 h.2 * (Matrix.of fun i j => g i (h.2 j)).det

/-- The full joint integral of the signed growing chain in Proposition 4.9
is the determinant of endpoint pairings times the physical row factorials. -/
theorem integral_growingChainDensity_eq_gram (μ : ℕ → Measure ℝ)
    [∀ n, SigmaFinite (μ n)] (K : ℕ → ℝ → ℝ → ℝ) (v : ℕ → ℝ → ℝ)
    (n : ℕ) (g : Fin n → ℝ → ℝ)
    (hpair : ∀ k < n, ∀ i : Fin k, ∀ y,
      Integrable (fun x => growingVirtualFunctions μ K v k i x * K k x y) (μ k))
    (hend : ∀ i j, Integrable (fun x => growingVirtualFunctions μ K v n i x * g j x) (μ n))
    (hprefix : HasIntegrableGrowingPrefixes μ K v n)
    (hjoint : Integrable (growingChainDensity K v n g)
      ((growingHistoryMeasure μ n).prod (Measure.pi fun _ : Fin n => μ n))) :
    (∫ h, growingChainDensity K v n g h
      ∂((growingHistoryMeasure μ n).prod (Measure.pi fun _ : Fin n => μ n))) =
      (∏ k ∈ Finset.range (n+1), (k.factorial : ℝ)) *
        (Matrix.of fun i j => ∫ x, growingVirtualFunctions μ K v n i x * g j x ∂μ n).det := by
  unfold growingChainDensity at hjoint ⊢
  rw [integral_prod_symm _ hjoint]
  simp_rw [integral_mul_const, integral_growingHistoryDensity_eq_growingRowFold μ K v n hprefix]
  exact (integral_growingRowFold_terminal μ K v n g hpair hend).2

end
end ExactSolIPS
