module

public import InfiniteDyson.FiniteMarkedGaussianTransfer
public import InfiniteDyson.FiniteRowChainProduct
public import InfiniteDyson.FiniteDysonGridDensity
public import InfiniteDyson.FiniteMarkedMeasureExpansion

/-! Exact product-measure and integrand adapters for finite marked Dyson
arrays. Marks occupy actual scalar particle slots; no factorial is built into
the measure, and all integrability follows from the checked Gaussian chain. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set
open InterlacingDiffusions
open scoped NNReal ENNReal BigOperators

namespace InfiniteDyson
noncomputable section

/-- Currying a rectangular finite product measure gives the ordinary product
of row measures, including mixed continuous/atomic scalar factors. -/
theorem measurePreserving_finite_array_curry {m n : ℕ}
    (μ : Fin m × Fin n → Measure ℝ) [∀ a, SigmaFinite (μ a)] :
    MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin n) ℝ)
      (Measure.pi μ) (Measure.pi (fun k => Measure.pi (fun j => μ (k,j)))) := by
  apply MeasurePreserving.symm (MeasurableEquiv.curry (Fin m) (Fin n) ℝ).symm
  refine ⟨(MeasurableEquiv.curry (Fin m) (Fin n) ℝ).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun A hA => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have hp : (MeasurableEquiv.curry (Fin m) (Fin n) ℝ).symm ⁻¹' Set.pi Set.univ A =
      Set.pi Set.univ (fun k => Set.pi Set.univ (fun j => A (k,j))) := by
    ext y
    simp only [MeasurableEquiv.coe_curry_symm, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, forall_const]
    exact ⟨fun h k j => h (k,j), fun h ⟨k,j⟩ => h k j⟩
  rw [hp, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type fun a : Fin m × Fin n => μ a (A a)).symm

/-- The unmarked scalar measure in every time/particle slot. -/
def markedDysonSlotBase {m n : ℕ} : Fin m × Fin n → Measure ℝ := fun _ => volume

/-- Mark i contributes a genuine Dirac measure only at its observation level. -/
def markedDysonSlotMark {ι : Type*} {m n : ℕ}
    (level : ι → Fin m) (z : ι → ℝ) (a : Fin m × Fin n) (i : ι) : Measure ℝ :=
  if a.1 = level i then Measure.dirac (z i) else 0

instance markedDysonSlotBase_sigmaFinite {m n : ℕ} (a : Fin m × Fin n) :
    SigmaFinite (markedDysonSlotBase a) := by unfold markedDysonSlotBase; infer_instance

instance markedDysonSlotMark_sigmaFinite {ι : Type*} {m n : ℕ}
    (level : ι → Fin m) (z : ι → ℝ) (a : Fin m × Fin n) (i : ι) :
    SigmaFinite (markedDysonSlotMark level z a i) := by
  unfold markedDysonSlotMark
  split_ifs <;> infer_instance

/-- Each slot's finite marked sum is exactly the scalar marked reference
measure at that time; strict ordering makes level and time equality equivalent. -/
theorem markedDysonSlotMeasure_eq {ι : Type*} {m n : ℕ}
    (S : Finset ι) (level : ι → Fin m) (z : ι → ℝ)
    (t : Fin m → ℝ≥0) (ht : Function.Injective t) (k : Fin m) (j : Fin n) :
    markedDysonSlotBase (k,j) + ∑ i ∈ S, markedDysonSlotMark level z (k,j) i =
      observationMarkedMeasure S (fun i => t (level i)) z (t k) := by
  classical
  unfold markedDysonSlotBase markedDysonSlotMark observationMarkedMeasure
  rw [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [ht.eq_iff, eq_comm]

/-- Measure-preserving flattening with precisely the actual level-marked
row measures. -/
theorem measurePreserving_markedDysonSlot_curry {ι : Type*} {m n : ℕ}
    (S : Finset ι) (level : ι → Fin m) (z : ι → ℝ)
    (t : Fin m → ℝ≥0) (ht : Function.Injective t) :
    MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin n) ℝ)
      (markedProductMeasure markedDysonSlotBase (markedDysonSlotMark level z) S)
      (Measure.pi (fun k => Measure.pi (fun _ : Fin n =>
        observationMarkedMeasure S (fun i => t (level i)) z (t k)))) := by
  classical
  have (a : Fin m × Fin n) : SigmaFinite
      (markedDysonSlotBase a + ∑ i ∈ S, markedDysonSlotMark level z a i) := by
    have hs : SigmaFinite (∑ i ∈ S, markedDysonSlotMark level z a i) := by
      induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; infer_instance
      | @insert i S hi ih => rw [Finset.sum_insert hi]; infer_instance
    infer_instance
  convert measurePreserving_finite_array_curry
    (fun a : Fin m × Fin n => markedDysonSlotBase a + ∑ i ∈ S, markedDysonSlotMark level z a i) using 1
  congr 1
  congr 1
  funext k
  congr 1
  funext j
  exact (markedDysonSlotMeasure_eq S level z t ht k j).symm

/-- The scalar measure at chronological index k of the actual recursive
chain, with the exact list-length cast made explicit. -/
theorem observationMarkedChain_get_measure {ι : Type*}
    (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ)
    {m : ℕ} (t : Fin m → ℝ≥0) (s : ℝ≥0) (k : Fin m) :
    ((observationMarkedChain S τ z m t s).get
      (Fin.cast (observationMarkedChain_length S τ z t s).symm k)).measure =
      observationMarkedMeasure S τ z (t k) := by
  change ((observationMarkedChain S τ z m t s)[k.val]'(by
    rw [observationMarkedChain_length]
    exact k.isLt)).measure = _
  induction m generalizing s with
  | zero => exact k.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [observationMarkedChain, observationMarkedStep]
    · simpa [observationMarkedChain, Fin.tail] using ih (Fin.tail t) (t 0) k

/-- The actual chronological row-array carrier, reindexed only by the checked
length identity of the observation chain. -/
def observationRowArrayEquiv {ι : Type*} {m n : ℕ}
    (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ) (t : Fin m → ℝ≥0) (s : ℝ≥0) :
    (Fin m → Fin n → ℝ) ≃ᵐ
      (Fin (observationMarkedChain S τ z m t s).length → Fin n → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => Fin n → ℝ)
    (finCongr (observationMarkedChain_length S τ z t s)).symm

theorem observationRowArrayEquiv_apply {ι : Type*} {m n : ℕ}
    (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ) (t : Fin m → ℝ≥0) (s : ℝ≥0)
    (y : Fin m → Fin n → ℝ) (k : Fin (observationMarkedChain S τ z m t s).length) :
    observationRowArrayEquiv S τ z t s y k =
      y (Fin.cast (observationMarkedChain_length S τ z t s) k) := rfl

/-- The cast row-array product is exactly the genuine chain array measure. -/
theorem measurePreserving_observationRowArrayEquiv {ι : Type*} {m n : ℕ}
    (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ) (t : Fin m → ℝ≥0) (s : ℝ≥0) :
    MeasurePreserving (observationRowArrayEquiv (n := n) S τ z t s)
      (Measure.pi (fun k => Measure.pi (fun _ : Fin n => observationMarkedMeasure S τ z (t k))))
      (finiteRowArrayMeasure n (observationMarkedChain S τ z m t s)) := by
  have hp := measurePreserving_piCongrLeft
    (α := fun _ : Fin (observationMarkedChain S τ z m t s).length => Fin n → ℝ)
    (fun k => Measure.pi (fun _ : Fin n =>
      ((observationMarkedChain S τ z m t s).get k).measure))
    (finCongr (observationMarkedChain_length S τ z t s)).symm
  unfold observationRowArrayEquiv finiteRowArrayMeasure
  convert hp using 1
  congr 1
  funext k
  congr 1
  funext j
  exact (observationMarkedChain_get_measure S τ z t s k).symm

/-- The composite of ordinary currying and the exact chain-length cast. -/
def markedDysonFlatArrayEquiv {ι : Type*} {m n : ℕ}
    (S : Finset ι) (level : ι → Fin m) (z : ι → ℝ) (t : Fin m → ℝ≥0) (s : ℝ≥0) :
    ((Fin m × Fin n) → ℝ) ≃ᵐ
      (Fin (observationMarkedChain S (fun i => t (level i)) z m t s).length → Fin n → ℝ) :=
  (MeasurableEquiv.curry (Fin m) (Fin n) ℝ).trans
    (observationRowArrayEquiv S (fun i => t (level i)) z t s)

theorem measurePreserving_markedDysonFlatArrayEquiv {ι : Type*} {m n : ℕ}
    (S : Finset ι) (level : ι → Fin m) (z : ι → ℝ)
    (t : Fin m → ℝ≥0) (ht : Function.Injective t) (s : ℝ≥0) :
    MeasurePreserving (markedDysonFlatArrayEquiv (n := n) S level z t s)
      (markedProductMeasure markedDysonSlotBase (markedDysonSlotMark level z) S)
      (finiteRowArrayMeasure n (observationMarkedChain S (fun i => t (level i)) z m t s)) :=
  (measurePreserving_observationRowArrayEquiv S (fun i => t (level i)) z t s).comp
    (measurePreserving_markedDysonSlot_curry S level z t ht)

/-- The recursive row-chain point represented by a chronological array. -/
def observationRowsToChain {ι : Type*} {m n : ℕ}
    (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ) (t : Fin m → ℝ≥0) (s : ℝ≥0)
    (y : Fin m → Fin n → ℝ) : FiniteRowChain n (observationMarkedChain S τ z m t s).length :=
  (finiteRowChainEquiv n _).symm (observationRowArrayEquiv S τ z t s y)

theorem observationRowsToChain_succ {ι : Type*} {m n : ℕ}
    (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ) (t : Fin (m+1) → ℝ≥0) (s : ℝ≥0)
    (y : Fin (m+1) → Fin n → ℝ) :
    observationRowsToChain S τ z t s y =
      (y 0, observationRowsToChain S τ z (Fin.tail t) (t 0) (Fin.tail y)) := by
  rfl

/-- Elapsed observation times with an arbitrary deterministic source time. -/
def finiteObservationElapsed {m : ℕ} (s : ℝ≥0) (t : Fin m → ℝ≥0) (k : Fin m) : ℝ≥0 :=
  t k - finiteGridPrevious s t k

theorem finiteGridPrevious_succ_head {E : Type*} {m : ℕ} (s : E)
    (t : Fin (m+1) → E) (k : Fin m) :
    finiteGridPrevious s t k.succ = finiteGridPrevious (t 0) (Fin.tail t) k := by
  cases m with
  | zero => exact k.elim0
  | succ m => refine Fin.cases rfl (fun j => rfl) k

theorem finiteObservationElapsed_zero {m : ℕ} (s : ℝ≥0) (t : Fin (m+1) → ℝ≥0) :
    finiteObservationElapsed s t 0 = t 0 - s := rfl

theorem finiteObservationElapsed_succ {m : ℕ} (s : ℝ≥0)
    (t : Fin (m+1) → ℝ≥0) (k : Fin m) :
    finiteObservationElapsed s t k.succ = finiteObservationElapsed (t 0) (Fin.tail t) k := by
  simp only [finiteObservationElapsed, finiteGridPrevious_succ_head, Fin.tail]

/-- The transition determinant is literally the complex coercion of the real
Gaussian determinant, with the same initial-row/terminal-column order. -/
theorem det_gaussianPDFReal_complex_eq {n : ℕ} (v : ℝ≥0) (x y : Fin n → ℝ) :
    (Matrix.of (fun i j => (gaussianPDFReal (x i) v (y j) : ℂ))).det =
      (determinantKernel (fun a b => gaussianPDFReal a v b) x y : ℂ) := by
  exact (RingHom.map_det Complex.ofRealHom (Matrix.of
    (fun i j => gaussianPDFReal (x i) v (y j)))).symm

/-- The literal complex Andréief integrand equals the real killed Gaussian
chain divided by the initial Vandermonde. This identity is pointwise on every
row array, independent of the finite marks in its reference measure. -/
theorem finiteAndreief_observationRows_eq_killedChain
    {ι : Type*} {n : ℕ} (a : Fin n → ℝ) (ha : Function.Injective a)
    (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ)
    {m : ℕ} (t : Fin m → ℝ≥0) (s : ℝ≥0) (x : Fin n → ℝ)
    (y : Fin m → Fin n → ℝ) :
    finiteAndreiefChainIntegrand (observationMarkedChain S τ z m t s)
      (fun i => gaussianDualValue a i (observationChainTerminal m t s)) x
      (observationRowsToChain S τ z t s y) =
      ((finiteKilledChainWeight
        (fun k u v => gaussianPDFReal u (finiteObservationElapsed s t k) v) x y /
          vandermonde a : ℝ) : ℂ) := by
  induction m generalizing s x with
  | zero =>
    change (Matrix.of (fun i j : Fin n =>
      (imaginaryGaussianPolynomialTransform s
        (Lagrange.basis univ (fun k => (a k : ℂ)) i)).eval (x j : ℂ))).det =
      ((vandermonde x / vandermonde a : ℝ) : ℂ)
    exact det_imaginaryGaussianLagrange_real_nodes s a ha x
  | succ m ih =>
    rw [observationRowsToChain_succ]
    change (Matrix.of (fun i j => (gaussianPDFReal (x i) (t 0 - s) (y 0 j) : ℂ))).det *
      finiteAndreiefChainIntegrand (observationMarkedChain S τ z m (Fin.tail t) (t 0))
        (fun i => gaussianDualValue a i (observationChainTerminal m (Fin.tail t) (t 0))) (y 0)
        (observationRowsToChain S τ z (Fin.tail t) (t 0) (Fin.tail y)) = _
    rw [ih, det_gaussianPDFReal_complex_eq]
    have hp : Fin.tail (fun k u v => gaussianPDFReal u (finiteObservationElapsed s t k) v) =
        (fun k u v => gaussianPDFReal u (finiteObservationElapsed (t 0) (Fin.tail t) k) v) := by
      funext k u v
      rw [Fin.tail, finiteObservationElapsed_succ]
    change _ = ((determinantKernel
      (fun u v => gaussianPDFReal u (finiteObservationElapsed s t 0) v) x (y 0) *
        finiteKilledChainWeight (Fin.tail (fun k u v => gaussianPDFReal u
          (finiteObservationElapsed s t k) v)) (y 0) (Fin.tail y) / vandermonde a : ℝ) : ℂ)
    simp only [finiteObservationElapsed_zero, hp, Complex.ofReal_div, Complex.ofReal_mul, mul_div_assoc]

/-- The full-chain L¹ field also covers the empty chain, whose carrier is a
single point. -/
theorem AndreiefChainIntegrable.integrable_full {n : ℕ}
    {q : Fin n → ℝ → ℂ} {L : List AndreiefChainStep}
    (h : AndreiefChainIntegrable q L) (x : Fin n → ℝ) :
    Integrable (finiteAndreiefChainIntegrand L q x) (finiteRowChainMeasure n L) := by
  cases L with
  | nil =>
    change Integrable (fun _ : PUnit => (Matrix.of (fun i j => q i (x j))).det) (Measure.dirac PUnit.unit)
    exact integrable_const _
  | cons step L => exact h.2.1 x

/-- Actual chronological-array integrability of the terminal dual Gaussian
chain, supplied entirely by the marked Gaussian chain estimate. -/
theorem integrable_finiteAndreief_observationRows
    {ι : Type*} {n m : ℕ} (a : Fin n → ℝ)
    (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ)
    (t : Fin m → ℝ≥0) (ht : StrictMono t) (s : ℝ≥0) (hs : ∀ k, s < t k)
    (x : Fin n → ℝ) :
    Integrable (fun y : Fin m → Fin n → ℝ =>
      finiteAndreiefChainIntegrand (observationMarkedChain S τ z m t s)
        (fun i => gaussianDualValue a i (observationChainTerminal m t s)) x
        (observationRowsToChain S τ z t s y))
      (Measure.pi (fun k => Measure.pi (fun _ : Fin n => observationMarkedMeasure S τ z (t k)))) := by
  let L := observationMarkedChain S τ z m t s
  have hi := (gaussianMarkedChain_integrable
    (fun i => gaussianDualPolynomial a i (observationChainTerminal m t s)) L
    (observationMarkedChain_isGaussianMarked S τ z t ht hs)).integrable_full x
  have hia := (measurePreserving_finiteRowChainEquiv n L).symm.integrable_comp_of_integrable hi
  have hiy := (measurePreserving_observationRowArrayEquiv (n := n) S τ z t s).integrable_comp_of_integrable hia
  have hq : (fun i => gaussianDualValue a i (observationChainTerminal m t s)) =
      (fun i (u : ℝ) => (gaussianDualPolynomial a i (observationChainTerminal m t s)).eval (u : ℂ)) := rfl
  rw [hq]
  simpa only [Function.comp_def, observationRowsToChain, L] using hiy

/-- The common observable for all marked products. All dependence on the mark
set belongs to the measure; the observable is the literal normalized killed
Gaussian chain on flattened particle slots. -/
def finiteMarkedDysonArrayIntegrand {m n : ℕ} (a : Fin n → ℝ) (t : Fin m → ℝ≥0)
    (u : Fin m × Fin n → ℝ) : ℂ :=
  ((finiteKilledChainWeight (fun k x y => gaussianPDFReal x (finiteGridElapsed t k) y)
    a (fun k j => u (k,j)) / vandermonde a : ℝ) : ℂ)

/-- Exact pointwise bridge from the literal chain integrand to the common
flattened observable, including the chain-length cast and terminal time. -/
theorem finiteAndreief_markedDysonArray_eq_integrand {ι : Type*} {m n : ℕ}
    (a : Fin n → ℝ) (ha : Function.Injective a)
    (S : Finset ι) (level : ι → Fin m) (z : ι → ℝ) (t : Fin m → ℝ≥0)
    (u : Fin m × Fin n → ℝ) :
    finiteAndreiefChainIntegrand (observationMarkedChain S (fun i => t (level i)) z m t 0)
      (fun i => gaussianDualValue a i (observationChainTerminal m t 0)) a
      ((finiteRowChainEquiv n _).symm (markedDysonFlatArrayEquiv S level z t 0 u)) =
      finiteMarkedDysonArrayIntegrand a t u :=
  finiteAndreief_observationRows_eq_killedChain a ha S (fun i => t (level i)) z t 0 a
    (fun k j => u (k,j))

/-- Actual L¹ integrability of the common observable under every finite marked
product measure. No coefficient expansion, factorial, or domination premise
is assumed. -/
theorem integrable_finiteMarkedDysonArrayIntegrand {ι : Type*} {m n : ℕ}
    (a : Fin n → ℝ) (ha : Function.Injective a)
    (S : Finset ι) (level : ι → Fin m) (z : ι → ℝ)
    (t : Fin m → ℝ≥0) (ht : StrictMono t) (hpos : ∀ k, 0 < t k) :
    Integrable (finiteMarkedDysonArrayIntegrand a t)
      (markedProductMeasure markedDysonSlotBase (markedDysonSlotMark level z) S) := by
  have hi := integrable_finiteAndreief_observationRows a S (fun i => t (level i)) z t ht 0 hpos a
  have hflat := (measurePreserving_markedDysonSlot_curry (n := n) S level z t ht.injective).integrable_comp_of_integrable hi
  apply hflat.congr
  exact Filter.Eventually.of_forall (fun u =>
    finiteAndreief_markedDysonArray_eq_integrand a ha S level z t u)

/-- Full marked-product integrability, ready for finite coefficient extraction. -/
theorem integrable_finiteMarkedDysonArrayIntegrand_full
    {ι : Type*} [Fintype ι] {m n : ℕ}
    (a : Fin n → ℝ) (ha : Function.Injective a) (level : ι → Fin m) (z : ι → ℝ)
    (t : Fin m → ℝ≥0) (ht : StrictMono t) (hpos : ∀ k, 0 < t k) :
    Integrable (finiteMarkedDysonArrayIntegrand a t)
      (markedProductMeasure markedDysonSlotBase (markedDysonSlotMark level z) Finset.univ) :=
  integrable_finiteMarkedDysonArrayIntegrand a ha Finset.univ level z t ht hpos

end
end InfiniteDyson
