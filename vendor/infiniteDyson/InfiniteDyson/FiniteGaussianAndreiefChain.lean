module

public import InfiniteDyson.ComplexAndreief
public import InfiniteDyson.FiniteGaussianBiorthogonality

/-! Repeated complex Andréief for actual continuous row chains. Scalar
measures may have atoms. The full row product is represented by a literal
finite iterated product, with one factor for each observed time. -/

@[expose] public section

open MeasureTheory Finset Matrix
open scoped BigOperators

namespace InfiniteDyson
noncomputable section

/-- One scalar transition and its actual integration measure. -/
structure AndreiefChainStep where
  measure : Measure ℝ
  sigmaFinite : SigmaFinite measure
  kernel : ℝ → ℝ → ℂ

instance (s : AndreiefChainStep) : SigmaFinite s.measure := s.sigmaFinite

/-- A finite row chain, as a literal iterated product of full labelled rows. -/
def FiniteRowChain (n : ℕ) : ℕ → Type
  | 0 => PUnit
  | m + 1 => (Fin n → ℝ) × FiniteRowChain n m

instance finiteRowChainMeasurableSpace (n : ℕ) : (m : ℕ) → MeasurableSpace (FiniteRowChain n m)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | m + 1 => @Prod.instMeasurableSpace (Fin n → ℝ) (FiniteRowChain n m)
      inferInstance (finiteRowChainMeasurableSpace n m)

/-- The actual product measure on the full row chain; no ordering quotient
or factorial is built into the measure. -/
def finiteRowChainMeasure (n : ℕ) : (L : List AndreiefChainStep) →
    Measure (FiniteRowChain n L.length)
  | [] => Measure.dirac PUnit.unit
  | s :: L => (Measure.pi (fun _ : Fin n => s.measure)).prod (finiteRowChainMeasure n L)

instance finiteRowChainMeasure_sigmaFinite (n : ℕ) :
    (L : List AndreiefChainStep) → SigmaFinite (finiteRowChainMeasure n L)
  | [] => inferInstanceAs (SigmaFinite (Measure.dirac PUnit.unit))
  | s :: L => by
      let := finiteRowChainMeasure_sigmaFinite n L
      exact inferInstanceAs (SigmaFinite
        ((Measure.pi (fun _ : Fin n => s.measure)).prod (finiteRowChainMeasure n L)))

/-- Repeated ordinary scalar pairings, in chronological kernel order. -/
def scalarAndreiefChain : List AndreiefChainStep → (ℝ → ℂ) → ℝ → ℂ
  | [], q, x => q x
  | s :: L, q, x => ∫ y, s.kernel x y * scalarAndreiefChain L q y ∂s.measure

/-- The literal determinant transition chain times its terminal determinant.
The first determinant has initial rows and terminal columns. -/
def finiteAndreiefChainIntegrand {n : ℕ} : (L : List AndreiefChainStep) →
    (Fin n → ℝ → ℂ) → (Fin n → ℝ) → FiniteRowChain n L.length → ℂ
  | [], q, x, _ => (Matrix.of (fun i j => q i (x j))).det
  | s :: L, q, x, y =>
      (Matrix.of (fun i j => s.kernel (x i) (y.1 j))).det *
        finiteAndreiefChainIntegrand L q y.1 y.2

/-- Explicit L¹ obligations: the full determinant product on each remaining
chain, and the scalar pairings actually used at each contraction. -/
def AndreiefChainIntegrable {n : ℕ} (q : Fin n → ℝ → ℂ) : List AndreiefChainStep → Prop
  | [] => True
  | s :: L => AndreiefChainIntegrable q L ∧
      (∀ x : Fin n → ℝ, Integrable (finiteAndreiefChainIntegrand (s :: L) q x)
        (finiteRowChainMeasure n (s :: L))) ∧
      ∀ (x : ℝ) (i : Fin n), Integrable
        (fun y => s.kernel x y * scalarAndreiefChain L (q i) y) s.measure

/-- Repeated continuous Andréief with exact factorial normalization, for
arbitrary actual scalar measures (including mixed Lebesgue/Dirac measures). -/
theorem integral_finiteAndreiefChain {n : ℕ} (L : List AndreiefChainStep)
    (q : Fin n → ℝ → ℂ) (h : AndreiefChainIntegrable q L) (x : Fin n → ℝ) :
    (∫ y, finiteAndreiefChainIntegrand L q x y ∂finiteRowChainMeasure n L) =
      (n.factorial : ℂ) ^ L.length *
        (Matrix.of (fun i j => scalarAndreiefChain L (q i) (x j))).det := by
  induction L generalizing x with
  | nil =>
      change (∫ y : PUnit, (Matrix.of (fun i j => q i (x j))).det
        ∂Measure.dirac PUnit.unit) = _
      rw [integral_dirac' _ _ stronglyMeasurable_const]
      simp [scalarAndreiefChain]
  | cons s L ih =>
      change (∫ y : (Fin n → ℝ) × FiniteRowChain n L.length,
        (Matrix.of (fun i j => s.kernel (x i) (y.1 j))).det *
          finiteAndreiefChainIntegrand L q y.1 y.2
        ∂(Measure.pi (fun _ : Fin n => s.measure)).prod (finiteRowChainMeasure n L)) = _
      rw [integral_prod (fun y : (Fin n → ℝ) × FiniteRowChain n L.length =>
        (Matrix.of (fun i j => s.kernel (x i) (y.1 j))).det *
          finiteAndreiefChainIntegrand L q y.1 y.2) (h.2.1 x)]
      simp_rw [integral_const_mul, ih h.1]
      let D (z : Fin n → ℝ) := (Matrix.of
        (fun i j => scalarAndreiefChain L (q i) (z j))).det
      have he : (∫ z : Fin n → ℝ,
          (Matrix.of (fun i j => s.kernel (x i) (z j))).det *
            ((n.factorial : ℂ) ^ L.length * D z)
          ∂Measure.pi (fun _ : Fin n => s.measure)) =
          (n.factorial : ℂ) ^ L.length * ∫ z : Fin n → ℝ,
            (Matrix.of (fun i j => s.kernel (x i) (z j))).det * D z
              ∂Measure.pi (fun _ : Fin n => s.measure) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by ring
      rw [he]
      dsimp only [D]
      rw [integral_complex_andreief s.measure (fun i y => s.kernel (x i) y)
        (fun i y => scalarAndreiefChain L (q i) y) (fun i j => h.2.2 (x i) j)]
      have hd : (Matrix.of (fun i j => ∫ y, s.kernel (x i) y *
          scalarAndreiefChain L (q j) y ∂s.measure)).det =
          (Matrix.of (fun i j => scalarAndreiefChain (s :: L) (q i) (x j))).det := by
        rw [← Matrix.det_transpose]
        rfl
      rw [hd]
      simp only [List.length_cons, pow_succ]
      ring

/-- Dividing the actual full-product chain integral by one n! for each
integrated time row gives exactly the scalar-pairing determinant. -/
theorem integral_finiteAndreiefChain_normalized {n : ℕ} (L : List AndreiefChainStep)
    (q : Fin n → ℝ → ℂ) (h : AndreiefChainIntegrable q L) (x : Fin n → ℝ) :
    (∫ y, finiteAndreiefChainIntegrand L q x y ∂finiteRowChainMeasure n L) /
      (n.factorial : ℂ) ^ L.length =
        (Matrix.of (fun i j => scalarAndreiefChain L (q i) (x j))).det := by
  rw [integral_finiteAndreiefChain L q h x]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero n))

end
end InfiniteDyson
