module

public import InfiniteDyson.FiniteGaussianAndreiefChain

/-! The recursive actual row-product carrier is measurably identical to a
finite array of labelled rows, with the literal finite product measure. -/

@[expose] public section

open MeasureTheory

namespace InfiniteDyson
noncomputable section

/-- Reading the recursive full row product as a finite array in chronological order. -/
def finiteRowChainEquiv (n : ℕ) : (m : ℕ) →
    FiniteRowChain n m ≃ᵐ (Fin m → Fin n → ℝ)
  | 0 => by
      change PUnit ≃ᵐ (Fin 0 → Fin n → ℝ)
      exact MeasurableEquiv.ofUniqueOfUnique _ _
  | m + 1 =>
      ((MeasurableEquiv.refl (Fin n → ℝ)).prodCongr (finiteRowChainEquiv n m)).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℝ) 0).symm

/-- The ordinary finite product measure over time rows. -/
def finiteRowArrayMeasure (n : ℕ) (L : List AndreiefChainStep) :
    Measure (Fin L.length → Fin n → ℝ) :=
  Measure.pi (fun k => Measure.pi (fun _ : Fin n => (L.get k).measure))

theorem measurePreserving_finiteRowChainEquiv (n : ℕ) (L : List AndreiefChainStep) :
    MeasurePreserving (finiteRowChainEquiv n L.length)
      (finiteRowChainMeasure n L) (finiteRowArrayMeasure n L) := by
  induction L with
  | nil =>
      refine ⟨(finiteRowChainEquiv n 0).measurable, ?_⟩
      let e : PUnit ≃ᵐ (Fin 0 → Fin n → ℝ) := finiteRowChainEquiv n 0
      change Measure.map e (Measure.dirac PUnit.unit) = _
      rw [Measure.map_dirac' e.measurable]
      exact (Measure.pi_of_empty _ (e PUnit.unit)).symm
  | cons s L ih =>
      have hp := (MeasurePreserving.id (Measure.pi (fun _ : Fin n => s.measure))).prod ih
      have hsplit := (measurePreserving_piFinSuccAbove
        (fun k : Fin (s :: L).length => Measure.pi (fun _ : Fin n => ((s :: L).get k).measure)) 0).symm
      convert! hsplit.comp hp using 1

/-- Integrals over the genuine full chain may be written on the ordinary
finite array product, with no extra factorial or integrability assumption. -/
theorem integral_finiteRowChainEquiv {n : ℕ} (L : List AndreiefChainStep)
    (f : FiniteRowChain n L.length → ℂ) :
    (∫ y, f y ∂finiteRowChainMeasure n L) =
      ∫ y, f ((finiteRowChainEquiv n L.length).symm y) ∂finiteRowArrayMeasure n L := by
  have h := ((measurePreserving_finiteRowChainEquiv n L).symm).integral_comp'
    (f := (finiteRowChainEquiv n L.length).symm) f
  exact h.symm

/-- The continuous-chain determinant identity on the ordinary finite-array
product measure, with precisely one factorial for each integrated row. -/
theorem integral_finiteAndreiefChain_array_normalized {n : ℕ}
    (L : List AndreiefChainStep) (q : Fin n → ℝ → ℂ)
    (h : AndreiefChainIntegrable q L) (x : Fin n → ℝ) :
    (∫ y : Fin L.length → Fin n → ℝ,
      finiteAndreiefChainIntegrand L q x ((finiteRowChainEquiv n L.length).symm y)
      ∂finiteRowArrayMeasure n L) / (n.factorial : ℂ) ^ L.length =
      (Matrix.of (fun i j => scalarAndreiefChain L (q i) (x j))).det := by
  rw [← integral_finiteRowChainEquiv L (finiteAndreiefChainIntegrand L q x)]
  exact integral_finiteAndreiefChain_normalized L q h x

end
end InfiniteDyson
