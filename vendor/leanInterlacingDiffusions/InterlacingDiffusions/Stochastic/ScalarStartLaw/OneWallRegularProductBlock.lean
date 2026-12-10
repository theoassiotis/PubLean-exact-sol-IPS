module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularProductDeterminant
public import InterlacingDiffusions.Analysis.DiffusionBlockGenerator
public import InterlacingDiffusions.Analysis.DiffusionBlockTerminalProjection
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Compact terminal integration of the literal diffusion block. The
primal density contributes only its one-dimensional terminal submass. -/

@[expose] public section
noncomputable section

open Set Matrix MeasureTheory
open scoped BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {nx ny : ℕ}

local notation "ι" => Fin nx ⊕ Fin ny

/-- Product of the upper and lower compact terminal coordinate carriers. -/
def blockTerminalBox (nx ny : ℕ) (KX KY : Set ℝ) : Set (Fin nx ⊕ Fin ny → ℝ) :=
  univ.pi (Sum.elim (fun _ => KX) (fun _ => KY))

/-- Literal source matrix on the common sum of upper and lower coordinate
indices. The external time parameter is the remaining time. -/
def productBlockMatrix (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (p cdf phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ) (t : ℝ)
    (w z : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => diffusionBlockRows rank p cdf phat mhat
    (fun k => z (.inl k)) (fun k => z (.inr k)) i t (w i) j

/-- The signed terminal test against a measure supported on the compact
ranked carrier, written in the determinant's row and column ordering. -/
def productBlockTest (μ : Measure (ι → ℝ)) (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (p cdf phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ) (f : (ι → ℝ) → ℝ)
    (t : ℝ) (w : ι → ℝ) : ℝ :=
  ∫ z, f z * (productBlockMatrix rank p cdf phat mhat t w z).det ∂μ

/-- The integrated determinant bound depends on the terminal coordinate
volumes, the bounds on B/C/D, and the number of upper probability rows. -/
def productBlockEnvelope (nx ny : ℕ) (KX KY : Set ℝ) (F C : ℝ) : ℝ :=
  F * determinantEnvelope (nx+ny) 1 *
    (C * max (volume.real KX) (volume.real KY) + (nx : ℝ)) ^ (nx+ny)

set_option maxHeartbeats 700000 in
/-- Uniformly dominate the signed tested determinant using the upper
one-coordinate densities' submass. A uniformly small row or difference
of rows improves the same bound linearly. -/
theorem productBlockTest_bound_and_row_elimination
    (KX KY : Set ℝ) (hKX : IsCompact KX) (hKY : IsCompact KY)
    (μ : Measure (ι → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx ny KX KY))
    (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (p cdf phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ) (f : (ι → ℝ) → ℝ)
    (t : ℝ) (w : ι → ℝ) {F C : ℝ} (hF : 0 ≤ F) (hC : 1 ≤ C)
    (hf : ∀ᵐ z ∂μ, |f z| ≤ F)
    (hA : ∀ i : Fin nx, IntegrableOn (fun z => |p t (w (.inl i)) z|) KX volume ∧
      (∫ z in KX, |p t (w (.inl i)) z|) ≤ 1)
    (hB : ∀ (i : Fin nx) (j : Fin ny), ∀ z ∈ KY, |mhat z * (cdf t (w (.inl i)) z-rank i j)| ≤ C)
    (hCD₁ : ∀ (i : Fin ny), ∀ z ∈ KX, |diffusionTerminalC (p t) mhat (w (.inr i)) z| ≤ C)
    (hCD₂ : ∀ (i : Fin ny), ∀ z ∈ KY, |phat t (w (.inr i)) z| ≤ C) :
    let M := productBlockMatrix rank p cdf phat mhat t w
    let U := productBlockTest μ rank p cdf phat mhat f t w
    let scale := productBlockEnvelope nx ny KX KY F C
    ‖U‖ ≤ scale ∧
    (∀ (i : ι) (δ : ℝ), 0 < δ →
      (∀ z ∈ blockTerminalBox nx ny KX KY, ∀ j, |M z i j| ≤ δ) → ‖U‖ ≤ δ * scale) ∧
    (∀ (i k : ι), i ≠ k → ∀ (δ : ℝ), 0 < δ →
      (∀ z ∈ blockTerminalBox nx ny KX KY, ∀ j, |M z i j-M z k j| ≤ δ) → ‖U‖ ≤ δ * scale) := by
  classical
  intro M U scale
  let K : ι → Set ℝ := Sum.elim (fun _ => KX) (fun _ => KY)
  let ν : ι → Measure ℝ := fun j => volume.restrict (K j)
  let v : ι → ℝ → ℝ := Sum.elim (fun _ z => C + ∑ i : Fin nx, |p t (w (.inl i)) z|)
    (fun _ _ => C)
  let R := C * max (volume.real KX) (volume.real KY) + (nx : ℝ)
  have hCn : 0 ≤ C := zero_le_one.trans hC
  have hK (j : ι) : IsCompact (K j) := by cases j <;> assumption
  let (j : ι) : IsFiniteMeasure (ν j) := isFiniteMeasure_restrict.mpr (hK j).measure_lt_top.ne
  have hMeas : MeasurableSet (blockTerminalBox nx ny KX KY) :=
    MeasurableSet.univ_pi fun j => (hK j).measurableSet
  have hμp : μ ≤ Measure.pi ν := by
    rw [← Measure.restrict_pi_pi (μ := fun _ : ι => (volume : Measure ℝ)) K,← volume_pi]
    exact hμ
  have ha : ∀ᵐ z ∂μ, z ∈ blockTerminalBox nx ny KX KY := ae_mono hμ (ae_restrict_mem hMeas)
  have hv (j : ι) (z : ℝ) : 1 ≤ v j z := by
    cases j with
    | inl j => exact hC.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _))
    | inr j => exact hC
  have hAi : ∀ i : Fin nx, Integrable (fun z => |p t (w (.inl i)) z|) (volume.restrict KX) :=
    fun i => (hA i).1
  have hSumI : Integrable (fun z => ∑ i : Fin nx, |p t (w (.inl i)) z|) (volume.restrict KX) :=
    integrable_finsetSum _ (fun i _ => hAi i)
  have hvi (j : ι) : Integrable (v j) (ν j) := by
    cases j with
    | inl j =>
      change Integrable (fun z => C + ∑ i : Fin nx, |p t (w (.inl i)) z|) (volume.restrict KX)
      have : IsFiniteMeasure (volume.restrict KX) := isFiniteMeasure_restrict.mpr hKX.measure_lt_top.ne
      exact (integrable_const C).add hSumI
    | inr j =>
      exact (integrable_const C : Integrable (fun _ => C) (ν (.inr j)))
  have hvR (j : ι) : (∫ z, v j z ∂ν j) ≤ R := by
    cases j with
    | inl j =>
      have : IsFiniteMeasure (volume.restrict KX) := isFiniteMeasure_restrict.mpr hKX.measure_lt_top.ne
      change (∫ z in KX, C + ∑ i : Fin nx, |p t (w (.inl i)) z|) ≤ R
      rw [integral_add (integrable_const C) hSumI,integral_const,
        measureReal_restrict_apply_univ,smul_eq_mul,integral_finsetSum _ (fun i _ => hAi i)]
      have hs : (∑ i : Fin nx, ∫ z in KX, |p t (w (.inl i)) z|) ≤ (nx : ℝ) := by
        simpa using (Finset.sum_le_sum (fun i _ => (hA i).2) :
          (∑ i : Fin nx, ∫ z in KX, |p t (w (.inl i)) z|) ≤ ∑ _ : Fin nx, (1 : ℝ))
      exact add_le_add (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (le_max_left _ _) hCn) hs
    | inr j =>
      change (∫ _ in KY, C) ≤ R
      rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul]
      exact ((by simpa [mul_comm] using mul_le_mul_of_nonneg_left (le_max_right _ _) hCn :
        volume.real KY * C ≤ C * max (volume.real KX) (volume.real KY))).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hEntry (z : ι → ℝ) (hz : z ∈ blockTerminalBox nx ny KX KY) (i j : ι) :
      |M z i j| ≤ v j (z j) := by
    have hZ : ∀ j : ι, z j ∈ K j := mem_univ_pi.mp hz
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change |p t (w (.inl i)) (z (.inl j))| ≤ C + ∑ k : Fin nx, |p t (w (.inl k)) (z (.inl j))|
        have hSingle : |p t (w (.inl i)) (z (.inl j))| ≤
            ∑ k : Fin nx, |p t (w (.inl k)) (z (.inl j))| :=
          Finset.single_le_sum (f := fun k : Fin nx => |p t (w (.inl k)) (z (.inl j))|)
            (fun k _ => abs_nonneg _) (Finset.mem_univ i)
        exact hSingle.trans (le_add_of_nonneg_left hCn)
      | inr j => exact hB i j _ (hZ (.inr j))
    | inr i =>
      cases j with
      | inl j =>
        exact (hCD₁ i _ (hZ (.inl j))).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => abs_nonneg _))
      | inr j => exact hCD₂ i _ (hZ (.inr j))
  let D₀ := determinantEnvelope (Fintype.card ι) 1
  have hD₀ : 0 ≤ D₀ := determinantEnvelope_nonneg zero_le_one
  have hEst {D : ℝ} (hD : 0 ≤ D)
      (hDet : ∀ z ∈ blockTerminalBox nx ny KX KY,
        |(divideColumns (M z) (fun j => v j (z j))).det| ≤ D) :
      ‖U‖ ≤ F * D * R ^ Fintype.card ι :=
    norm_integral_weighted_det_le_of_column_envelopes ν μ hμp v hv hvi hvR M f hF hD hf
      (ha.mono fun z hz => hDet z hz)
  have hScale : scale = F * D₀ * R ^ Fintype.card ι := by
    simp only [scale,productBlockEnvelope,D₀,R,Fintype.card_sum,Fintype.card_fin]
  refine ⟨hScale ▸ hEst hD₀ (fun z hz => abs_det_divideColumns_le (M z) _ (fun j => hv j _) (hEntry z hz)),
    ?_,?_⟩
  · intro i δ hδ hs
    have h := hEst (mul_nonneg hδ.le hD₀) (fun z hz =>
      abs_det_divideColumns_le_of_small_row (M z) _ i (fun j => hv j _) (hEntry z hz) hδ (hs z hz))
    rwa [hScale,show δ * (F * D₀ * R ^ Fintype.card ι) = F * (δ * D₀) * R ^ Fintype.card ι by ring]
  · intro i k hik δ hδ hs
    have h := hEst (mul_nonneg hδ.le hD₀) (fun z hz =>
      abs_det_divideColumns_le_of_close_rows (M z) _ hik (fun j => hv j _) (hEntry z hz) hδ (hs z hz))
    rwa [hScale,show δ * (F * D₀ * R ^ Fintype.card ι) = F * (δ * D₀) * R ^ Fintype.card ι by ring]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
