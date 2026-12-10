import Section6DonorGibbs
import ExactSolIPS.DoobTilt
import LabelledChainConsumer
import ActualEdgeAdjacentConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarDensity
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob

/-! The lower chamber in the multilevel construction of Section 6.5.
The Siegmund-dual precision matters here: its forward density is proportional
to the drift-shifted primal density through the product of upper scale factors. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal BigOperators ProbabilityTheory

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

                                                                                
theorem section6Vandermonde_eq {n : ℕ} (x : Fin n → ℝ) :
    InterlacingDiffusions.vandermonde x = ExactSolIPS.vandermonde x :=
  private_vandermonde_eq x

/-- The lower row's drift is exactly the upper drift plus the diffusion derivative. -/
theorem section6LevelDrift_eq (C : Coefficients) (N m : ℕ) :
    (C.atLevel N (m+1)).b = fun z => deriv (C.atLevel N (m+2)).a z + (C.atLevel N (m+2)).b z :=
  C.adjacent_drift_deriv_a N (m+1)

/-- The rate of the dual lower weight equals the Vandermonde rate of
the adjacent upper row. This is the cancellation of the discount in (54). -/
theorem section6LevelRate_eq (C : Coefficients) (N m : ℕ) :
    vandermondeEigenvalue (C.atLevel N (m+1)) (m+1) +
        ((m+1 : ℕ) : ℝ) * (C.atLevel N (m+2)).b₁ =
      vandermondeEigenvalue (C.atLevel N (m+2)) (m+2) := by
  simp only [vandermondeEigenvalue, Coefficients.atLevel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

section KMDoob

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ A : Set Ω, P A = 0 → MeasurableSet[ℱ 0] A)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

theorem section6ActualFellerKMDoobKernel_map {n : ℕ} {t : ℝ≥0} (ht : 0 < t) (rate : ℝ)
    (w : (Fin n → ℝ) → ℝ≥0∞) (hw : Measurable w)
    (x : interiorStrictChamber I n) :
    Measure.map Subtype.val
        (actualFellerKMDoobKernel F R hNull hc hk t (fellerDoobEigenvalue rate t)
          (w ∘ Subtype.val) x) =
      (volume.restrict (interiorStrictChamber I n)).withDensity (fun y =>
        ENNReal.ofReal (determinantKernel (actualLifetimeRegularDensity F R hNull hc hk t) x.val y) *
          (ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) * w y / w x.val)) := by
  obtain ⟨hDet, hMap⟩ := actualFellerKMKernel_map_physicalDensity F R hNull hc hk ht x
  rw [actualFellerKMDoobKernel_apply _ _ _ _ _ _ _ _ (hw.comp measurable_subtype_coe)]
  let w' (y : Fin n → ℝ) := ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) * w y / w x.val
  have hw' : Measurable w' := (hw.const_mul _).div_const _
  change Measure.map Subtype.val
    ((actualFellerKMKernel F R hNull hc hk t x).withDensity (w' ∘ Subtype.val)) = _
  rw [map_withDensity_observable _ _ _ measurable_subtype_coe hw', hMap,
    ← withDensity_mul _ hDet hw']
  rfl

theorem section6ActualFellerKMDoobKernel_zero {n : ℕ} (rate : ℝ)
    (h : interiorStrictChamber I n → ℝ≥0∞) (hh : Measurable h)
    (hposfin : ∀ x, 0 < h x ∧ h x < ∞) :
    actualFellerKMDoobKernel F R hNull hc hk 0 (fellerDoobEigenvalue rate 0) h = Kernel.id := by
  ext x : 1
  rw [actualFellerKMDoobKernel_apply F R hNull hc hk _ _ h hh x,
    actualFellerKMKernel_zero, Kernel.id_apply, dirac_withDensity]
  simp [ENNReal.div_self (hposfin x).1.ne' (hposfin x).2.ne]

/-- Unit mass of the Doob transition recovers the exact eigenintegral
required by the source adjacent-kernel construction. -/
theorem section6EigenIntegral_of_isMarkov {n : ℕ} (t : ℝ≥0) (rate : ℝ)
    (h : interiorStrictChamber I n → ℝ≥0∞) (hh : Measurable h)
    (hposfin : ∀ x, 0 < h x ∧ h x < ∞)
    [IsMarkovKernel (actualFellerKMDoobKernel F R hNull hc hk t (fellerDoobEigenvalue rate t) h)]
    (x : interiorStrictChamber I n) :
    (∫⁻ y, h y ∂actualFellerKMKernel F R hNull hc hk t x) =
      fellerDoobEigenvalue rate t * h x := by
  let K := actualFellerKMKernel (n := n) F R hNull hc hk t
  let := actualFellerKMKernel_isFinite (n := n) F R hNull hc hk t
  let η := fellerDoobEigenvalue rate t
  have h1 : (weightedKernel K η⁻¹ h h x) univ = 1 := by
    change (actualFellerKMDoobKernel F R hNull hc hk t η h x) univ = 1
    exact measure_univ
  rw [weightedKernel_apply_univ _ _ hh hh] at h1
  have h2 := congrArg (fun r : ℝ≥0∞ => r * h x) h1
  rw [ENNReal.div_mul_cancel (hposfin x).1.ne' (hposfin x).2.ne, one_mul] at h2
  have h3 := congrArg (fun r : ℝ≥0∞ => η * r) h2
  have hη := fellerDoobEigenvalue_pos_finite rate t
  change η * (η⁻¹ * ∫⁻ y, h y ∂K x) = η * h x at h3
  rw [← mul_assoc, ENNReal.mul_inv_cancel hη.1.ne' hη.2.ne, one_mul] at h3
  exact h3

end KMDoob

section Scalar

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a (fun z => deriv a z + b z) E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ A : Set Ω, P A = 0 → MeasurableSet[ℱ 0] A)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R.edgeShift hNull hc hk
local notation "q" => actualLifetimeRegularDensity G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "s" => scalarScaleDensity a b c k

/-- The forward actual dual density, with the correct scale quotient. -/
theorem section6DualDensity_eq
    (hb : ContDiffOn ℝ 1 b I) {β : ℝ} (hβ : ∀ z ∈ I, deriv b z = β)
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    q t x.val y.val = Real.exp (β * (t : ℝ)) * s y.val / s x.val * p t x.val y.val := by
  have hT := F.actualLifetimeRegularDensity_edge_conjugacy G R hNull hc hb hk hβ x y ht
  have hq : q t y.val x.val = Real.exp (β * (t : ℝ)) * p t x.val y.val := by
    rw [hT, ← mul_assoc, ← Real.exp_add]
    simp [neg_mul]
  have hSym := actual_dual_density_source_speed_symmetry G R hNull hc hk ht x y
  rw [hq] at hSym
  apply (mul_right_cancel₀ (scalarScaleDensity_pos a b c hk x.val).ne')
  calc
    q t x.val y.val * s x.val = (Real.exp (β * (t : ℝ)) * p t x.val y.val) * s y.val := hSym
    _ = Real.exp (β * (t : ℝ)) * s y.val / s x.val * p t x.val y.val * s x.val := by
      field_simp [(scalarScaleDensity_pos a b c hk x.val).ne']

/-- Multiplying the rows and columns factors the forward scale quotient
out of the actual Karlin–McGregor determinant. -/
theorem section6DualDeterminant_eq {n : ℕ}
    (hb : ContDiffOn ℝ 1 b I) {β : ℝ} (hβ : ∀ z ∈ I, deriv b z = β)
    {t : ℝ≥0} (ht : 0 < t) (x y : interiorStrictChamber I n) :
    determinantKernel (q t) x.val y.val =
      (Real.exp ((n : ℝ) * β * (t : ℝ)) * (∏ i, s (y.val i)) / (∏ i, s (x.val i))) *
        determinantKernel (p t) x.val y.val := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => p t (x.val i) (y.val j)
  let v (j : Fin n) := s (y.val j)
  let u (i : Fin n) := Real.exp (β * (t : ℝ)) / s (x.val i)
  have hEnt : Matrix.of (fun (i j : Fin n) => q t (x.val i) (y.val j)) =
      Matrix.of (fun i j => u i * (Matrix.of (fun i j => v j * A i j)) i j) := by
    ext i j
    have he := section6DualDensity_eq F G R hNull hc hk hb hβ ht
      ⟨x.val i, x.property.2 i⟩ ⟨y.val j, y.property.2 j⟩
    change q t (x.val i) (y.val j) = u i * (v j * A i j)
    rw [he]
    simp only [u, v, A, Matrix.of_apply, div_eq_mul_inv]
    ring
  change (Matrix.of (fun (i j : Fin n) => q t (x.val i) (y.val j))).det = _ * A.det
  rw [hEnt, Matrix.det_mul_column, Matrix.det_mul_row, ← mul_assoc]
  congr 1
  simp only [u, v, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_nat_mul, mul_assoc, div_mul_eq_mul_div]

theorem section6OfReal_discounted_ratio (rate : ℝ) (t : ℝ≥0) (u : ℝ) {v : ℝ} (hv : 0 < v) :
    ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) * ENNReal.ofReal u / ENNReal.ofReal v =
      ENNReal.ofReal (Real.exp (-rate * (t : ℝ)) * u / v) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_div_of_pos hv]

/-- The lower Vandermonde eigenfunction for the drift-shifted primal row
has the same normalized Doob transition as the exact dual eigenfunction. -/
theorem section6ActualDualDoobKernel_eq {n : ℕ}
    (hb : ContDiffOn ℝ 1 b I) {β : ℝ} (hβ : ∀ z ∈ I, deriv b z = β)
    (t : ℝ≥0) (rate : ℝ) :
    actualFellerKMDoobKernel G R.dual hNull hc (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
      t (fellerDoobEigenvalue (rate + (n : ℝ) * β) t) (section6VandermondeWeight a b c k) =
    actualFellerKMDoobKernel F R.edgeShift hNull hc hk t (fellerDoobEigenvalue rate t)
      (fun y : interiorStrictChamber I n => ENNReal.ofReal (InterlacingDiffusions.vandermonde y.val)) := by
  let Δ (y : Fin n → ℝ) := InterlacingDiffusions.vandermonde y
  let d (y : Fin n → ℝ) := ENNReal.ofReal (Δ y)
  have hΔ : Measurable d :=
    ENNReal.measurable_ofReal.comp InterlacingDiffusions.continuous_vandermonde.measurable
  have hΔ_pos {y : Fin n → ℝ} (hy : y ∈ interiorStrictChamber I n) : 0 < Δ y :=
    InterlacingDiffusions.vandermonde_pos hy.1
  have hScale (y : Fin n → ℝ) : 0 < ∏ i, s (y i) :=
    Finset.prod_pos (fun i _ => scalarScaleDensity_pos a b c hk (y i))
  have hw := measurable_section6VandermondeWeight (n := n) R hc (k := k)
  let kd := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  change actualFellerKMDoobKernel G R.dual hNull hc kd
    t (fellerDoobEigenvalue (rate + (n : ℝ) * β) t) (section6VandermondeWeight a b c k) =
      actualFellerKMDoobKernel F R.edgeShift hNull hc hk t (fellerDoobEigenvalue rate t)
        (d ∘ Subtype.val)
  by_cases ht : 0 < t
  · let hv := MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber R.isOpen n).measurableSet
    obtain ⟨w, hwM, hwEq⟩ := hv.exists_measurable_extend hw (fun _ => ⟨0⟩)
    ext x : 1
    apply hv.map_injective
    rw [← hwEq, section6ActualFellerKMDoobKernel_map G R.dual hNull hc kd ht _ w hwM,
      section6ActualFellerKMDoobKernel_map F R.edgeShift hNull hc hk ht _ d hΔ]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen n).measurableSet] with y hy
    let Y : interiorStrictChamber I n := ⟨y, hy⟩
    have hWy : w y = ENNReal.ofReal (Δ y / ∏ i, s (y i)) := congrFun hwEq Y
    have hWx : w x.val = ENNReal.ofReal (Δ x.val / ∏ i, s (x.val i)) := congrFun hwEq x
    change ENNReal.ofReal (determinantKernel (q t) x.val y) *
      (ENNReal.ofReal (Real.exp (-(rate + (n : ℝ) * β) * (t : ℝ))) * w y / w x.val) =
      ENNReal.ofReal (determinantKernel (p t) x.val y) *
        (ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) * ENNReal.ofReal (Δ y) /
          ENNReal.ofReal (Δ x.val))
    rw [hWy, hWx, section6OfReal_discounted_ratio _ _ _ (div_pos (hΔ_pos x.property) (hScale x.val)),
      section6OfReal_discounted_ratio _ _ _ (hΔ_pos x.property),
      section6DualDeterminant_eq F G R hNull hc hk hb hβ ht x Y,
      ENNReal.ofReal_mul (div_nonneg (mul_nonneg (Real.exp_pos _).le (hScale y).le) (hScale x.val).le)]
    rw [mul_assoc, mul_left_comm]
    congr 1
    rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (Real.exp_pos _).le (hScale y).le) (hScale x.val).le)]
    congr 1
    rw [show -(rate + (n : ℝ) * β) * (t : ℝ) =
      -(n : ℝ) * β * (t : ℝ) + -rate * (t : ℝ) by ring, Real.exp_add]
    have he := Real.exp_neg ((n : ℝ) * β * (t : ℝ))
    rw [show -(n : ℝ) * β * (t : ℝ) = -((n : ℝ) * β * (t : ℝ)) by ring, he]
    field_simp [(Real.exp_pos ((n : ℝ) * β * (t : ℝ))).ne', (hScale y).ne',
      (hScale x.val).ne', (hΔ_pos x.property).ne']
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
    subst t
    rw [section6ActualFellerKMDoobKernel_zero G R.dual hNull hc kd _ _ hw,
      section6ActualFellerKMDoobKernel_zero F R.edgeShift hNull hc hk _ (d ∘ Subtype.val)
        (hΔ.comp measurable_subtype_coe)]
    · intro x
      exact ⟨ENNReal.ofReal_pos.mpr (hΔ_pos x.property), ENNReal.ofReal_lt_top⟩
    · intro x
      exact ⟨ENNReal.ofReal_pos.mpr (div_pos (hΔ_pos x.property) (hScale x.val)),
        ENNReal.ofReal_lt_top⟩

/-- The actual dual eigenintegral is inherited from the normalized
drift-shifted primal transition, with the rate shift from the determinant. -/
theorem section6DualEigenIntegral {n : ℕ}
    (hb : ContDiffOn ℝ 1 b I) {β : ℝ} (hβ : ∀ z ∈ I, deriv b z = β)
    (t : ℝ≥0) (rate : ℝ)
    [IsMarkovKernel (actualFellerKMDoobKernel F R.edgeShift hNull hc hk t (fellerDoobEigenvalue rate t)
      (fun y : interiorStrictChamber I n => ENNReal.ofReal (InterlacingDiffusions.vandermonde y.val)))]
    (x : interiorStrictChamber I n) :
    let kd := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
    let w : interiorStrictChamber I n → ℝ≥0∞ := section6VandermondeWeight a b c k
    (∫⁻ y, w y ∂actualFellerKMKernel G R.dual hNull hc kd t x) =
      fellerDoobEigenvalue (rate + (n : ℝ) * β) t * w x := by
  let kd := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  let w : interiorStrictChamber I n → ℝ≥0∞ := section6VandermondeWeight a b c k
  have hw : Measurable w := measurable_section6VandermondeWeight R hc
  have hpos (y : interiorStrictChamber I n) : 0 < w y ∧ w y < ∞ := by
    have hScale : 0 < ∏ i : Fin n, s (y.val i) :=
      Finset.prod_pos (fun i _ => scalarScaleDensity_pos a b c hk (y.val i))
    exact ⟨ENNReal.ofReal_pos.mpr (div_pos (InterlacingDiffusions.vandermonde_pos y.property.1) hScale),
      ENNReal.ofReal_lt_top⟩
  let : IsMarkovKernel
      (actualFellerKMDoobKernel G R.dual hNull hc kd t (fellerDoobEigenvalue (rate + (n : ℝ) * β) t) w) := by
    rw [section6ActualDualDoobKernel_eq F G R hNull hc hk hb hβ t rate]
    infer_instance
  exact section6EigenIntegral_of_isMarkov G R.dual hNull hc kd t _ w hw hpos x

end Scalar

end ExactSolIPS.Reuse
