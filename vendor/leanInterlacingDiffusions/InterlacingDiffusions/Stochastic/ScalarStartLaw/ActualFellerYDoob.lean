module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerTypedYProjection
public import InterlacingDiffusions.Kernel.ProjectedDoob

/-! Actual Y-only Doob weighting of the strict dual and the two-level
kernels. The finite-positive Y weight and its all-time eigenrelation are
explicit assumptions. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

set_option quotPrecheck false
local notation "kd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "Khat" => actualFellerKMKernel G R.dual hNull hc kd

/-- The eigenvalue factor `exp(λt)` appearing in the source. -/
def fellerDoobEigenvalue (rate : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (rate*(t:ℝ)))

theorem fellerDoobEigenvalue_pos_finite (rate : ℝ) (t : ℝ≥0) :
    0 < fellerDoobEigenvalue rate t ∧ fellerDoobEigenvalue rate t < ∞ :=
  ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _),ENNReal.ofReal_lt_top⟩

@[simp] theorem fellerDoobEigenvalue_zero (rate : ℝ) : fellerDoobEigenvalue rate 0 = 1 := by
  simp [fellerDoobEigenvalue]

theorem fellerDoobEigenvalue_add (rate : ℝ) (s t : ℝ≥0) :
    fellerDoobEigenvalue rate (s+t) = fellerDoobEigenvalue rate t*fellerDoobEigenvalue rate s := by
  simp only [fellerDoobEigenvalue,NNReal.coe_add,mul_add,Real.exp_add]
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le,mul_comm]

theorem fellerDoobEigenvalue_inv (rate : ℝ) (t : ℝ≥0) :
    (fellerDoobEigenvalue rate t)⁻¹ = ENNReal.ofReal (Real.exp (-rate*(t:ℝ))) := by
  rw [fellerDoobEigenvalue,← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),← Real.exp_neg,neg_mul]

/-- Doob transform of an actual interior Karlin–McGregor kernel. -/
def actualFellerKMDoobKernel {n : ℕ} (t : ℝ≥0) (η : ℝ≥0∞)
    (h : interiorStrictChamber I n → ℝ≥0∞) :
    Kernel (interiorStrictChamber I n) (interiorStrictChamber I n) :=
  haveI := actualFellerKMKernel_isFinite (n := n) F R hNull hc hk t
  hTransform (actualFellerKMKernel F R hNull hc hk t) η h

theorem actualFellerKMDoobKernel_apply {n : ℕ} (t : ℝ≥0) (rate : ℝ)
    (h : interiorStrictChamber I n → ℝ≥0∞) (hh : Measurable h) (y : interiorStrictChamber I n) :
    actualFellerKMDoobKernel F R hNull hc hk t (fellerDoobEigenvalue rate t) h y =
      (actualFellerKMKernel F R hNull hc hk t y).withDensity
        (fun y' => ENNReal.ofReal (Real.exp (-rate*(t:ℝ))) * h y' / h y) := by
  let _ := actualFellerKMKernel_isFinite (n := n) F R hNull hc hk t
  simp only [actualFellerKMDoobKernel,hTransform,weightedKernel,fellerDoobEigenvalue_inv]
  exact Kernel.withDensity_apply (actualFellerKMKernel F R hNull hc hk t)
    (measurable_weight hh hh _) y

/-- The actual Karlin–McGregor Doob kernels form a Markov semigroup
when the strictly positive finite eigenfunction is given for all times. -/
theorem actualFellerKMDoobKernel_semigroup {n : ℕ}
    (η : ℝ≥0 → ℝ≥0∞) (h : interiorStrictChamber I n → ℝ≥0∞)
    (hh : Measurable h) (hposfin : ∀ y, 0 < h y ∧ h y < ∞)
    (hη : ∀ t, 0 < η t ∧ η t < ∞) (hη₀ : η 0 = 1) (hηadd : ∀ s t, η (s+t) = η t*η s)
    (heigen : ∀ t y, ∫⁻ y', h y' ∂actualFellerKMKernel F R hNull hc hk t y = η t*h y) :
    actualFellerKMDoobKernel F R hNull hc hk 0 (η 0) h = Kernel.id ∧
      (∀ t, IsMarkovKernel (actualFellerKMDoobKernel F R hNull hc hk t (η t) h)) ∧
      ∀ s t, actualFellerKMDoobKernel F R hNull hc hk (s+t) (η (s+t)) h =
        actualFellerKMDoobKernel F R hNull hc hk t (η t) h ∘ₖ
          actualFellerKMDoobKernel F R hNull hc hk s (η s) h := by
  let _ (t : ℝ≥0) : IsFiniteKernel (actualFellerKMKernel (n := n) F R hNull hc hk t) :=
    actualFellerKMKernel_isFinite F R hNull hc hk t
  exact hTransform_semigroup (actualFellerKMKernel F R hNull hc hk) η hh hposfin hη hη₀ hηadd
    (actualFellerKMKernel_zero F R hNull hc hk) (actualFellerKMKernel_add F R hNull hc hk) heigen

section Unequal
variable {n : ℕ}
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin n → ℝ) | unequalInterlaces z.1 z.2}
local notation "S" => interlacingLiveSet weak I I
local notation "Ψ" => liveYProjectionKernel weak I I
local notation "Q" => actualUnequalFellerBlockKernel (n := n) F G R hNull hc hk

/-- Weight the actual unequal block transition using only its initial
and terminal Y coordinates. -/
def actualUnequalFellerYDoobKernel {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerSigma a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    (t : ℝ≥0) (η : ℝ≥0∞) (h : interiorStrictChamber I n → ℝ≥0∞) :
    Kernel S S :=
  haveI := actualUnequalFellerBlockKernel_isFinite (n := n) F G R hNull hc hk hv hl hu t
  hTransform (Q t) η (h ∘ liveYProjection)

/-- The actual row has the source factor `exp(-λt) h(y')/h(y)`. -/
theorem actualUnequalFellerYDoobKernel_apply {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerSigma a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    (t : ℝ≥0) (rate : ℝ) (h : interiorStrictChamber I n → ℝ≥0∞)
    (hh : Measurable h) (z : S) :
    actualUnequalFellerYDoobKernel F G R hNull hc hk hv hl hu t (fellerDoobEigenvalue rate t) h z =
      (Q t z).withDensity (fun z' =>
        ENNReal.ofReal (Real.exp (-rate*(t:ℝ))) * h (liveYProjection z') / h (liveYProjection z)) := by
  let _ := actualUnequalFellerBlockKernel_isFinite (n := n) F G R hNull hc hk hv hl hu t
  simp only [actualUnequalFellerYDoobKernel,hTransform,weightedKernel,fellerDoobEigenvalue_inv]
  exact Kernel.withDensity_apply (Q t)
    (measurable_weight (hh.comp measurable_liveYProjection) (hh.comp measurable_liveYProjection) _) z

/-- The actual Y-only unequal block transform is Markov and projects to
the actual dual Doob kernel at all times. -/
theorem actualUnequalFellerYDoobKernel_properties {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerSigma a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    (η : ℝ≥0 → ℝ≥0∞) (h : interiorStrictChamber I n → ℝ≥0∞)
    (hh : Measurable h) (hposfin : ∀ y, 0 < h y ∧ h y < ∞)
    (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (heigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = η t*h y) :
    ∀ t, IsMarkovKernel (actualUnequalFellerYDoobKernel F G R hNull hc hk hv hl hu t (η t) h) ∧
      IsMarkovKernel (actualFellerKMDoobKernel G R.dual hNull hc kd t (η t) h) ∧
      Ψ ∘ₖ actualUnequalFellerYDoobKernel F G R hNull hc hk hv hl hu t (η t) h =
        actualFellerKMDoobKernel G R.dual hNull hc kd t (η t) h ∘ₖ Ψ := by
  intro t
  let _ := actualUnequalFellerBlockKernel_isFinite (n := n) F G R hNull hc hk hv hl hu t
  let _ := actualFellerKMKernel_isFinite (n := n) G R.dual hNull hc kd t
  exact projected_hTransform measurable_liveYProjection (Q t) (Khat t)
    (actualUnequalFellerBlockKernel_project_y F G R hNull hc hk hv hl hu t) hh hposfin
    (hη t) (heigen t)


/-- The Y-only transform preserves the Chapman–Kolmogorov identity of
the actual block kernel. -/
theorem actualUnequalFellerYDoobKernel_semigroup {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerSigma a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    (η : ℝ≥0 → ℝ≥0∞) (h : interiorStrictChamber I n → ℝ≥0∞)
    (hh : Measurable h) (hposfin : ∀ y, 0 < h y ∧ h y < ∞)
    (hη : ∀ t, 0 < η t ∧ η t < ∞) (hη₀ : η 0 = 1) (hηadd : ∀ s t, η (s+t) = η t*η s)
    (heigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = η t*h y)
    (hAdd : ∀ s t, Q (s+t) = Q t ∘ₖ Q s) :
    let Qh (t : ℝ≥0) := actualUnequalFellerYDoobKernel F G R hNull hc hk hv hl hu t (η t) h
    Qh 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Qh t)) ∧
      ∀ s t, Qh (s+t) = Qh t ∘ₖ Qh s := by
  let _ (t : ℝ≥0) : IsFiniteKernel (Q t) :=
    actualUnequalFellerBlockKernel_isFinite F G R hNull hc hk hv hl hu t
  have hZero : Q 0 = Kernel.id := by
    unfold actualUnequalFellerBlockKernel
    apply actualFellerBlockKernel_zero
  exact hTransform_semigroup Q η (hh.comp measurable_liveYProjection)
    (fun z => hposfin (liveYProjection z)) hη hη₀ hηadd hZero hAdd (fun t =>
      eigen_comp_projection measurable_liveYProjection (Q t) (Khat t)
        (actualUnequalFellerBlockKernel_project_y F G R hNull hc hk hv hl hu t) hh (heigen t))

end Unequal

section Equal
variable {n : ℕ}
local notation "weak" => {z : (Fin (n) → ℝ) × (Fin n → ℝ) | equalInterlaces z.1 z.2}
local notation "S" => interlacingLiveSet weak I I
local notation "Ψ" => liveYProjectionKernel weak I I
local notation "Q" => actualEqualFellerBlockKernel (n := n) F G R hNull hc hk

/-- Weight the actual equal block transition using only its initial
and terminal Y coordinates. -/
def actualEqualFellerYDoobKernel {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerN a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    (t : ℝ≥0) (η : ℝ≥0∞) (h : interiorStrictChamber I n → ℝ≥0∞) :
    Kernel S S :=
  haveI := actualEqualFellerBlockKernel_isFinite (n := n) F G R hNull hc hk hv hl hu t
  hTransform (Q t) η (h ∘ liveYProjection)

/-- The actual row has the source factor `exp(-λt) h(y')/h(y)`. -/
theorem actualEqualFellerYDoobKernel_apply {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerN a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    (t : ℝ≥0) (rate : ℝ) (h : interiorStrictChamber I n → ℝ≥0∞)
    (hh : Measurable h) (z : S) :
    actualEqualFellerYDoobKernel F G R hNull hc hk hv hl hu t (fellerDoobEigenvalue rate t) h z =
      (Q t z).withDensity (fun z' =>
        ENNReal.ofReal (Real.exp (-rate*(t:ℝ))) * h (liveYProjection z') / h (liveYProjection z)) := by
  let _ := actualEqualFellerBlockKernel_isFinite (n := n) F G R hNull hc hk hv hl hu t
  simp only [actualEqualFellerYDoobKernel,hTransform,weightedKernel,fellerDoobEigenvalue_inv]
  exact Kernel.withDensity_apply (Q t)
    (measurable_weight (hh.comp measurable_liveYProjection) (hh.comp measurable_liveYProjection) _) z

/-- The actual Y-only equal block transform is Markov and projects to
the actual dual Doob kernel at all times. -/
theorem actualEqualFellerYDoobKernel_properties {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerN a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    (η : ℝ≥0 → ℝ≥0∞) (h : interiorStrictChamber I n → ℝ≥0∞)
    (hh : Measurable h) (hposfin : ∀ y, 0 < h y ∧ h y < ∞)
    (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (heigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = η t*h y) :
    ∀ t, IsMarkovKernel (actualEqualFellerYDoobKernel F G R hNull hc hk hv hl hu t (η t) h) ∧
      IsMarkovKernel (actualFellerKMDoobKernel G R.dual hNull hc kd t (η t) h) ∧
      Ψ ∘ₖ actualEqualFellerYDoobKernel F G R hNull hc hk hv hl hu t (η t) h =
        actualFellerKMDoobKernel G R.dual hNull hc kd t (η t) h ∘ₖ Ψ := by
  intro t
  let _ := actualEqualFellerBlockKernel_isFinite (n := n) F G R hNull hc hk hv hl hu t
  let _ := actualFellerKMKernel_isFinite (n := n) G R.dual hNull hc kd t
  exact projected_hTransform measurable_liveYProjection (Q t) (Khat t)
    (actualEqualFellerBlockKernel_project_y F G R hNull hc hk hv hl hu t) hh hposfin
    (hη t) (heigen t)


/-- The Y-only transform preserves the Chapman–Kolmogorov identity of
the actual block kernel. -/
theorem actualEqualFellerYDoobKernel_semigroup {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerN a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤)
    (η : ℝ≥0 → ℝ≥0∞) (h : interiorStrictChamber I n → ℝ≥0∞)
    (hh : Measurable h) (hposfin : ∀ y, 0 < h y ∧ h y < ∞)
    (hη : ∀ t, 0 < η t ∧ η t < ∞) (hη₀ : η 0 = 1) (hηadd : ∀ s t, η (s+t) = η t*η s)
    (heigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = η t*h y)
    (hAdd : ∀ s t, Q (s+t) = Q t ∘ₖ Q s) :
    let Qh (t : ℝ≥0) := actualEqualFellerYDoobKernel F G R hNull hc hk hv hl hu t (η t) h
    Qh 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Qh t)) ∧
      ∀ s t, Qh (s+t) = Qh t ∘ₖ Qh s := by
  let _ (t : ℝ≥0) : IsFiniteKernel (Q t) :=
    actualEqualFellerBlockKernel_isFinite F G R hNull hc hk hv hl hu t
  have hZero : Q 0 = Kernel.id := by
    unfold actualEqualFellerBlockKernel
    apply actualFellerBlockKernel_zero
  exact hTransform_semigroup Q η (hh.comp measurable_liveYProjection)
    (fun z => hposfin (liveYProjection z)) hη hη₀ hηadd hZero hAdd (fun t =>
      eigen_comp_projection measurable_liveYProjection (Q t) (Khat t)
        (actualEqualFellerBlockKernel_project_y F G R hNull hc hk hv hl hu t) hh (heigen t))

end Equal

end InterlacingDiffusions.Stochastic.ScalarStartLaw
