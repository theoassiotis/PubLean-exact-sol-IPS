module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalNonregularSourceAdjacent
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCompatibleBarrierEndpoints
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceEndpointShape

/-! Literal nonregular source data for an adjacent step. The kernel
identification and continuous compatible lower law are consequences
of these scalar families and the normalized source equations. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open InterlacingDiffusions.Multilevel

/-- Actual scalar families on a common analytic Brownian basis for
a source row with two inaccessible sides. The lower eigenfunction
and upper normalizer remain explicitly positive and finite. -/
structure GTNonregularSourceData {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (B₀ : ℝ≥0 → Ω₀ → ℝ) (hB₀ : IsBrownianReal B₀ P₀) (ℱ₀ : Filtration ℝ≥0 m₀)
    (hBa₀ : StronglyAdapted ℱ₀ B₀)
    (hind₀ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀)
    {I : Set ℝ} (C : ℕ → MultilevelUpperCoefficients)
    (K : ∀ j, MarkovTransitionFamily (GTInteriorRow I j))
    (link : ∀ j, Kernel (GTInteriorRow I (j+1)) (GTInteriorRow I j))
    (n : ℕ) (R : GTSourceRowRegularity I (C n)) where
  left_inaccessible : (C n).eL = none
  right_inaccessible : (C n).eU = none
  charts : ScalarInteriorExhaustion I R.c
  primal : LifetimeScalarKernelFamily R.a (C n).b charts hB₀ ℱ₀ hBa₀ hind₀
  dual : LifetimeScalarKernelFamily R.a (fun r => deriv R.a r-(C n).b r) charts hB₀ ℱ₀ hBa₀ hind₀
  null_complete : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N
  dualL : ℝ≥0
  dual_drift_lipschitz : LipschitzOnWith dualL (fun r => deriv R.a r-(C n).b r) I
  rate : ℝ
  lower_weight : GTInteriorRow I n → ℝ≥0∞
  lower_weight_measurable : Measurable lower_weight
  lower_weight_pos_fin : ∀ y, 0 < lower_weight y ∧ lower_weight y < ∞
  lower_eigen : ∀ t y, ∫⁻ y', lower_weight y' ∂actualFellerKMKernel (n := n+1)
      dual R.regular.dual null_complete R.c_mem (one_div_pos.mpr (mul_pos (R.regular.positive R.c R.c_mem) R.k_pos))
      t y = fellerDoobEigenvalue rate t * lower_weight y
  upper_normalizer_pos_fin : ∀ x,
    0 < gtFibreNormalizer R.regular R.c R.k lower_weight x ∧
      gtFibreNormalizer R.regular R.c R.k lower_weight x < ∞
  lower_kernel : ∀ s t, s ≤ t → (K n).kernel s t =
    actualFellerKMDoobKernel (n := n+1) dual R.regular.dual null_complete R.c_mem
      (one_div_pos.mpr (mul_pos (R.regular.positive R.c R.c_mem) R.k_pos))
      (t-s) (fellerDoobEigenvalue rate (t-s)) lower_weight
  upper_kernel : ∀ s t, s ≤ t → (K (n+1)).kernel s t =
    actualFellerKMDoobKernel (n := n+2) primal R.regular null_complete R.c_mem R.k_pos
      (t-s) (fellerDoobEigenvalue rate (t-s)) (gtFibreNormalizer R.regular R.c R.k lower_weight)
  lower_link : link n = gtLowerLink R.regular R.c R.k lower_weight

namespace GTNonregularSourceData

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {I : Set ℝ} {C : ℕ → MultilevelUpperCoefficients}
  {K : ∀ j, MarkovTransitionFamily (GTInteriorRow I j)}
  {link : ∀ j, Kernel (GTInteriorRow I (j+1)) (GTInteriorRow I j)}
  {n : ℕ} {R : GTSourceRowRegularity I (C n)}
  (D : GTNonregularSourceData B₀ hB₀ ℱ₀ hBa₀ hind₀ C K link n R)

private theorem primal_lipschitz (R : GTSourceRowRegularity I (C n)) :
    LipschitzOnWith (C n).L (C n).b I :=
  (C n).drift_lipschitz.mono R.interior_subset

private theorem primal_noise_le (R : GTSourceRowRegularity I (C n)) :
    ∀ s ∈ I, ∀ t ∈ I, s ≠ t →
      (Real.sqrt (2*R.a s)-Real.sqrt (2*R.a t))^2 ≤ ((C n).K : ℝ)*(C n).ρ |s-t| := by
  intro s hs t ht hst
  simpa only [R.diffusion_eq] using (C n).noise_le s (R.interior_subset hs) t (R.interior_subset ht) hst

include D in
/-- The compatible continuous lower reference is obtained for any
upper initial probability using the literal normalized source link. -/
theorem compatibleBarrier (y₀ : GTInteriorRow I n)
    (ν : Measure (GTInteriorRow I (n+1))) [IsProbabilityMeasure ν] :
    Nonempty (GTCompatibleBarrierLaw y₀ (K n) (link n ∘ₘ ν)) :=
  nonempty_gtCompatibleBarrierLaw_nonregular D.primal D.dual R.regular D.null_complete R.c_mem R.k_pos
    D.rate D.lower_weight R.v_mem (R.lower_inaccessible D.left_inaccessible)
    (R.upper_inaccessible D.right_inaccessible)
    (C n).L D.dualL (C n).K (primal_lipschitz R) D.dual_drift_lipschitz (C n).modulus (primal_noise_le R)
    D.lower_weight_measurable D.lower_weight_pos_fin D.lower_eigen D.upper_normalizer_pos_fin
    y₀ ν (K n) D.lower_kernel (link n) D.lower_link

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}
  {B : ∀ j, Fin (j+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ j i, IsBrownianReal (B j i) μ}
  {hBa : ∀ j i, StronglyAdapted ℱ (B j i)}
  {hind : ∀ j i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B j i t ω-B j i s ω) inferInstance) (ℱ s) μ}
  [∀ j, IsMarkovKernel (link j)]

include D in
/-- The original array Brownian basis is independent of the choice
of analytic scalar basis used to define the literal kernels. -/
theorem adjacentIdentification (z : ∀ j, GTInteriorRow I j) (hI : IsOpen I)
    (ξ : ∀ j, Ω → GTInteriorRow I j) :
    GTSourceAdjacentIdentification (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z hI K link ξ C n :=
  gtSourceAdjacentIdentification_nonregular (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    D.primal D.dual R.regular D.null_complete R.c_mem R.k_pos D.rate D.lower_weight R.v_mem
    (R.lower_inaccessible D.left_inaccessible) (R.upper_inaccessible D.right_inaccessible)
    (C n).L D.dualL (C n).K (primal_lipschitz R) D.dual_drift_lipschitz (C n).modulus (primal_noise_le R)
    D.lower_weight_measurable D.lower_weight_pos_fin D.lower_eigen D.upper_normalizer_pos_fin z ξ K link C
    R.diffusion_eq rfl D.left_inaccessible D.right_inaccessible
    (R.domain_eq_of_no_walls D.left_inaccessible D.right_inaccessible).subset
    D.lower_kernel D.upper_kernel D.lower_link

include D in
/-- Discharge both nonregular adjacent inputs of the triangular source
induction from the scalar data and the actual ordered Gibbs initial law. -/
theorem adjacentIdentification_and_compatibleBarrier_of_gibbs
    (z : ∀ j, GTInteriorRow I j) (hI : IsOpen I)
    (ξ : ∀ j, Ω → GTInteriorRow I j) (hξ : ∀ j, Measurable (ξ j))
    (N : ℕ) (hn : n < N) (ν : Measure (GTInteriorRow I N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω,lowerRowsAt (fun i _ => ξ i) 0 N ω)) = ν ⊗ₘ lowerRowsLink link N) :
    GTSourceAdjacentIdentification (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z hI K link ξ C n ∧ Nonempty (GTCompatibleBarrierLaw (z n) (K n) (μ.map (ξ n))) := by
  refine ⟨D.adjacentIdentification (B := B) (hB := hB) (hBa := hBa) (hind := hind) z hI ξ,?_⟩
  let _ : IsProbabilityMeasure (μ.map (ξ (n+1))) :=
    (Measure.isProbabilityMeasure_map_iff ((hξ (n+1)).aemeasurable)).mpr inferInstance
  rw [gtInitialLowerLaw_of_gibbs ξ hξ link N ν hInit n hn]
  exact D.compatibleBarrier (z n) (μ.map (ξ (n+1)))

end GTNonregularSourceData

end InterlacingDiffusions.Stochastic.ScalarStartLaw
