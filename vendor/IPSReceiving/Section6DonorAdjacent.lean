import Section6DonorPrimal
import Section6DonorScalarBasis
import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelProposition31Source

/-! Literal source-row data for the nonregular specialization of the
multilevel theorem used in arXiv:2210.12450v2, Section 6.5. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal BigOperators ProbabilityTheory

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section Bottom

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {I : Interval} {C : Coefficients} {L : ℕ} {c : ℝ}
  {E : ScalarInteriorExhaustion I.carrier c}

                                                                    
                                                                     
theorem section6ActualIPSBottomSource_of_standing
    (h : Standing I C L) (j : Fin L)
    (F : LifetimeScalarKernelFamily (C.atLevel L (j.val+1)).a (C.atLevel L (j.val+1)).b
      E hB ℱ hBa hind)
    (hNull : ∀ A : Set Ω, P A = 0 → MeasurableSet[ℱ 0] A)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) (z : GTInteriorRow I.carrier 0) :
    GTPhysicalBottomSource B hB ℱ hBa hind
      (scalarRegularOfPositive I (C.atLevel L (j.val+1)) h.1)
      hNull z (section6ActualIPSDoobTransitions h j F hNull hc hk 0) := by
  obtain ⟨v, hv, hF⟩ := ipsEdge_fellerSigma_of_standing h hc hk
  exact .nonregular F hc hk hv (hF j).1 (hF j).2
    (fun s t _ => section6ActualIPSDoobTransitions_rankOne h j F hNull hc hk s t)

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {B' : ℝ≥0 → Ω' → ℝ} {hB' : IsBrownianReal B' Q} {ℱ' : Filtration ℝ≥0 mΩ'}
  {hBa' : StronglyAdapted ℱ' B'}
  {hind' : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B' t ω - B' s ω) inferInstance) (ℱ' s) Q}

/-- Use a scalar analytic family to specify the bottom transition and
construct the bottom diffusion on the already chosen array basis. -/
theorem section6ActualIPSBottomSource_on_basis
    (h : Standing I C L) (j : Fin L)
    (F : LifetimeScalarKernelFamily (C.atLevel L (j.val+1)).a (C.atLevel L (j.val+1)).b
      E hB ℱ hBa hind)
    (hNull : ∀ A : Set Ω, P A = 0 → MeasurableSet[ℱ 0] A)
    (hNull' : ∀ A : Set Ω', Q A = 0 → MeasurableSet[ℱ' 0] A)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (z : GTInteriorRow I.carrier 0) :
    GTPhysicalBottomSource B' hB' ℱ' hBa' hind'
      (scalarRegularOfPositive I (C.atLevel L (j.val+1)) h.1)
      hNull' z (section6ActualIPSDoobTransitions h j F hNull hc hk 0) := by
  let R := scalarRegularOfPositive I (C.atLevel L (j.val+1)) h.1
  obtain ⟨G⟩ := exists_lifetimeScalarKernelFamily_of_regular hB' ℱ' hBa' hind'
    (fun A _ hA => hNull' A hA) R hc E
  obtain ⟨v, hv, hF⟩ := ipsEdge_fellerSigma_of_standing h hc hk
  refine .nonregular G hc hk hv (hF j).1 (hF j).2 (fun s t _ => ?_)
  rw [section6ActualIPSDoobTransitions_rankOne h j F hNull hc hk s t,
    section6ScalarInteriorTransition_eq_across_bases F R hNull hNull' hc G]

end Bottom

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {I : Set ℝ} {C : ℕ → MultilevelUpperCoefficients}
  {K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n)}
  {link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n)}
  {n : ℕ} (R : GTSourceRowRegularity I (C n))
  (E : ScalarInteriorExhaustion I R.c)
  (U : LifetimeScalarKernelFamily R.a (C n).b E hB ℱ hBa hind)
  (F : LifetimeScalarKernelFamily R.a (fun z => deriv R.a z + (C n).b z) E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily R.a (fun z => deriv R.a z - (C n).b z) E hB ℱ hBa hind)
  (hNull : ∀ A : Set Ω, P A = 0 → MeasurableSet[ℱ 0] A)

local notation "g" => section6VandermondeWeight R.a (C n).b R.c R.k

/-- Prepare the literal adjacent inputs to the multilevel theorem from the
actual IPS Vandermonde transitions. The kernel compatibilities below use the
primal weight on both levels and the checked identities convert them to the
different weights required by the source. -/
def section6NonregularSourceData
    (hL : (C n).eL = none) (hU : (C n).eU = none)
    (hb : ContDiffOn ℝ 1 (C n).b I)
    (β : ℝ) (hβ : ∀ z ∈ I, deriv (C n).b z = β)
    (dualL : ℝ≥0) (hDual : LipschitzOnWith dualL (fun z => deriv R.a z - (C n).b z) I)
    (rate : ℝ)
    (hLower : ∀ s t, s ≤ t → (K n).kernel s t =
      actualFellerKMDoobKernel F R.regular.edgeShift hNull R.c_mem R.k_pos (t-s)
        (fellerDoobEigenvalue rate (t-s)) section6PrimalWeight)
    (hUpper : ∀ s t, s ≤ t → (K (n+1)).kernel s t =
      actualFellerKMDoobKernel U R.regular hNull R.c_mem R.k_pos (t-s)
        (fellerDoobEigenvalue (rate + ((n+1 : ℕ) : ℝ) * β) (t-s)) section6PrimalWeight)
    (hLink : link n = gtLowerLink R.regular R.c R.k g) :
    GTNonregularSourceData B hB ℱ hBa hind C K link n R where
  left_inaccessible := hL
  right_inaccessible := hU
  charts := E
  primal := U
  dual := G
  null_complete := hNull
  dualL := dualL
  dual_drift_lipschitz := hDual
  rate := rate + ((n+1 : ℕ) : ℝ) * β
  lower_weight := g
  lower_weight_measurable := measurable_section6VandermondeWeight R.regular R.c_mem
  lower_weight_pos_fin y := by
    have hprod : 0 < ∏ i : Fin (n+1), scalarScaleDensity R.a (C n).b R.c R.k (y.val i) :=
      Finset.prod_pos fun i _ => scalarScaleDensity_pos _ _ _ R.k_pos (y.val i)
    exact ⟨ENNReal.ofReal_pos.mpr
      (div_pos (InterlacingDiffusions.vandermonde_pos y.property.1) hprod), ENNReal.ofReal_lt_top⟩
  lower_eigen t y := by
    have h := (K n).markov 0 t
    rw [hLower 0 t bot_le, tsub_zero] at h
    let : IsMarkovKernel (actualFellerKMDoobKernel F R.regular.edgeShift hNull R.c_mem R.k_pos
      t (fellerDoobEigenvalue rate t)
      (fun y : GTInteriorRow I n => ENNReal.ofReal (InterlacingDiffusions.vandermonde y.val))) := h
    exact section6DualEigenIntegral F G R.regular hNull R.c_mem R.k_pos hb hβ t rate y
  upper_normalizer_pos_fin x := by
    rw [section6VandermondeFibreNormalizer R.regular R.c_mem R.k_pos x]
    exact ⟨ENNReal.ofReal_pos.mpr
      (div_pos (InterlacingDiffusions.vandermonde_pos x.property.1) (by positivity)),
      ENNReal.ofReal_lt_top⟩
  lower_kernel s t hst := by
    rw [hLower s t hst]
    exact (section6ActualDualDoobKernel_eq F G R.regular hNull R.c_mem R.k_pos hb hβ (t-s) rate).symm
  upper_kernel s t hst := by
    rw [hUpper s t hst, section6ActualUpperDoobKernel_eq U R.regular hNull R.c_mem R.k_pos]
  lower_link := hLink

end ExactSolIPS.Reuse
