import Section6DonorAdjacent
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeSourceData

/-! The Section 6.5 diffusions on the standing open interval have no
physical exterior contact. The two Feller tests are the standing tests
for the chosen row, and the noise modulus is the quadratic one. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal ProbabilityTheory

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

private theorem section6AffineDrift_lipschitz (C : Coefficients) :
    LipschitzWith ‖C.b₁‖₊ C.b := by
  have h := edgeSourceRankDrift_lipschitz (n := 0) C.a₁ C.a₂ C.b₀ C.b₁ 0
  have hb : edgeSourceRankDrift C.a₁ C.a₂ C.b₀ C.b₁ (0 : Fin 1) = C.b := by
    funext x
    simp [edgeSourceRankDrift_eq_affine, edgeSourceDriftSlope, edgeSourceDriftOffset, Coefficients.b]
  rw [hb] at h
  simpa [edgeSourceDriftSlope] using h

/-- The literal row coefficients on the physical open interval, with
both exterior regulator contacts absent. -/
def section6IPSUpperCoefficients (I : Interval) (D : Coefficients)
    (ρ : ℝ → ℝ) (hρ : InterlacingDiffusions.Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hNoise : ∀ x ∈ I.carrier, ∀ y ∈ I.carrier, x ≠ y →
      (Real.sqrt (2 * D.a x) - Real.sqrt (2 * D.a y))^2 ≤ (K : ℝ) * ρ |x-y|) :
    MultilevelUpperCoefficients where
  σ x := Real.sqrt (2 * D.a x)
  b := D.b
  domain := I.carrier
  eL := none
  eU := none
  ρ := ρ
  modulus := hρ
  K := K
  noise_le := hNoise
  L := ‖D.b₁‖₊
  drift_lipschitz := (section6AffineDrift_lipschitz D).lipschitzOnWith
  wall_order _ _ h _ := by cases h

/-- Both inaccessible endpoint tests for the chosen literal row follow
from Definition 1.1, with its original anchor normalization. -/
def section6IPSRowRegularity_of_standing
    {I : Interval} {C : Coefficients} {L : ℕ} (h : Standing I C L) (j : Fin L)
    (c k : ℝ) (hc : c ∈ I.carrier) (hk : 0 < k)
    (ρ : ℝ → ℝ) (hρ : InterlacingDiffusions.Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hNoise : ∀ x ∈ I.carrier, ∀ y ∈ I.carrier, x ≠ y →
      (Real.sqrt (2 * C.a x) - Real.sqrt (2 * C.a y))^2 ≤ (K : ℝ) * ρ |x-y|) :
    GTSourceRowRegularity I.carrier
      (section6IPSUpperCoefficients I (C.atLevel L (j.val+1)) ρ hρ K hNoise) := by
  let D := C.atLevel L (j.val+1)
  let v := Classical.choose (ipsEdge_fellerSigma_of_standing h hc hk)
  have hv := Classical.choose_spec (ipsEdge_fellerSigma_of_standing h hc hk)
  refine {
    a := C.a
    diffusion_eq := rfl
    regular := scalarRegularOfPositive I D h.1
    domain_eq := ?_
    left_wall := ?_
    right_wall := ?_
    left_of_interior := ?_
    right_of_interior := ?_
    c := c
    c_mem := hc
    k := k
    k_pos := hk
    v := v
    v_mem := hv.1
    lower_inaccessible := fun _ => (hv.2 j).1
    upper_inaccessible := fun _ => (hv.2 j).2 }
  · ext x
    simp [section6IPSUpperCoefficients, gtPhysicalInterval]
  · intro e he
    cases he
  · intro e he
    cases he
  · intro e he
    cases he
  · intro e he
    cases he

end ExactSolIPS.Reuse
