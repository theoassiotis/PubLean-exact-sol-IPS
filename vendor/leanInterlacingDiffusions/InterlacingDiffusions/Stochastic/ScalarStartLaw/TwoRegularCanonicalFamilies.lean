module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSiegmundCDFJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling

/-! The actual two-wall primal and killed dual scalar families on the
constructed completed Brownian probability space. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ScalarTwoRegularSiegmundFamily (dualInteriorRegular)

attribute [local instance] constructedScalarMeasure_probability

/-- A common coefficient extension for the genuine reflected primal and
the genuinely killed dual, with only the physical interval in the laws. -/
structure TwoRegularCanonicalFamilies (a b : ℝ → ℝ) (l u c : ℝ) where
  extension : ScalarTwoRegularExtension a b l u
  interior : ScalarInteriorExhaustion (Ioo l u) c
  primal : ScalarTwoRegularSiegmundFamily constructedScalarMeasure constructedScalarBrownian
    constructedScalarBrownian_isBrownianReal constructedScalarFiltration constructedScalarBrownian_adapted
    constructedScalarBrownian_indep_past extension
  dual : LifetimeScalarKernelFamily extension.diffusion extension.dualDrift interior
    constructedScalarBrownian_isBrownianReal constructedScalarFiltration constructedScalarBrownian_adapted
    constructedScalarBrownian_indep_past

/-- The scalar inputs exist from (R) and the two (BC+) regular reflecting
conditions, using an arbitrary physical interior scale anchor. -/
theorem exists_twoRegularCanonicalFamilies {a b : ℝ → ℝ} {l u c : ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (hc : c ∈ Ioo l u) :
    Nonempty (TwoRegularCanonicalFamilies a b l u c) := by
  obtain ⟨E,⟨F⟩⟩ := exists_scalarTwoRegularSiegmundFamily_of_bcPlus
    constructedScalarBrownian_isBrownianReal constructedScalarFiltration constructedScalarBrownian_adapted
    constructedScalarBrownian_indep_past (fun N _ hN => constructedScalarFiltration_null_initial N hN)
    R hlu Dₗ Dᵤ
  obtain ⟨D⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc
  obtain ⟨G⟩ := exists_lifetimeScalarKernelFamily_of_regular
    constructedScalarBrownian_isBrownianReal constructedScalarFiltration constructedScalarBrownian_adapted
    constructedScalarBrownian_indep_past (fun N _ hN => constructedScalarFiltration_null_initial N hN)
    (dualInteriorRegular (E := E)) hc D
  exact ⟨⟨E,D,F,G⟩⟩

/-- Canonical choice of the actual scalar inputs, with no supplied process
existence premise. -/
def canonicalTwoRegularFamilies {a b : ℝ → ℝ} {l u c : ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (hc : c ∈ Ioo l u) : TwoRegularCanonicalFamilies a b l u c :=
  (exists_twoRegularCanonicalFamilies R hlu Dₗ Dᵤ hc).some

end InterlacingDiffusions.Stochastic.ScalarStartLaw
