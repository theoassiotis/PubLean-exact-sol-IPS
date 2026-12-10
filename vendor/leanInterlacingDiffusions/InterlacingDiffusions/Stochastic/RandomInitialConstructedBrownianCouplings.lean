module

public import InterlacingDiffusions.Stochastic.RandomInitialSourceBrownianBasis
public import InterlacingDiffusions.Stochastic.RandomInitialEqualContinuousCoupling
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalContinuousCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector

/-! Both nonregular couplings on the constructed Brownian basis. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open RandomInitialSourceBrownianBasis

attribute [local instance] gaussianSequenceMeasure_probability completion_probability
  constructedBrownianDriverMeasure_probability

/-- The two actual interior scalar families on the constructed Gaussian
space. Both use the same Brownian motion and spatial exhaustion. -/
def canonicalKernelFamilies {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) :
    KernelFamilies gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal a b I c :=
  Classical.choice (exists_kernelFamilies gaussianSequenceMeasure constructedBrownian
    constructedBrownian_isBrownianReal R hc)

theorem constructedCouplingDriver_measurable (ι : Type*) [Fintype ι] (i : ι) (t : ℝ≥0) :
    Measurable (constructedBrownianDriver ι i t) :=
  (((constructedBrownianDrivers_contract ι).2.1 i t).mono
    ((constructedBrownianDriverFiltration ι).le t)).measurable

variable {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} (R : ScalarDiffusionRegularOn a b I)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) {v : ℝ} {n : ℕ}

local notation "F" => KernelFamilies.primal (canonicalKernelFamilies R hc)
local notation "G" => KernelFamilies.dual (canonicalKernelFamilies R hc)
local notation "hNull" => scalar_null_initial gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
local notation "Y" => interiorStrictChamber I (n+1)

/-- The equal nonregular coupling using constructed Brownian drivers and
the actual canonical scalar kernels. Its boundary, Yamada–Watanabe,
eigenfunction, and finite positive normalization assumptions are those
of `actualFellerEqualContinuousCoupling_nonregular_BC`. -/
theorem actualFellerEqualConstructedBrownianCoupling_nonregular_BC
    (x : Y) (rate : ℝ) (h : Y → ℝ≥0∞) :
    type_of% (actualFellerEqualContinuousCoupling_nonregular_BC F G R hNull hc hk
      (constructedBrownianDriverMeasure (Fin (n+1) ⊕ Fin (n+1)))
      (constructedBrownianDriver _) (constructedBrownianDrivers_contract _).1
      (constructedCouplingDriver_measurable _) (constructedBrownianDrivers_iIndepFun_paths _)
      x rate h (v := v)) :=
  actualFellerEqualContinuousCoupling_nonregular_BC F G R hNull hc hk
    (constructedBrownianDriverMeasure (Fin (n+1) ⊕ Fin (n+1)))
    (constructedBrownianDriver _) (constructedBrownianDrivers_contract _).1
    (constructedCouplingDriver_measurable _) (constructedBrownianDrivers_iIndepFun_paths _)
    x rate h (v := v)

/-- The unequal nonregular coupling using constructed Brownian drivers
and the actual canonical scalar kernels, with the same mathematical
assumptions as `actualFellerUnequalContinuousCoupling_nonregular_BC`. -/
theorem actualFellerUnequalConstructedBrownianCoupling_nonregular_BC
    (x : interiorStrictChamber I (n+2)) (rate : ℝ) (h : Y → ℝ≥0∞) :
    type_of% (actualFellerUnequalContinuousCoupling_nonregular_BC F G R hNull hc hk
      (constructedBrownianDriverMeasure (Fin (n+2) ⊕ Fin (n+1)))
      (constructedBrownianDriver _) (constructedBrownianDrivers_contract _).1
      (constructedCouplingDriver_measurable _) (constructedBrownianDrivers_iIndepFun_paths _)
      x rate h (v := v)) :=
  actualFellerUnequalContinuousCoupling_nonregular_BC F G R hNull hc hk
    (constructedBrownianDriverMeasure (Fin (n+2) ⊕ Fin (n+1)))
    (constructedBrownianDriver _) (constructedBrownianDrivers_contract _).1
    (constructedCouplingDriver_measurable _) (constructedBrownianDrivers_iIndepFun_paths _)
    x rate h (v := v)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
