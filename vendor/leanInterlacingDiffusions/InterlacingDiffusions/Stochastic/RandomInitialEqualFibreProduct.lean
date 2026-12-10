module

public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibreCharts
public import InterlacingDiffusions.Stochastic.InitialProductFiltration
public import InterlacingDiffusions.Kernel.NNRealKilledCarrier

/-! The equal-size normalized initial law on an independent completed
product with the original Brownian sample. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
namespace InterlacingDiffusions.Stochastic.StrictEqualInitialFibre

variable {I : Set ℝ} {n : ℕ} {x : interiorStrictChamber I n}
  (hI : IsOpen I) {w : ℝ → ℝ≥0∞} (hm : Measurable w) (hf : ∀ z, w z ≠ ⊤)
  (h : EqualInitialLive I n → ℝ≥0∞)
  {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]

local notation "μ" => measure (x := x) hI hf h
local notation "L" => physicalWeightedFibreKernel hI (isClosed_equalInterlacing n) w

include hm in
theorem product_initial_hasLaw :
    letI := physicalWeightedFibreKernel_isSFinite hI (isClosed_equalInterlacing n) hf
    HasLaw (fun p : InitialProductSpace μ P => p.1.pair)
      (normalizedLink L h x) (Measure.prod μ P).completion := by
  let := physicalWeightedFibreKernel_isSFinite hI (isClosed_equalInterlacing n) hf
  have hPair : HasLaw (pair : StrictEqualInitialFibre x → EqualInitialLive I n)
      (normalizedLink L h x) μ :=
    ⟨pair_embedding.measurable.aemeasurable, map_measure hI hm hf h⟩
  exact hPair.fun_comp (initialProductCompleteFiltration_initial_hasLaw μ P)

include hm in
theorem product_liveCarrierPath_initial_map_eq_comp_dirac
    (s₀ : EqualInitialLive I n)
    (Z : ℝ≥0 → InitialProductSpace μ P → (Fin n → ℝ) × (Fin n → ℝ))
    (hInit : ∀ p, Z 0 p = (x.val,p.1.lowerState)) :
    letI := physicalWeightedFibreKernel_isSFinite hI (isClosed_equalInterlacing n) hf
    (Measure.prod μ P).completion.map (liveCarrierPath s₀ Z 0) =
      normalizedLink L h ∘ₘ Measure.dirac x := by
  let := physicalWeightedFibreKernel_isSFinite hI (isClosed_equalInterlacing n) hf
  have hPath : liveCarrierPath s₀ Z 0 = fun p => p.1.pair := by
    funext p
    apply Subtype.ext
    have hInit' : Z (0 : ℝ).toNNReal p = p.1.pair.val := by
      rw [Real.toNNReal_zero,hInit p]
      exact Prod.ext p.1.upper_eq.symm rfl
    have hMem : Z (0 : ℝ).toNNReal p ∈ interlacingLiveSet (equalInitialWeak n) I I := by
      rw [hInit']
      exact p.1.pair.property
    rw [liveCarrierPath_coe_of_mem _ _ _ _ hMem,hInit']
  rw [hPath, Measure.dirac_bind (Kernel.measurable _) x]
  exact (product_initial_hasLaw hI hm hf h P).map_eq

end InterlacingDiffusions.Stochastic.StrictEqualInitialFibre
