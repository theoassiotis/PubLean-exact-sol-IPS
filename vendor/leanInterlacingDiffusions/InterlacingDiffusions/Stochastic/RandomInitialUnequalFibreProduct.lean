module

public import InterlacingDiffusions.Stochastic.RandomInitialUnequalFibreCharts
public import InterlacingDiffusions.Stochastic.InitialProductFiltration
public import InterlacingDiffusions.Kernel.NNRealKilledCarrier

/-! The actual initial law of (24) on the completed product carrying the
Brownian drivers. The initial observation is independent of the original
driver sample, with its exact law on the live X/Y carrier. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
namespace InterlacingDiffusions.Stochastic

/-- The two projections of a completed product are independent as maps to
the original measurable spaces. This applies to the full original driver
sample, and therefore to all measurable Brownian observations together. -/
theorem initialProductComplete_indep_projections {A Ω : Type*}
    [MeasurableSpace A] [MeasurableSpace Ω] (μ : Measure A) [IsProbabilityMeasure μ]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IndepFun (fun p : InitialProductSpace μ P => p.1)
      (fun p : InitialProductSpace μ P => p.2) (μ.prod P).completion := by
  letI := completion_probability (μ.prod P)
  have hM : Measurable (fun p : InitialProductSpace μ P => (p.1,p.2)) :=
    (measurable_id : Measurable (id : A × Ω → A × Ω)).mono
      (fun _ h => h.nullMeasurableSet) le_rfl
  have hJoint : HasLaw (fun p : InitialProductSpace μ P => (p.1,p.2))
      (μ.prod P) (μ.prod P).completion := by
    refine ⟨hM.aemeasurable,?_⟩
    ext D hD
    rw [Measure.map_apply hM hD]
    change (μ.prod P) ((fun p : A × Ω => (p.1,p.2)) ⁻¹' D) = (μ.prod P) D
    rfl
  have hFirst : HasLaw (fun p : InitialProductSpace μ P => p.1) μ (μ.prod P).completion := by
    exact (measurePreserving_fst (μ := μ) (ν := P)).comp_hasLaw hJoint
  have hSecond : HasLaw (fun p : InitialProductSpace μ P => p.2) P (μ.prod P).completion := by
    exact (measurePreserving_snd (μ := μ) (ν := P)).comp_hasLaw hJoint
  exact (indepFun_iff_hasLaw_prodMk_prod hFirst hSecond).2 hJoint

namespace StrictUnequalInitialFibre

variable {I : Set ℝ} {n : ℕ} {x : interiorStrictChamber I (n+1)}
  (hI : IsOpen I) (hConn : OrdConnected I) {w : ℝ → ℝ≥0∞}
  (hm : Measurable w) (hf : ∀ z, w z ≠ ⊤) (h : UnequalInitialLive I n → ℝ≥0∞)
  {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]

local notation "μ" => measure (x := x) hI hConn hf h
local notation "L" => physicalWeightedFibreKernel hI (isClosed_unequalInterlacing n) w

include hm in
/-- The actual X/Y initial observation on the product carrying the drivers. -/
theorem product_initial_hasLaw :
    letI := physicalWeightedFibreKernel_isSFinite hI (isClosed_unequalInterlacing n) hf
    HasLaw (fun p : InitialProductSpace μ P => pair hConn p.1)
      (normalizedLink L h x) (Measure.prod μ P).completion := by
  letI := physicalWeightedFibreKernel_isSFinite hI (isClosed_unequalInterlacing n) hf
  have hPair : HasLaw (pair hConn : StrictUnequalInitialFibre x → UnequalInitialLive I n)
      (normalizedLink L h x) μ :=
    ⟨(pair_embedding hI hConn).measurable.aemeasurable, map_measure hI hConn hm hf h⟩
  exact hPair.fun_comp (initialProductCompleteFiltration_initial_hasLaw μ P)

include hm in
/-- The actual initial law expressed as the normalized kernel applied
to the Dirac upper start, in the form used by the coupling theorem. -/
theorem product_initial_map_eq_comp_dirac :
    letI := physicalWeightedFibreKernel_isSFinite hI (isClosed_unequalInterlacing n) hf
    (Measure.prod μ P).completion.map (fun p : InitialProductSpace μ P => pair hConn p.1) =
      normalizedLink L h ∘ₘ Measure.dirac x := by
  letI := physicalWeightedFibreKernel_isSFinite hI (isClosed_unequalInterlacing n) hf
  rw [Measure.dirac_bind (Kernel.measurable _) x]
  exact (product_initial_hasLaw hI hConn hm hf h P).map_eq

include hm in
/-- Pointwise initial coordinate identities identify the law of the actual
carrier path at time zero. -/
theorem product_liveCarrierPath_initial_map_eq_comp_dirac
    (s₀ : UnequalInitialLive I n)
    (Z : ℝ≥0 → InitialProductSpace μ P → (Fin (n+1) → ℝ) × (Fin n → ℝ))
    (hInit : ∀ p, Z 0 p = (x.val,p.1.val)) :
    letI := physicalWeightedFibreKernel_isSFinite hI (isClosed_unequalInterlacing n) hf
    (Measure.prod μ P).completion.map (liveCarrierPath s₀ Z 0) =
      normalizedLink L h ∘ₘ Measure.dirac x := by
  letI := physicalWeightedFibreKernel_isSFinite hI (isClosed_unequalInterlacing n) hf
  have hPath : liveCarrierPath s₀ Z 0 = fun p => pair hConn p.1 := by
    funext p
    apply Subtype.ext
    have hMem : Z (0 : ℝ).toNNReal p ∈ interlacingLiveSet (unequalInitialWeak n) I I := by
      rw [Real.toNNReal_zero, hInit p]
      exact (pair hConn p.1).property
    rw [liveCarrierPath_coe_of_mem _ _ _ _ hMem, Real.toNNReal_zero, hInit]
    rfl
  rw [hPath]
  exact product_initial_map_eq_comp_dirac hI hConn hm hf h P

variable (ℱ : Filtration ℝ≥0 mΩ)

omit [IsProbabilityMeasure P] in
/-- The lower initial vector is already measurable at time zero in the
completed product filtration, with the same pointwise fibre witness. -/
theorem product_initialY_stronglyMeasurable :
    StronglyMeasurable[initialProductCompleteFiltration μ P ℱ 0]
      (fun p : InitialProductSpace μ P => p.1.val) :=
  (measurable_subtype_coe.comp
    (initialProductCompleteFiltration_initial_measurable μ P ℱ)).stronglyMeasurable

omit [IsProbabilityMeasure P] in
theorem product_initialPair_measurable :
    Measurable[initialProductCompleteFiltration μ P ℱ 0]
      (fun p : InitialProductSpace μ P => pair hConn p.1) :=
  (pair_embedding hI hConn).measurable.comp
    (initialProductCompleteFiltration_initial_measurable μ P ℱ)

end StrictUnequalInitialFibre
end InterlacingDiffusions.Stochastic
