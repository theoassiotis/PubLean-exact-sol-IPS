module

public import InterlacingDiffusions.Kernel.MultilevelLinkProduct
public import InterlacingDiffusions.Kernel.LinkedHistoryCausality

/-! The causal induction in (36), under explicit path-prefix readouts. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Multilevel

universe u

variable {Row : ℕ → Type u} [∀ n, MeasurableSpace (Row n)]
variable {Ω V U : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace U]

/-- The two path-prefix readouts needed at an induction step. Lower
histories and the current lower array use only lower initial data and
lower driving noise. The next row uses the middle history, its own
initial state and its own noise. -/
structure RowPrefixReadout (μ : Measure Ω) (X : ∀ n, ℝ≥0 → Ω → Row n)
    (t : ℝ≥0) (n : ℕ) (lowerNoise : Ω → V) (upperNoise : Ω → U) where
  lower : (Row n × LowerRows Row n) × V → (Iic t → Row n) × LowerRows Row n
  lower_measurable : Measurable lower
  lower_eq :
    (fun ω => lower ((X n 0 ω, lowerRowsAt X 0 n ω), lowerNoise ω)) =ᵐ[μ]
      fun ω => (rowHistory X t n ω, lowerRowsAt X t n ω)
  upper : (Iic t → Row n) × (Row (n+1) × U) → (Iic t → Row (n+1))
  upper_measurable : Measurable upper
  upper_eq :
    (fun ω => upper (rowHistory X t n ω, X (n+1) 0 ω, upperNoise ω)) =ᵐ[μ]
      rowHistory X t (n+1)

/-- Time-zero Gibbs sampling and independent driving noise supply the
conditional independence used when adding one row to the array. This
uses the initial law and both prefix readouts on the original space. -/
theorem extend_posterior_of_gibbs_and_independent_drivers
    [∀ n, StandardBorelSpace (Row n)] [∀ n, Nonempty (Row n)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ n, ℝ≥0 → Ω → Row n) (hX : ∀ n t, Measurable (X n t))
    (link : ∀ n, Kernel (Row (n+1)) (Row n)) [∀ n, IsMarkovKernel (link n)]
    (t : ℝ≥0) (n : ℕ)
    (hInit : μ.map (fun ω => (X (n+1) 0 ω, lowerRowsAt X 0 (n+1) ω)) =
      (μ.map (X (n+1) 0)) ⊗ₘ lowerRowsLink link (n+1))
    (lowerNoise : Ω → V) (upperNoise : Ω → U)
    (hLower : AEMeasurable lowerNoise μ) (hUpper : AEMeasurable upperNoise μ)
    (hInitialNoise : IndepFun (fun ω => ((X n 0 ω, lowerRowsAt X 0 n ω), X (n+1) 0 ω))
      (fun ω => (lowerNoise ω, upperNoise ω)) μ)
    (hNoise : IndepFun lowerNoise upperNoise μ)
    (readout : RowPrefixReadout μ X t n lowerNoise upperNoise)
    (hTail : HasCondDistrib (lowerRowsAt X t n) (rowHistory X t n)
      ((lowerRowsLink link n).comap (fun p : Iic t → Row n => p ⟨t,le_rfl⟩)
        (measurable_pi_apply _)) μ) :
    HasCondDistrib (lowerRowsAt X t n)
      (fun ω => (rowHistory X t (n+1) ω,rowHistory X t n ω))
      ((lowerRowsLink link n).comap
        (fun p : (Iic t → Row (n+1)) × (Iic t → Row n) => p.2 ⟨t,le_rfl⟩)
        ((measurable_pi_apply _).comp
          (@measurable_snd (Iic t → Row (n+1)) (Iic t → Row n)
            inferInstance inferInstance))) μ := by
  let ν := μ.map (X (n+1) 0)
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hX _ 0).aemeasurable).mpr inferInstance
  let νU := μ.map upperNoise
  let : IsProbabilityMeasure νU := (Measure.isProbabilityMeasure_map_iff hUpper).mpr inferInstance
  let lowerData (ω : Ω) := (X n 0 ω, lowerRowsAt X 0 n ω)
  let initial (ω : Ω) := X (n+1) 0 ω
  let reverse := condDistrib (Prod.fst : Row (n+1) × Row n → Row (n+1))
    (Prod.snd : Row (n+1) × Row n → Row n) (ν ⊗ₘ link n)
  let fresh := reverse ×ₖ Kernel.const (Row n) νU
  have hGibbs : HasLaw (fun ω => (X (n+1) 0 ω, X n 0 ω, lowerRowsAt X 0 n ω))
      (ν ⊗ₘ (link n ⊗ₖ (lowerRowsLink link n).comap
        (Prod.snd : Row (n+1) × Row n → Row n) measurable_snd)) μ := by
    exact ⟨((hX (n+1) 0).prodMk (measurable_lowerRowsAt X hX 0 (n+1))).aemeasurable,hInit⟩
  have hReverse : HasCondDistrib initial lowerData
      (reverse.comap (Prod.fst : Row n × LowerRows Row n → Row n) measurable_fst) μ :=
    hasCondDistrib_initial_top_given_lower_of_gibbs μ _ _ _ ν (link n) (lowerRowsLink link n) hGibbs
  have hInput := hasCondDistrib_initial_with_independent_driver_rows μ lowerData initial lowerNoise
    upperNoise _ νU hReverse hLower ⟨hUpper,rfl⟩ hInitialNoise hNoise
  let full (ω : Ω) := (lowerData ω, lowerNoise ω)
  let input (ω : Ω) := (initial ω, upperNoise ω)
  let key : (Row n × LowerRows Row n) × V → Row n := Prod.fst ∘ Prod.fst
  have hKey : Measurable key := measurable_fst.fst
  have hKernel : ((reverse.comap (Prod.fst : Row n × LowerRows Row n → Row n) measurable_fst) ×ₖ
      Kernel.const (Row n × LowerRows Row n) νU).comap
        (Prod.fst : (Row n × LowerRows Row n) × V → Row n × LowerRows Row n) measurable_fst =
      fresh.comap key hKey := by
    ext z s hs
    rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.prod_apply, Kernel.prod_apply]
    rfl
  have hFresh : HasCondDistrib input full (fresh.comap key hKey) μ := by
    rw [← hKernel]
    exact hInput
  let initialMiddle (p : Iic t → Row n) := p ⟨0,show (0 : ℝ≥0) ≤ t from zero_le⟩
  have hMiddle : Measurable initialMiddle := measurable_pi_apply _
  have hReadKey : key ∘ full =ᵐ[μ] (initialMiddle ∘ Prod.fst ∘ readout.lower) ∘ full := by
    filter_upwards [readout.lower_eq] with ω he
    change X n 0 ω = initialMiddle (readout.lower (full ω)).1
    rw [show readout.lower (full ω) = (rowHistory X t n ω, lowerRowsAt X t n ω) from he]
    rfl
  have hFresh' := hasCondDistrib_comap_congr_ae μ full input fresh hKey
    (hMiddle.comp (measurable_fst.comp readout.lower_measurable)) hReadKey hFresh
  simpa only [← Kernel.comap_comp_right, Function.comp_def] using
    hasCondDistrib_tail_given_causal_history μ (rowHistory X t (n+1)) (rowHistory X t n)
      (lowerRowsAt X t n) full input readout.lower readout.lower_measurable readout.lower_eq
      initialMiddle hMiddle readout.upper readout.upper_measurable readout.upper_eq _ fresh hTail hFresh'

/-- Gibbs propagation from adjacent full-history posteriors and
measurable row-prefix readouts of the independent noise blocks. -/
theorem lowerRows_hasCondDistrib_of_gibbs_and_causal_rows
    [∀ n, StandardBorelSpace (Row n)] [∀ n, Nonempty (Row n)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ n, ℝ≥0 → Ω → Row n) (hX : ∀ n t, Measurable (X n t))
    (link : ∀ n, Kernel (Row (n+1)) (Row n)) [∀ n, IsMarkovKernel (link n)]
    (t : ℝ≥0) (N : ℕ) (ν : Measure (Row N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (X N 0 ω, lowerRowsAt X 0 N ω)) = ν ⊗ₘ lowerRowsLink link N)
    (V U : ℕ → Type*) [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSpace (U n)]
    (lowerNoise : ∀ n, Ω → V n) (upperNoise : ∀ n, Ω → U n)
    (hLower : ∀ n < N, AEMeasurable (lowerNoise n) μ)
    (hUpper : ∀ n < N, AEMeasurable (upperNoise n) μ)
    (hInitialNoise : ∀ n < N,
      IndepFun (fun ω => ((X n 0 ω, lowerRowsAt X 0 n ω), X (n+1) 0 ω))
        (fun ω => (lowerNoise n ω,upperNoise n ω)) μ)
    (hNoise : ∀ n < N, IndepFun (lowerNoise n) (upperNoise n) μ)
    (readout : ∀ n < N, RowPrefixReadout μ X t n (lowerNoise n) (upperNoise n))
    (hNext : ∀ n < N, HasCondDistrib (X n t) (rowHistory X t (n+1))
      ((link n).comap (fun p : Iic t → Row (n+1) => p ⟨t,le_rfl⟩)
        (measurable_pi_apply _)) μ) :
    HasCondDistrib (lowerRowsAt X t N) (rowHistory X t N)
      ((lowerRowsLink link N).comap (fun p : Iic t → Row N => p ⟨t,le_rfl⟩)
        (measurable_pi_apply _)) μ := by
  apply lowerRows_hasCondDistrib_of_adjacent μ X hX link t N hNext
  intro n hn hTail
  have hPair := initial_lowerRows_law μ X hX link N ν hInit (n+1) (Nat.succ_le_of_lt hn)
  exact extend_posterior_of_gibbs_and_independent_drivers μ X hX link t n hPair
    (lowerNoise n) (upperNoise n) (hLower n hn) (hUpper n hn) (hInitialNoise n hn)
    (hNoise n hn) (readout n hn) hTail

end InterlacingDiffusions.Multilevel
