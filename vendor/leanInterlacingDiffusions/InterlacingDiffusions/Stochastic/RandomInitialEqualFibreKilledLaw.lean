module

public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibrePaste
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CountableRestartMixture
public import InterlacingDiffusions.Kernel.NNRealKilledCarrierIdentification

/-! The earlier-event killed law is preserved by the initial measurable
partition. Each branch is tested on its original part of the event under
the original probability measure. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
namespace InterlacingDiffusions.Stochastic

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
  {ℱ : Filtration ℝ≥0 mΩ} {S : Set E} {P : Measure Ω}
  {index : Ω → ℕ} (hi : Measurable[ℱ 0] index)
  (hS : MeasurableSet S) (s₀ : S)
  {Z : ℕ → ℝ≥0 → Ω → E} (hZ : ∀ k t, Measurable (Z k t))
  {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : ∀ k, IsStoppingTime ℱ (τ k))

include hi hS hZ hτ in
/-- Selection by the initial countable chart index respects the exact
sample survival event and the exact observed live state. -/
theorem nnrealKilledCarrierMeasure_initial_nat_select
    {A : Set Ω} (hA : MeasurableSet A) (t : ℝ≥0) :
    nnrealKilledCarrierMeasure (P.restrict A) s₀
      (fun u ω => Z (index ω) u ω) (fun ω => τ (index ω) ω) t =
      Measure.sum (fun k => nnrealKilledCarrierMeasure
        (P.restrict (A ∩ {ω | index ω = k})) s₀ (Z k) (τ k) t) := by
  have hIdx : Measurable index := hi.mono (ℱ.le 0) le_rfl
  let Y : ℝ≥0 → Ω → E := fun u ω => Z (index ω) u ω
  let θ : Ω → WithTop ℝ≥0 := fun ω => τ (index ω) ω
  have hYm (u : ℝ≥0) : Measurable (Y u) :=
    ScalarStartLaw.measurable_countable_select hIdx (fun k => hZ k u)
  have hθ := isStoppingTime_initial_nat_select index hi τ hτ
  have hAlive (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime ℱ σ) :
      MeasurableSet {ω | (t : WithTop ℝ≥0) < σ ω} := by
    simpa only [compl_ofPred,not_le] using (ℱ.le t _ (hσ t)).compl
  have hIndexSet (k : ℕ) : MeasurableSet {ω | index ω = k} := hIdx (measurableSet_singleton k)
  ext B hB
  have hEval (U : ℝ≥0 → Ω → E) (hU : ∀ u, Measurable (U u))
      (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime ℱ σ) (D : Set Ω) :
      nnrealKilledCarrierMeasure (P.restrict D) s₀ U σ t B =
        P (((liveCarrierPath s₀ U t ⁻¹' B) ∩ {ω | (t : WithTop ℝ≥0) < σ ω}) ∩ D) := by
    have hL := liveCarrierPath_measurable hS s₀ U hU t
    unfold nnrealKilledCarrierMeasure
    rw [Measure.map_apply hL hB, Measure.restrict_apply (hL hB)]
    simp only [Real.toNNReal_coe]
    rw [Measure.restrict_apply ((hL hB).inter (hAlive σ hσ))]
  rw [hEval Y hYm θ hθ, Measure.sum_apply _ hB]
  simp_rw [fun k => hEval (Z k) (hZ k) (τ k) (hτ k) (A ∩ {ω | index ω = k})]
  let D (k : ℕ) := ((liveCarrierPath s₀ (Z k) t ⁻¹' B) ∩
    {ω | (t : WithTop ℝ≥0) < τ k ω}) ∩ (A ∩ {ω | index ω = k})
  have hDis : Pairwise (fun k j => Disjoint (D k) (D j)) := by
    intro k j hNe
    apply disjoint_left.mpr
    intro ω hk hj
    exact hNe (hk.2.2.symm.trans hj.2.2)
  have hD (k : ℕ) : MeasurableSet (D k) :=
    (((liveCarrierPath_measurable hS s₀ (Z k) (hZ k) t) hB).inter
      (hAlive (τ k) (hτ k))).inter (hA.inter (hIndexSet k))
  have he : ((liveCarrierPath s₀ Y t ⁻¹' B) ∩ {ω | (t : WithTop ℝ≥0) < θ ω}) ∩ A =
      ⋃ k, D k := by
    ext ω
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨index ω, ⟨h.1, h.2,rfl⟩⟩
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      have hId : index ω = k := hk.2.2
      have hState : Y (t : ℝ).toNNReal ω = Z k (t : ℝ).toNNReal ω := by
        dsimp only [Y]
        rw [hId]
      have hPath : liveCarrierPath s₀ Y t ω = liveCarrierPath s₀ (Z k) t ω := by
        unfold liveCarrierPath
        rw [hState]
      refine ⟨⟨?_, ?_⟩, hk.2.1⟩
      · change liveCarrierPath s₀ Y t ω ∈ B
        rw [hPath]
        exact hk.1.1
      · change (t : WithTop ℝ≥0) < τ (index ω) ω
        rw [hId]
        exact hk.1.2
  rw [he, measure_iUnion hDis hD]

include hi hS hZ hτ in
/-- Simultaneous earlier-event transition identities for the countably
many localized paths give the actual selected path's transition identity. -/
theorem nnrealKilledCarrierMeasure_bind_initial_nat_select
    {s t : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[ℱ s] A) (K : Kernel S S)
    (hBranch : ∀ k D, MeasurableSet[ℱ s] D →
      nnrealKilledCarrierMeasure (P.restrict D) s₀ (Z k) (τ k) t =
        (nnrealKilledCarrierMeasure (P.restrict D) s₀ (Z k) (τ k) s).bind K) :
    nnrealKilledCarrierMeasure (P.restrict A) s₀
        (fun u ω => Z (index ω) u ω) (fun ω => τ (index ω) ω) t =
      (nnrealKilledCarrierMeasure (P.restrict A) s₀
        (fun u ω => Z (index ω) u ω) (fun ω => τ (index ω) ω) s).bind K := by
  rw [nnrealKilledCarrierMeasure_initial_nat_select hi hS s₀ hZ hτ (ℱ.le s _ hA) t,
    nnrealKilledCarrierMeasure_initial_nat_select hi hS s₀ hZ hτ (ℱ.le s _ hA) s,
    Measure.bind_sum _ K K.measurable.aemeasurable]
  congr 1
  funext k
  exact hBranch k _ (hA.inter ((hi.mono (ℱ.mono bot_le) le_rfl) (measurableSet_singleton k)))

end InterlacingDiffusions.Stochastic
