module

public import InterlacingDiffusions.Kernel.MultilevelReadoutComposition
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRowPath

/-! The original coordinate drivers on the standard Borel spaces of
whole continuous paths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A process with measurable evaluations and almost surely continuous
paths has a measurable continuous path record. The record agrees at
all times on a single full event. -/
theorem exists_measurable_continuous_path_of_eval
    {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [PolishSpace E]
    [Nonempty E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace C(ℝ≥0,E)]
    (μ : Measure Ω) (X : ℝ≥0 → Ω → E) (hX : ∀ t, Measurable (X t))
    (hCont : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω)) :
    ∃ f : Ω → C(ℝ≥0,E), Measurable f ∧ ∀ᵐ ω ∂μ, ∀ t, f ω t = X t ω := by
  let d := denseSeq ℝ≥0
  obtain ⟨decode,hDecode,hLeft⟩ := exists_measurable_continuousPath_decoder (E := E)
    d (denseRange_denseSeq ℝ≥0)
  refine ⟨fun ω => decode (fun j => X (d j) ω),hDecode.comp (Measurable.of_eval fun j => hX (d j)),?_⟩
  filter_upwards [hCont] with ω hc t
  let f : C(ℝ≥0,E) := ⟨fun s => X s ω,hc⟩
  change decode (fun j => f (d j)) t = f t
  rw [hLeft]

/-- Assemble the coordinate path records into one continuous vector
readout, as used in the causal moving-wall producer. -/
theorem measurable_mergeContinuousDrivers {ι : Type*} [Fintype ι] :
    Measurable (ContinuousMap.pi : (ι → C(ℝ≥0,ℝ)) → C(ℝ≥0,ι → ℝ)) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)

/-- Existing continuous versions of the original coordinate drivers
give mutually independent row-driver records, jointly independent of
the entire starting array. Independence of each coordinate is retained. -/
theorem rowContinuousDrivers_contract
    {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) (initial : Ω → Z) (N : ℕ)
    (B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (β : ∀ n, Fin (n+1) → Ω → C(ℝ≥0,ℝ))
    (hB : ∀ (i : Fin (N+1)) (j : Fin (i.val+1)) t, Measurable (B i.val j t))
    (hβ : ∀ (i : Fin (N+1)) (j : Fin (i.val+1)), ∀ᵐ ω ∂μ, ∀ t,
      β i.val j ω t = B i.val j t ω)
    (hInd : iIndepFun (fun (p : Σ i : Fin (N+1), Fin (i.val+1)) ω t => B p.1.val p.2 t ω) μ)
    (hInit : IndepFun initial (fun ω (p : Σ i : Fin (N+1), Fin (i.val+1)) t =>
      B p.1.val p.2 t ω) μ) :
    (∀ (i : Fin (N+1)), AEMeasurable (fun ω j => β i.val j ω) μ) ∧
    iIndepFun (fun (i : Fin (N+1)) ω j => β i.val j ω) μ ∧
    IndepFun initial (fun ω (i : Fin (N+1)) j => β i.val j ω) μ ∧
    iIndepFun (fun (p : Σ i : Fin (N+1), Fin (i.val+1)) => β p.1.val p.2) μ := by
  let d := denseSeq ℝ≥0
  obtain ⟨G,hG,hLeft⟩ := exists_measurable_continuousPath_decoder (E := ℝ)
    d (denseRange_denseSeq ℝ≥0)
  let decode (x : ℝ≥0 → ℝ) := G (fun j => x (d j))
  have hDecode : Measurable decode :=
    hG.comp (Measurable.of_eval fun j => measurable_pi_apply (d j))
  have hMatch (i : Fin (N+1)) (j : Fin (i.val+1)) :
      (fun ω => decode (fun t => B i.val j t ω)) =ᵐ[μ] β i.val j := by
    filter_upwards [hβ i j] with ω h
    have he : (fun k => B i.val j (d k) ω) = (fun k => β i.val j ω (d k)) :=
      funext fun k => (h (d k)).symm
    change G (fun k => B i.val j (d k) ω) = β i.val j ω
    rw [he,hLeft]
  have hm (i : Fin (N+1)) (j : Fin (i.val+1)) : AEMeasurable (β i.val j) μ :=
    (hDecode.comp (Measurable.of_eval (hB i j))).aemeasurable.congr (hMatch i j)
  have hCoord : iIndepFun (fun (p : Σ i : Fin (N+1), Fin (i.val+1)) => β p.1.val p.2) μ :=
    (hInd.comp (fun _ => decode) (fun _ => hDecode)).congr (fun p => hMatch p.1 p.2)
  let unpack (z : (Σ i : Fin (N+1), Fin (i.val+1)) → ℝ≥0 → ℝ)
      (i : Fin (N+1)) (j : Fin (i.val+1)) := decode (z ⟨i,j⟩)
  have hUnpack : Measurable unpack :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      hDecode.comp (measurable_pi_apply (⟨i,j⟩ : Σ i : Fin (N+1), Fin (i.val+1)))
  have hUnpackEq : (unpack ∘ fun ω (p : Σ i : Fin (N+1), Fin (i.val+1)) t =>
      B p.1.val p.2 t ω) =ᵐ[μ] fun ω (i : Fin (N+1)) j => β i.val j ω := by
    filter_upwards [ae_all_iff.mpr fun i : Fin (N+1) => ae_all_iff.mpr (hMatch i)] with ω h
    exact funext fun i => funext (h i)
  exact ⟨fun i => AEMeasurable.of_eval (hm i),
    Multilevel.iIndepFun_groupedDriverCoordinates μ (fun (i : Fin (N+1)) j => β i.val j) hm hCoord,
    (hInit.comp measurable_id hUnpack).congr EventuallyEq.rfl hUnpackEq,hCoord⟩

/-- The continuous vector records used by the causal maps keep the
same row and initial-array independence as the coordinate records. -/
theorem rowContinuousVectorDrivers_contract
    {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) (initial : Ω → Z) (N : ℕ)
    (B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (β : ∀ n, Fin (n+1) → Ω → C(ℝ≥0,ℝ))
    (hB : ∀ (i : Fin (N+1)) (j : Fin (i.val+1)) t, Measurable (B i.val j t))
    (hβ : ∀ (i : Fin (N+1)) (j : Fin (i.val+1)), ∀ᵐ ω ∂μ, ∀ t,
      β i.val j ω t = B i.val j t ω)
    (hInd : iIndepFun (fun (p : Σ i : Fin (N+1), Fin (i.val+1)) ω t => B p.1.val p.2 t ω) μ)
    (hInit : IndepFun initial (fun ω (p : Σ i : Fin (N+1), Fin (i.val+1)) t =>
      B p.1.val p.2 t ω) μ) :
    let noise (n : ℕ) (ω : Ω) : C(ℝ≥0,Fin (n+1) → ℝ) :=
      ContinuousMap.pi (fun i => β n i ω)
    (∀ i : Fin (N+1), AEMeasurable (noise i.val) μ) ∧
    iIndepFun (fun (i : Fin (N+1)) => noise i.val) μ ∧
    IndepFun initial (fun ω (i : Fin (N+1)) => noise i.val ω) μ ∧
    (∀ i : Fin (N+1), ∀ᵐ ω ∂μ, ∀ t, noise i.val ω t = reflectedRowDriver (B i.val) t ω) ∧
    iIndepFun (fun (p : Σ i : Fin (N+1), Fin (i.val+1)) => β p.1.val p.2) μ := by
  obtain ⟨hm,hInd',hInit',hCoord⟩ := rowContinuousDrivers_contract μ initial N B β hB hβ hInd hInit
  refine ⟨fun i => measurable_mergeContinuousDrivers.comp_aemeasurable (hm i),
    hInd'.comp (fun _ => ContinuousMap.pi) (fun _ => measurable_mergeContinuousDrivers),
    hInit'.comp measurable_id (Measurable.of_eval fun i =>
      measurable_mergeContinuousDrivers.comp (measurable_pi_apply i)),?_,hCoord⟩
  intro i
  filter_upwards [ae_all_iff.mpr (hβ i)] with ω hω t
  exact funext fun j => hω j t

end InterlacingDiffusions.Stochastic.ScalarStartLaw
