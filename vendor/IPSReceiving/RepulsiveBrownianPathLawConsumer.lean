import InterlacingDiffusions.Stochastic.CanonicalBrownianVectorLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import MatrixBougerol.RelativeNullAugmentation

/-! Read an almost surely continuous finite Brownian vector as a genuine
Borel path, preserving its independent coordinates and whole vector law. -/

open Set Filter Function MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw
open MatrixBougerol.RelativeNullAugmentation
open scoped NNReal

noncomputable section
namespace ExactSolIPS

/-- A measurable path-space version of a finite-dimensional stochastic
process with measurable evaluations and almost-sure continuity. -/
theorem exists_measurable_vectorPath_version {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (X : ℝ≥0 → Ω → ι → ℝ)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ᵐ ω ∂μ, Continuous (X · ω)) :
    ∃ Y : Ω → C(ℝ≥0,ι → ℝ), Measurable Y ∧ ∀ᵐ ω ∂μ, ∀ t, Y ω t = X t ω := by
  classical
  obtain ⟨A,hA,hmA,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  have hGood (ω : Ω) (hw : ω ∉ A) : Continuous (X · ω) := not_not.mp (fun h => hw (hA h))
  let Y (ω : Ω) : C(ℝ≥0,ι → ℝ) := if hw : ω ∈ A then 0 else ⟨fun t => X t ω,hGood ω hw⟩
  refine ⟨Y,ContinuousMap.measurable_iff_eval.mpr ?_,?_⟩
  · intro t
    have hRead : (fun ω => Y ω t) = A.piecewise (fun _ => 0) (X t) := by
      funext ω
      by_cases h : ω ∈ A <;> simp [Y,h]
    rw [hRead]
    exact measurable_const.piecewise hmA (hm t)
  · have hAE : ∀ᵐ ω ∂μ, ω ∉ A := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using hnull
    filter_upwards [hAE] with ω hw t
    simp [Y,hw]

/-- Independence of the coordinate paths is invariant under storing them
as continuous maps with their Borel structure. -/
theorem iIndepFun_brownianVectorCoordinate_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (B : Ω → C(ℝ≥0,ι → ℝ)) :
    iIndepFun (fun i => brownianVectorCoordinate i ∘ B) μ ↔
      iIndepFun (fun i ω t => B ω t i) μ := by
  rw [iIndepFun_iff_iIndep,iIndepFun_iff_iIndep]
  have hComap (i : ι) : MeasurableSpace.comap (brownianVectorCoordinate i ∘ B) inferInstance =
      MeasurableSpace.comap (fun ω t => B ω t i) inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,MeasurableSpace.pi,MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    rfl
  simp only [hComap]

/-- A genuine Borel Brownian driver path on the original sample space. Its
trajectory agrees simultaneously at all times with the supplied process. -/
theorem exists_brownianVectorPath_version {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (B : ι → ℝ≥0 → Ω → ℝ) (hm : ∀ i t, Measurable (B i t))
    (hBrown : ∀ i, IsBrownianReal (B i) μ) (hInd : iIndepFun (fun i ω t => B i t ω) μ) :
    ∃ D : Ω → C(ℝ≥0,ι → ℝ), Measurable D ∧ (∀ᵐ ω ∂μ, ∀ t i, D ω t i = B i t ω) ∧
      (∀ i, IsBrownianReal (fun t ω => D ω t i) μ) ∧ iIndepFun (fun i => brownianVectorCoordinate i ∘ D) μ := by
  obtain ⟨D,hD,he⟩ := exists_measurable_vectorPath_version (fun t ω i => B i t ω)
    (fun t => Measurable.of_eval fun i => hm i t) (by
      filter_upwards [ae_all_iff.mpr fun i => (hBrown i).cont] with ω hh
      exact continuous_pi hh)
  refine ⟨D,hD,he.mono (fun ω hw t i => congrFun (hw t) i),fun i => ?_,?_⟩
  · exact ⟨(hBrown i).toIsPreBrownianReal.congr (fun t => he.mono fun ω hw => (congrFun (hw t) i).symm),
      Eventually.of_forall fun ω => (continuous_apply i).comp (D ω).continuous⟩
  · apply (iIndepFun_brownianVectorCoordinate_iff D).2
    exact hInd.congr fun i => he.mono fun ω hw => funext fun t => (congrFun (hw t) i).symm

/-- The vector process is adapted whenever each of its coordinates is. -/
theorem stronglyAdapted_driverVector {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {F : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, StronglyAdapted F (B i)) : StronglyAdapted F (fun t ω i => B i t ω) := by
  intro t
  exact (@Measurable.of_eval Ω ι _ (F t) _ _ fun i => (hB i t).measurable).stronglyMeasurable

/-- The natural filtration of the vector collects exactly its past
observations. -/
theorem naturalDriverFiltration_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ι → ℝ} (hWa : StronglyAdapted F W) :
    Filtration.natural W (fun t => (hWa t).mono (F.le t)) ≤ F := by
  intro t
  exact iSup₂_le fun s hst => (hWa s).measurable.mono (F.mono hst) le_rfl |>.comap_le

/-- A stopped path version is measurable in the augmented past at its
stopping horizon. The version agrees with the supplied process on one
event for all times. -/
theorem measurable_driverPathPrefix {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {μ : Measure Ω} {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ι → ℝ}
    (hWa : StronglyAdapted F W) {B : Ω → C(ℝ≥0,ι → ℝ)} (hB : Measurable B)
    (hSame : ∀ᵐ ω ∂μ, ∀ t, B ω t = W t ω) (T : ℝ≥0)
    (cut : C(ℝ≥0,ι → ℝ) → C(ℝ≥0,ι → ℝ)) (hCut : ∀ p s, cut p s = p (min s T)) :
    Measurable[(relativeFiltration μ F) T] (fun ω => cut (B ω)) := by
  refine (@ContinuousMap.measurable_iff_eval ℝ≥0 (ι → ℝ) _ _ _ _ _ _ _ _ Ω
    ((relativeFiltration μ F) T) (fun ω => cut (B ω))).mpr ?_
  intro s
  have hRead (ω : Ω) : cut (B ω) s = B ω (min s T) := hCut _ _
  simp only [hRead]
  exact measurable_of_ae_eq (mΩ := mΩ) μ (F T) ((ContinuousMap.measurable_eval (min s T)).comp hB)
    ((hWa (min s T)).measurable.mono (F.mono (min_le_right s T)) le_rfl)
    (hSame.mono fun ω hw => hw (min s T))

#print axioms exists_brownianVectorPath_version
#print axioms brownianVector_map_eq_of_coordinate_paths
#print axioms measurable_driverPathPrefix

end ExactSolIPS
