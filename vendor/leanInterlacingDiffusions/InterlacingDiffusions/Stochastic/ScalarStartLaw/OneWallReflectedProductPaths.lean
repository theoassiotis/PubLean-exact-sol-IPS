module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallIndependence
public import Mathlib.Probability.Independence.Basic
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedPath

/-! Actual deterministic-start reflected prefixes preserve the group
independence of their whole Brownian drivers. This supplies independent
terminal/path inputs for a reflected coalescing construction; it does not
assert the separate joint collision-time restart law or determinant sign. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open MatrixBougerol.RelativeNullAugmentation
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem iIndep_relativeCompletions
    {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {m : ι → MeasurableSpace Ω} (h : iIndep m P) :
    iIndep (fun i => relativeCompletion P (m i)) P := by
  classical
  rw [iIndep_iff]
  intro s f hf
  have hRep (i : ι) : ∃ g : Set Ω, MeasurableSet[m i] g ∧
      (i ∈ s → f i =ᵐ[P] g) := by
    by_cases hi : i ∈ s
    · obtain ⟨_,g,hg,he⟩ := hf i hi
      exact ⟨g,hg,fun _ => he⟩
    · exact ⟨∅,@MeasurableSet.empty Ω (m i),fun h => (hi h).elim⟩
  choose g hg he using hRep
  calc
    P (⋂ i ∈ s, f i) = P (⋂ i ∈ s, g i) :=
      measure_congr (EventuallyEqSet.biInter s.finite_toSet he)
    _ = ∏ i ∈ s, P (g i) := h.meas_biInter (fun i _ => hg i)
    _ = ∏ i ∈ s, P (f i) := Finset.prod_congr rfl fun i hi => (measure_congr (he i hi)).symm

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] [P.IsComplete]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {hσ : Continuous σ} {l u : ℝ} {T : ℝ≥0} {x : ι → ℝ}
  (X : ∀ i, FixedWallPicardPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
    σ b hσ l u T (fun _ => x i))
  (hb : Continuous b) (hlu : l < u)
  (hPaths : iIndepFun (fun i ω t => B i t ω) P)

include hb hlu hPaths in
/-- Actual constructed reflected whole prefixes are jointly independent,
not merely pairwise independent, when their Brownian drivers are. -/
theorem fixedWallPicardPrefixes_iIndepFun :
    iIndepFun (fun i ω t => (X i).solution.path (min t T) ω) P := by
  rw [iIndepFun_iff_iIndep] at hPaths ⊢
  exact iIndep_of_iIndep_of_le (iIndep_relativeCompletions hPaths)
    (fun i => (fixedWallPicardPrefix_measurable_brownian_completion (X i) hb hlu).comap_le)

include hb hlu hPaths in
/-- The literal finite whole-prefix law is the product of its actual
marginals. The path coordinate space carries its evaluation sigma algebra. -/
theorem fixedWallPicardPrefixes_product_pathLaw [Fintype ι] :
    Measure.map (fun ω i t => (X i).solution.path (min t T) ω) P =
      Measure.pi (fun i => Measure.map (fun ω t => (X i).solution.path (min t T) ω) P) := by
  exact (fixedWallPicardPrefixes_iIndepFun X hb hlu hPaths).map_fun_eq_pi_map
    (fun i => (Measurable.of_eval fun t =>
      (((X i).solution.adapted (min t T)).mono (ℱ.le _)).measurable).aemeasurable)

include hb hlu hPaths in
/-- Any measurable coordinate readouts of the actual reflected prefixes
have the corresponding product law; a measurable artificial-end absorption
readout may be used here without altering the physical reflection. -/
theorem fixedWallPicardPrefixes_product_readoutLaw [Fintype ι]
    {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
    (f : ∀ i, (ℝ≥0 → ℝ) → A i) (hf : ∀ i, Measurable (f i)) :
    Measure.map (fun ω i => f i (fun t => (X i).solution.path (min t T) ω)) P =
      Measure.pi (fun i => Measure.map (fun ω => f i (fun t => (X i).solution.path (min t T) ω)) P) := by
  exact ((fixedWallPicardPrefixes_iIndepFun X hb hlu hPaths).comp f hf).map_fun_eq_pi_map
    (fun i => ((hf i).comp (Measurable.of_eval fun t =>
      (((X i).solution.adapted (min t T)).mono (ℱ.le _)).measurable)).aemeasurable)

/-- The genuine continuous capped reflected path, retaining its actual
sample and both endpoint regulators before the cap. -/
def fixedWallPicardPrefixes_continuousPaths (i : ι) (ω : Ω) : ContinuousMap ℝ≥0 ℝ :=
  ⟨fun t => (X i).solution.path (min t T) ω,
    ((X i).continuous_path ω).comp (continuous_id.min continuous_const)⟩

include hb hlu hPaths in
/-- Group independence also holds on the Borel space of genuine continuous
paths, allowing the existing measurable compact-absorption operator. -/
theorem fixedWallPicardPrefixes_iIndep_continuousPaths :
    iIndepFun (fixedWallPicardPrefixes_continuousPaths X) P := by
  rw [iIndepFun_iff_iIndep] at hPaths ⊢
  apply iIndep_of_iIndep_of_le (iIndep_relativeCompletions hPaths)
  intro i
  have hMeas := fixedWallPicardPrefix_measurable_brownian_completion (X i) hb hlu
  let : MeasurableSpace Ω := relativeCompletion P
    (MeasurableSpace.comap (fun ω t => B i t ω) inferInstance)
  apply Measurable.comap_le
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_pi_apply t).comp hMeas

include hb hlu hPaths in
/-- Exact product law for arbitrary measurable readouts of the actual
continuous reflected paths, including stopping at an artificial endpoint. -/
theorem fixedWallPicardPrefixes_product_continuousReadoutLaw [Fintype ι]
    {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
    (f : ∀ i, ContinuousMap ℝ≥0 ℝ → A i) (hf : ∀ i, Measurable (f i)) :
    Measure.map (fun ω i => f i (fixedWallPicardPrefixes_continuousPaths X i ω)) P =
      Measure.pi (fun i => Measure.map (fun ω => f i (fixedWallPicardPrefixes_continuousPaths X i ω)) P) := by
  exact ((fixedWallPicardPrefixes_iIndep_continuousPaths X hb hlu hPaths).comp f hf).map_fun_eq_pi_map
    (fun i => ((hf i).comp (ContinuousMap.measurable_iff_eval.mpr fun t =>
      (((X i).solution.adapted (min t T)).mono (ℱ.le _)).measurable)).aemeasurable)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
