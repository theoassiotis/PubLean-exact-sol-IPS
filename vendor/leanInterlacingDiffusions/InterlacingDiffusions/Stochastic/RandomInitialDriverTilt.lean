module

public import InterlacingDiffusions.Kernel.KilledDoobYObservable
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltLikelihood

/-! Finite-horizon invariance of all upper Brownian drivers under the
autonomous lower input tilt. The increment condition is checked for the
whole common past and is stable under the original null augmentation. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InterlacingDiffusions.Stochastic

/-- The data supplied by a lower-only change of probability law for the
upper Brownian path vector. -/
structure BrownianVectorTilt {Ω ι C : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace C]
    (P Q : Measure Ω) (B : ι → ℝ≥0 → Ω → ℝ) (input : Ω → C)
    (ℱ : Filtration ℝ≥0 mΩ) : Prop where
  absolutelyContinuous : Q ≪ P
  pathLaw : Q.map (fun ω t i => B i t ω) = P.map (fun ω t i => B i t ω)
  indep_input : IndepFun (fun ω t i => B i t ω) input Q
  brownian : ∀ i, IsBrownianReal (B i) Q
  adapted : ∀ i, StronglyAdapted ℱ (B i)
  vector_increment_indep : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) Q

variable {Ω ι C : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace C]

/-- The upper driver vector is independent of every observation in the
null-augmented lower input sigma-algebra under the tilted law. -/
theorem BrownianVectorTilt.indep_autonomous_observation {E : Type*} [MeasurableSpace E]
    {P Q : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ} {input : Ω → C}
    {ℱ : Filtration ℝ≥0 mΩ} (D : BrownianVectorTilt P Q B input ℱ)
    (Z : Ω → E) (hZ : EventuallyMeasurable (MeasurableSpace.comap input inferInstance) (ae P) Z) :
    IndepFun (fun ω t i => B i t ω) Z Q :=
  indep_of_indep_of_le_right
    (indep_nullAugmentation_of_absolutelyContinuous D.absolutelyContinuous _ _ D.indep_input)
    hZ.comap_le

/-- In particular, the upper drivers are independent of the entire tilted
lower path, including all its time evaluations jointly. -/
theorem BrownianVectorTilt.indep_autonomous_path {E : Type*} [MeasurableSpace E]
    {P Q : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ} {input : Ω → C}
    {ℱ ℱY : Filtration ℝ≥0 mΩ} (D : BrownianVectorTilt P Q B input ℱ)
    (Y : ℝ≥0 → Ω → E) (hY : ∀ t, Measurable[ℱY t] (Y t))
    (hYℱ : ∀ t, ℱY t ≤ eventuallyMeasurableSpace
      (MeasurableSpace.comap input inferInstance) (ae P)) :
    IndepFun (fun ω t i => B i t ω) (fun ω t => Y t ω) Q := by
  apply D.indep_autonomous_observation
  let : MeasurableSpace Ω := eventuallyMeasurableSpace (MeasurableSpace.comap input inferInstance) (ae P)
  exact Measurable.of_eval fun t => (hY t).mono (hYℱ t) le_rfl

/-- The original mutual independence of a finite family of driver paths
follows under the tilt from preservation of the full driver law. -/
theorem BrownianVectorTilt.iIndepFun_paths [Fintype ι]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ι → ℝ≥0 → Ω → ℝ} {input : Ω → C}
    {ℱ : Filtration ℝ≥0 mΩ} (D : BrownianVectorTilt P Q B input ℱ)
    (hOrig : iIndepFun (fun i ω t => B i t ω) P) :
    iIndepFun (fun i ω t => B i t ω) Q := by
  let V (ω : Ω) (t : ℝ≥0) (i : ι) := B i t ω
  have hBm (i : ι) (t : ℝ≥0) : Measurable (B i t) :=
    ((D.adapted i t).mono (ℱ.le t)).measurable
  have hV : Measurable V := Measurable.of_eval fun t => Measurable.of_eval fun i => hBm i t
  have hm (i : ι) : Measurable (fun ω t => B i t ω) := Measurable.of_eval (hBm i)
  have hmap (i : ι) : Q.map (fun ω t => B i t ω) = P.map (fun ω t => B i t ω) := by
    let R (g : ℝ≥0 → ι → ℝ) (t : ℝ≥0) := g t i
    have hR : Measurable R :=
      Measurable.of_eval fun t => (measurable_pi_apply i).comp (measurable_pi_apply t)
    change Q.map (R ∘ V) = P.map (R ∘ V)
    rw [← Measure.map_map hR hV, D.pathLaw, Measure.map_map hR hV]
  have hJoint : Q.map (fun ω i t => B i t ω) = P.map (fun ω i t => B i t ω) := by
    let R (g : ℝ≥0 → ι → ℝ) (i : ι) (t : ℝ≥0) := g t i
    have hR : Measurable R := Measurable.of_eval fun i => Measurable.of_eval fun t =>
      (measurable_pi_apply i).comp (measurable_pi_apply t)
    change Q.map (R ∘ V) = P.map (R ∘ V)
    rw [← Measure.map_map hR hV, D.pathLaw, Measure.map_map hR hV]
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).2
  rw [hJoint, hOrig.map_fun_eq_pi_map (fun i => (hm i).aemeasurable)]
  exact congrArg Measure.pi (funext fun i => (hmap i).symm)

/-- Each coordinate increment is independent of the common filtration. -/
theorem BrownianVectorTilt.coordinate_increment_indep
    {P Q : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ} {input : Ω → C}
    {ℱ : Filtration ℝ≥0 mΩ} (D : BrownianVectorTilt P Q B input ℱ)
    (i : ι) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) Q :=
  indep_of_indep_of_le_left (D.vector_increment_indep s t hst) <|
    MeasurableSpace.comap_le_comap_of_eq_comp (fun x : ι → ℝ => x i)
      (measurable_pi_apply i) rfl

/-- A pair of increments is jointly independent of the common filtration,
as needed for the same-law comparison of vector stochastic integrals. -/
theorem BrownianVectorTilt.pair_increment_indep
    {P Q : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ} {input : Ω → C}
    {ℱ : Filtration ℝ≥0 mΩ} (D : BrownianVectorTilt P Q B input ℱ)
    (i j : ι) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω))
      inferInstance) (ℱ s) Q :=
  indep_of_indep_of_le_left (D.vector_increment_indep s t hst) <|
    MeasurableSpace.comap_le_comap_of_eq_comp (fun x : ι → ℝ => (x i,x j))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) rfl

/-- The full driver path law also preserves any original cross-coordinate
increment independence. -/
theorem BrownianVectorTilt.cross_increment_indep
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ι → ℝ≥0 → Ω → ℝ} {input : Ω → C}
    {ℱ : Filtration ℝ≥0 mΩ} (D : BrownianVectorTilt P Q B input ℱ)
    (i j : ι) (s t : ℝ≥0)
    (hOrig : IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P) :
    IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) Q := by
  have hBm : Measurable (fun ω t i => B i t ω) :=
    Measurable.of_eval fun u => Measurable.of_eval fun k => ((D.adapted k u).mono (ℱ.le u)).measurable
  have hEval (u : ℝ≥0) (k : ι) : Measurable (fun x : ℝ≥0 → ι → ℝ => x u k) :=
    (measurable_pi_apply k).comp (measurable_pi_apply u)
  have hInc (k : ι) : Measurable (fun x : ℝ≥0 → ι → ℝ => x t k - x s k) :=
    (hEval t k).sub (hEval s k)
  exact indepFun_functionals_of_map_eq P Q _ hBm D.pathLaw _ _ (hInc i) (hInc j) hOrig

/-- A probability defined by a density in the autonomous input leaves the
whole upper Brownian vector unchanged and preserves its future increments
against the upper past enlarged by the full autonomous input. The same is
therefore true in the original common filtration with all its P-null events. -/
theorem brownianVectorTilt_of_independent_input
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (B : ι → ℝ≥0 → Ω → ℝ) (input : Ω → C)
    (ℱ : Filtration ℝ≥0 mΩ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBa : ∀ i, StronglyAdapted ℱ (B i)) (hInput : Measurable input)
    (hInd : IndepFun (fun ω t i => B i t ω) input P)
    (hInc : ∀ s t : ℝ≥0, s ≤ t →
      IndepFun (fun ω i => B i t ω - B i s ω) (fun ω (u : Iic s) i => B i u ω) P)
    (hPast : ∀ s : ℝ≥0, ℱ s ≤ MeasurableSpace.comap
      (fun ω => ((fun (u : Iic s) i => B i u ω), input ω)) inferInstance)
    (w : C → ℝ≥0∞) (hw : Measurable w) (hQ : Q = P.withDensity (w ∘ input)) :
    BrownianVectorTilt P Q B input (nullAugmentedFiltration ℱ P) := by
  let V (ω : Ω) (t : ℝ≥0) (i : ι) := B i t ω
  have hV : Measurable V :=
    Measurable.of_eval fun t => Measurable.of_eval fun i => ((hBa i t).mono (ℱ.le t)).measurable
  obtain ⟨hLaw, hIndQ⟩ := map_driver_eq_of_probability_Y_observable_tilt
    P Q V input hV hInput w hw hInd hQ
  have hac : Q ≪ P := hQ ▸ withDensity_absolutelyContinuous P _
  refine ⟨hac, hLaw, hIndQ, ?_, fun i => stronglyAdapted_nullAugmentedFiltration ℱ P (B i) (hBa i), ?_⟩
  · intro i
    have hm : Measurable (fun x : ℝ≥0 → ι → ℝ => fun t => x t i) :=
      Measurable.of_eval fun t => (measurable_pi_apply i).comp (measurable_pi_apply t)
    apply isBrownianReal_of_path_law P Q (B i) (hm.comp hV) (hB i) hac
    exact (Measure.map_map hm hV).symm.trans ((congrArg (Measure.map _) hLaw).trans
      (Measure.map_map hm hV))
  · intro s t hst
    let F (x : ℝ≥0 → ι → ℝ) (i : ι) := x t i - x s i
    let G (x : ℝ≥0 → ι → ℝ) (u : Iic s) := x u
    have hEval (u : ℝ≥0) (i : ι) : Measurable (fun x : ℝ≥0 → ι → ℝ => x u i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply u)
    have hF : Measurable F :=
      Measurable.of_eval fun i => (hEval t i).sub (hEval s i)
    have hG : Measurable G := Measurable.of_eval fun u => measurable_pi_apply (u : ℝ≥0)
    have hFG := indepFun_functionals_of_map_eq P Q V hV hLaw F G hF hG (hInc s t hst)
    have hAll : IndepFun (F ∘ V) (fun ω => (G (V ω), input ω)) Q := by
      apply indepFun_pair_of_indep_blocks Q _ _ input (hF.comp hV) (hG.comp hV) hInput hFG
      exact hIndQ.comp (hF.prodMk hG) measurable_id
    exact indep_nullAugmentation_of_absolutelyContinuous hac _ _
      (indep_of_indep_of_le_right hAll (hPast s))

end InterlacingDiffusions.Stochastic
