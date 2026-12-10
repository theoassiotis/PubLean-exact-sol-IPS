module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactKilledKMPath
public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorPaths
public import Mathlib.Probability.Kernel.Composition.MapComap

/-! The Borel readout of a compact vector path killed at collision
or at the first coordinate exit. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {n : ℕ}

local notation "Paths" => (Fin n → ContinuousMap ℝ≥0 ℝ)

/-- The path test imposes the literal closed-interval collision check
and strict survival of every compact coordinate. -/
def compactCollisionPathSurvival (l u : ℝ) (H t : ℝ≥0) : Set Paths :=
  (collisionEvent (fun s w i => w i s) t)ᶜ ∩
    {w | ∀ i, t < compactContinuousPathExit l u H (w i)}

theorem measurableSet_compactCollisionPathSurvival (l u : ℝ) (H t : ℝ≥0) :
    MeasurableSet (compactCollisionPathSurvival (n := n) l u H t) := by
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Paths) := Filtration.const ℝ≥0 _ le_rfl
  have ha : StronglyAdapted ℱ (fun s (w : Paths) i => w i s) := by
    intro s
    change StronglyMeasurable (fun w : Paths => fun i => w i s)
    exact (Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)).stronglyMeasurable
  have hc : ∀ w : Paths, Continuous (fun s => fun i => w i s) :=
    fun w => continuous_pi fun i => (w i).continuous
  have hColl : MeasurableSet (collisionEvent (fun s (w : Paths) i => w i s) t) :=
    measurableSet_collisionEvent ℱ _ ha hc t
  exact hColl.compl.inter
    (measurable_prodMk_left (measurableSet_compactJointSurvival l u H))

variable {A : Type*} [MeasurableSpace A]

theorem measurable_compactPath_evaluation (t : ℝ≥0) :
    Measurable (fun w : Paths => fun i => w i t) :=
  Measurable.of_eval (fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))

/-- Restriction of the actual conditional path kernel, followed by
terminal evaluation in the original coordinates. -/
def compactCollisionReadoutKernel (K : Kernel A Paths) (l u : ℝ) (H t : ℝ≥0) :
    Kernel A (Fin n → ℝ) :=
  (K.restrict (measurableSet_compactCollisionPathSurvival l u H t)).map (fun w i => w i t)

theorem compactCollisionReadoutKernel_apply (K : Kernel A Paths) (l u : ℝ)
    (H t : ℝ≥0) (x : A) :
    compactCollisionReadoutKernel K l u H t x =
      Measure.map (fun w i => w i t) ((K x).restrict (compactCollisionPathSurvival l u H t)) := by
  rw [compactCollisionReadoutKernel,Kernel.map_apply _ (measurable_compactPath_evaluation t),
    Kernel.restrict_apply]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Apply the same killed path observation to both sides of a
conditional whole-path law on an earlier event. -/
theorem map_compactCollision_readout_of_pathLaw
    (K : Kernel A Paths) (l u : ℝ) (H t : ℝ≥0) {D : Set Ω}
    (W : Ω → Paths) (hW : Measurable W) (y : Ω → A)
    (hLaw : Measure.map W (P.restrict D) = (Measure.map y (P.restrict D)).bind K) :
    Measure.map (fun ω i => W ω i t)
      (P.restrict (D ∩ W ⁻¹' compactCollisionPathSurvival l u H t)) =
      (Measure.map y (P.restrict D)).bind (compactCollisionReadoutKernel K l u H t) := by
  apply Measure.ext
  intro C hC
  let e : Paths → Fin n → ℝ := fun w i => w i t
  let G : Set Paths := compactCollisionPathSurvival l u H t
  let S := e ⁻¹' C ∩ G
  have he : Measurable e := measurable_compactPath_evaluation t
  have hG : MeasurableSet G := measurableSet_compactCollisionPathSurvival l u H t
  have hS : MeasurableSet S := (he hC).inter hG
  have hLeft : Measure.map (e ∘ W) (P.restrict (D ∩ W ⁻¹' G)) C =
      Measure.map W (P.restrict D) S := by
    rw [Measure.map_apply (he.comp hW) hC, Measure.map_apply hW hS,
      Measure.restrict_apply ((he.comp hW) hC), Measure.restrict_apply (hW hS)]
    congr 1
    ext ω
    change (e (W ω) ∈ C ∧ ω ∈ D ∧ W ω ∈ G) ↔
      (e (W ω) ∈ C ∧ W ω ∈ G) ∧ ω ∈ D
    tauto
  change Measure.map (e ∘ W) (P.restrict (D ∩ W ⁻¹' G)) C = _
  rw [hLeft,hLaw,Measure.bind_apply hS K.measurable.aemeasurable,
    Measure.bind_apply hC (compactCollisionReadoutKernel K l u H t).measurable.aemeasurable]
  apply lintegral_congr
  intro z
  rw [compactCollisionReadoutKernel_apply,Measure.map_apply he hC,Measure.restrict_apply (he hC)]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
