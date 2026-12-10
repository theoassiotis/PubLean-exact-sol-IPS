module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeNonpositiveBackward
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeBackwardDeterminantScalar

/-! The actual nonpositive scalar entries give joint terminal-parameter
jets for both literal edge determinants. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory ContDiff

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)

local notation "p" => actualLifetimeRegularDensityReal F R hNull hanchor hscale

set_option maxHeartbeats 600000 in
/-- The jointly terminal-continuous backward jets for arbitrary terminal
derivatives of the actual Lebesgue transition density. -/
theorem exists_actualLifetimeRegularDensityReal_iteratedTerminal_backward_parametricJets
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) (d : ℕ) :
    ∃ J : Analysis.ParametricC12JetsOn (Ioi (0 : ℝ) ×ˢ I)
      (fun (y : I) t x => iteratedDeriv d (p t x) y.val),
      ∀ (y : I) t, 0 < t → ∀ x ∈ I,
        (J.jets y).time t x = a x * (J.jets y).hessian t x 1 1 +
          b x * (J.jets y).space t x 1 := by
  let U (y : I) (t x : ℝ) := iteratedDeriv d (p t x) y.val
  let W (y : I) (t x : ℝ) := deriv (fun r => U y r x) t
  let e (z : (ℝ × ℝ) × I) : ℝ × ℝ × ℝ := (z.1.1,z.1.2,z.2.val)
  have he : Continuous e :=
    continuous_fst.fst.prodMk (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd))
  have hU₃ : ContinuousOn (fun z : ℝ × ℝ × ℝ => iteratedDeriv d (p z.1 z.2.1) z.2.2)
      (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) := by
    intro z hz
    exact (actualLifetimeRegularDensityReal_iteratedTerminal_continuousAt F R hNull hanchor hscale
      ha hb d (z := z) hz.1 hz.2.1 hz.2.2).continuousWithinAt
  have hW₃ : ContinuousOn (fun z : ℝ × ℝ × ℝ => deriv (fun r =>
      iteratedDeriv d (p r z.2.1) z.2.2) z.1) (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) := by
    intro z hz
    exact (actualLifetimeRegularDensityReal_iteratedTerminal_time_deriv_continuousAt F R hNull
      hanchor hscale ha hb d (z := z) hz.1 hz.2.1 hz.2.2).continuousWithinAt
  have hM : MapsTo e ((Ioi (0 : ℝ) ×ˢ I) ×ˢ (univ : Set I)) (Ioi 0 ×ˢ (I ×ˢ I)) :=
    fun z hz => ⟨hz.1.1,hz.1.2,z.2.prop⟩
  have hUc := hU₃.comp he.continuousOn hM
  have hWc := hW₃.comp he.continuousOn hM
  have hU : ContinuousOn (fun z : (ℝ × ℝ) × I => U z.2 z.1.1 z.1.2)
      ((Ioi (0 : ℝ) ×ˢ I) ×ˢ univ) := by
    refine hUc.congr ?_
    intro z _
    rfl
  have hW : ContinuousOn (fun z : (ℝ × ℝ) × I => W z.2 z.1.1 z.1.2)
      ((Ioi (0 : ℝ) ×ˢ I) ×ˢ univ) := by
    refine hWc.congr ?_
    intro z _
    rfl
  change ∃ J : Analysis.ParametricC12JetsOn (Ioi (0 : ℝ) ×ˢ I) U, ∀ (y : I) t, 0 < t → ∀ x ∈ I,
      (J.jets y).time t x = a x * (J.jets y).hessian t x 1 1 + b x * (J.jets y).space t x 1
  refine exists_scalarBackwardParametricJets R hanchor hscale (U := U) (W := W) hU hW ?_ ?_ ?_
  · intro y t ht x hx
    exact actualLifetimeRegularDensityReal_iteratedTerminal_hasDerivAt_time F R
      hNull hanchor hscale ha hb d ht ⟨x,hx⟩ y
  · intro y t ht
    exact (actualLifetimeRegularDensityReal_iteratedTerminal_backward F R hNull
      hanchor hscale ha hb d ht y).1
  · intro y t ht
    exact (actualLifetimeRegularDensityReal_iteratedTerminal_backward F R hNull
      hanchor hscale ha hb d ht y).2

/-- Fixed-terminal actual backward jets for the common nonpositive entry
of formulas (53) and (57). -/
theorem exists_actualLifetimeRegularDensityReal_iteratedTerminal_backward_jets
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) (d : ℕ) (y : I) :
    ∃ J : Analysis.C12JetsOn (Ioi (0 : ℝ) ×ˢ I) (fun t x => iteratedDeriv d (p t x) y.val),
      ∀ t > 0, ∀ x ∈ I,
        J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1 := by
  obtain ⟨J,hJ⟩ := exists_actualLifetimeRegularDensityReal_iteratedTerminal_backward_parametricJets
    F R hNull hanchor hscale ha hb d
  exact ⟨J.jets y,hJ y⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
