module

public import InfiniteDyson.CountableBrownianBasis
public import InfiniteDyson.Wiener.ScalarBrownianConstruction

/-! A scalar Wiener probability law on continuous nonnegative-time paths.
The Gaussian extension and continuous modification use `InfiniteDyson.Wiener.ScalarBrownianConstruction`.
A measurable default on an exceptional set yields continuous maps without changing
any finite-dimensional distribution. -/


@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace InfiniteDyson

theorem exists_measurable_continuousMap_version
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    ∃ g : Ω → C(ℝ≥0, ℝ), Measurable g ∧ (∀ᵐ ω ∂P, ∀ t, g ω t = B t ω) := by
  classical
  obtain ⟨S, hSae, hSm, hSc⟩ := hc.exists_measurable_mem
  let g : Ω → C(ℝ≥0, ℝ) := fun ω =>
    if hω : ω ∈ S then ⟨fun t => B t ω, hSc ω hω⟩ else 0
  have hg : Measurable g := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have heval : (fun ω => g ω t) = fun ω => if ω ∈ S then B t ω else 0 := by
      funext ω
      by_cases hω : ω ∈ S <;> simp [g, hω]
    rw [heval]
    exact Measurable.ite hSm (hm t) measurable_const
  refine ⟨g, hg, ?_⟩
  filter_upwards [hSae] with ω hω
  intro t
  dsimp only [g]
  rw [dite_eq_left hω]
  rfl

theorem exists_wienerLaw_of_measurable_brownian
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∃ μ : Measure C(ℝ≥0, ℝ), IsProbabilityMeasure μ ∧
      IsBrownianReal (fun t (ω : C(ℝ≥0, ℝ)) => ω t) μ := by
  obtain ⟨g, hg, heq⟩ := exists_measurable_continuousMap_version B hm hB.cont
  have hW : IsBrownianReal (fun t ω => g ω t) P :=
    ⟨hB.toIsPreBrownianReal.congr (fun t => heq.mono fun ω hω => (hω t).symm),
      Eventually.of_forall fun ω => (g ω).continuous⟩
  have hmap : HasLaw g (P.map g) P := hasLaw_map hg.aemeasurable
  refine ⟨P.map g, hmap.isProbabilityMeasure_iff.mp inferInstance, ?_⟩
  refine { hasLaw := ?_, cont := Eventually.of_forall fun ω => ω.continuous }
  intro I
  have hEval : Measurable (fun ω : C(ℝ≥0, ℝ) => fun i : I => ω i) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval (i : ℝ≥0)
  exact HasLaw.comp_of_hasLaw_comp
    (f := fun ω : C(ℝ≥0, ℝ) => fun i : I => ω i)
    hEval.aemeasurable hmap HasLaw.id (hW.hasLaw I)

/-- An unconditional Wiener probability law on continuous paths. -/
theorem exists_scalarWienerLaw :
    ∃ μ : Measure C(Time, ℝ), IsProbabilityMeasure μ ∧
      IsBrownianReal (fun t (ω : C(Time, ℝ)) => ω t) μ := by
  obtain ⟨P, hP, B, hB, hm⟩ :=
    LaguerreGeneral.Internal.ScalarBrownianConstruction.exists_measurable_brownian
  let : IsProbabilityMeasure P := hP
  exact exists_wienerLaw_of_measurable_brownian P B hB hm

/-- The selected scalar Wiener law, with its probability and Brownian contracts below. -/
noncomputable def scalarWienerLaw : Measure C(Time, ℝ) :=
  Classical.choose exists_scalarWienerLaw

instance scalarWienerLaw_isProbabilityMeasure : IsProbabilityMeasure scalarWienerLaw :=
  (Classical.choose_spec exists_scalarWienerLaw).1

theorem scalarWienerLaw_isBrownianReal :
    IsBrownianReal (fun t (ω : C(Time, ℝ)) => ω t) scalarWienerLaw :=
  (Classical.choose_spec exists_scalarWienerLaw).2

/-- The scalar existence obligation of the countable natural Brownian basis is discharged. -/
theorem scalarWienerLaw_countableBrownianFamily :
    BrownianFamily (CountableBrownianBasis.productMeasure scalarWienerLaw)
      CountableBrownianBasis.jointFiltration CountableBrownianBasis.coordinate :=
  CountableBrownianBasis.brownianFamily scalarWienerLaw scalarWienerLaw_isBrownianReal

end InfiniteDyson
