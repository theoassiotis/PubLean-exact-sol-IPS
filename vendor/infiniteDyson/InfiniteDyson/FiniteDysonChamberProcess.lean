module

public import InfiniteDyson.FiniteDysonTransitionUniqueness
public import InfiniteDyson.FiniteDysonLawExistence
public import Mathlib.Data.Finset.Sort

/-! Reindexing between the active integer labels in (1.1) and the strict
chamber, and transferring equality of chamber path laws to configurations. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators

namespace InfiniteDyson

/-- Order the active labels increasingly and read the solution in the chamber. -/
def finiteChamberProcess {Ω : Type*} {I : Finset ℤ} {n : ℕ}
    (X : Particles Ω) (e : Fin n ≃o I) (t : Time) (ω : Ω) : StrictY n :=
  strictDysonState (fun i => X (e i) t ω)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration Time m} {B X : Particles Ω} {β : ℝ}
    {I : Finset ℤ} {x : ℤ → ℝ} {n : ℕ}

theorem FiniteDysonSolution.ae_finiteChamberProcess_val
    (hX : FiniteDysonSolution P ℱ B β I x X) (e : Fin n ≃o I) :
    ∀ᵐ ω ∂P, ∀ t : Time, (finiteChamberProcess X e t ω).val = fun i => X (e i) t ω := by
  filter_upwards [hX.2] with ω hω t
  apply strictDysonState_val
  exact fun i j hij => hω.2.1 t _ _ (e i).property (e j).property (e.strictMono hij)

theorem FiniteDysonSolution.adapted_finiteChamberProcess
    (hX : FiniteDysonSolution P ℱ B β I x X) (e : Fin n ≃o I) :
    Adapted ℱ (finiteChamberProcess X e) := by
  intro t
  have hi (i : Fin n) := hX.1 _ (e i).property t
  let : MeasurableSpace Ω := ℱ t
  exact (measurable_strictDysonState n).comp (Measurable.of_eval hi)

theorem FiniteDysonSolution.ae_finiteChamberProcess_initial
    (hX : FiniteDysonSolution P ℱ B β I x X) (hB : BrownianFamily P ℱ B)
    (e : Fin n ≃o I) :
    ∀ᵐ ω ∂P, finiteChamberProcess X e 0 ω = strictDysonState (fun i => x (e i)) := by
  filter_upwards [hX.2, ae_all_iff.mpr (fun i : Fin n =>
      (hB.1 (e i)).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)] with ω hω hzero
  apply congrArg strictDysonState
  funext i
  have hx := (hω.2.2 (e i) (e i).property 0).2
  simpa [hzero i] using hx

/-- Reading an ordered row as a configuration agrees with its labelled
counting measure, regardless of the finite order isomorphism used. -/
theorem configuration_ofTuple_mass_of_orderIso {I : Finset ℤ}
    (e : Fin n ≃o I) (z : ℤ → ℝ) :
    (Configuration.ofTuple (fun i => z (e i))).mass = countingMeasure I z := by
  change (∑ i : Fin n, Measure.dirac (z (e i))) = ∑ i ∈ I, Measure.dirac (z i)
  calc
    _ = ∑ j : I, Measure.dirac (z j) := Equiv.sum_comp e.toEquiv _
    _ = _ := Finset.sum_coe_sort I (fun j => Measure.dirac (z j))

/-- Push chamber paths to configurations at nonnegative real times. -/
def finiteChamberConfigurationPath (z : Time → StrictY n) (t : ℝ) : Configuration :=
  Configuration.ofTuple (z t.toNNReal).val

theorem measurable_finiteChamberConfigurationPath (n : ℕ) :
    Measurable (@finiteChamberConfigurationPath n) := by
  apply Measurable.of_eval
  intro t
  exact ((Configuration.continuous_ofTuple n).measurable.comp measurable_subtype_coe).comp
    (measurable_pi_apply t.toNNReal)

theorem FiniteDysonSolution.sameLawOn_finiteChamberConfigurationPath
    (hX : FiniteDysonSolution P ℱ B β I x X) (e : Fin n ≃o I)
    (f : Ω → ℝ → Configuration) (hf : Measurable f)
    (hcount : ∀ᵐ ω ∂P, ∀ t : Time, (f ω t).mass = countingMeasure I (fun i => X i t ω)) :
    SameLawOn (Ici (0 : ℝ)) (P.map f)
      ((P.map (fun ω t => finiteChamberProcess X e t ω)).map finiteChamberConfigurationPath) := by
  have hY := hX.adapted_finiteChamberProcess e
  have hpath : Measurable (fun ω t => finiteChamberProcess X e t ω) :=
    Measurable.of_eval fun t => (hY t).mono (ℱ.le t) le_rfl
  have hg := measurable_finiteChamberConfigurationPath n
  intro J hJ
  have hrestrict : Measurable (J.restrict : (ℝ → Configuration) → (J → Configuration)) :=
    Finset.measurable_restrict J
  change Measure.map J.restrict (Measure.map f P) =
    Measure.map J.restrict (Measure.map finiteChamberConfigurationPath
      (Measure.map (fun ω t => finiteChamberProcess X e t ω) P))
  rw [Measure.map_map hrestrict hf, Measure.map_map hg hpath,
    Measure.map_map hrestrict (hg.comp hpath)]
  apply Measure.map_congr
  filter_upwards [hcount, hX.ae_finiteChamberProcess_val e] with ω hc hv
  funext t
  change f ω t.val = finiteChamberConfigurationPath (fun r => finiteChamberProcess X e r ω) t.val
  apply Configuration.ext_mass
  have ht : 0 ≤ (t.val : ℝ) := hJ t.property
  have hfAt := hc t.val.toNNReal
  rw [Real.coe_toNNReal _ ht] at hfAt
  rw [hfAt]
  change _ = (Configuration.ofTuple (finiteChamberProcess X e t.val.toNNReal ω).val).mass
  rw [hv t.val.toNNReal]
  exact (configuration_ofTuple_mass_of_orderIso e (fun i => X i t.val.toNNReal ω)).symm

end InfiniteDyson
