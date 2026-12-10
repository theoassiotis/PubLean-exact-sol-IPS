module

public import InfiniteDyson.Particles
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Tactic

/-! A countable Brownian family, conditional only on a scalar Wiener law on
continuous paths. The filtration is the joint natural filtration. Independence
of whole increment vectors and the whole past is proved by finite cylinders.

The finite independent-pair argument follows the LaguerrePilot module
`FiniteProductBrownianBasis` at ; the extension to infinite products is
proved here using the pinned Mathlib cylinder and infinite-product APIs. -/


@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace InfiniteDyson.CountableBrownianBasis

section IndependentProducts

variable {Ω E G : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace G]
    {P : Measure Ω} [IsProbabilityMeasure P]

/-- Independent pairs on each factor give independent vectors on a finite product. -/
theorem indepFun_finitePi_vectors (κ : Type*) [Fintype κ] {X : Ω → E} {Y : Ω → G}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P) :
    IndepFun (fun ω : κ → Ω => fun i => X (ω i))
      (fun ω : κ → Ω => fun i => Y (ω i)) (Measure.pi fun _ => P) := by
  have hx : Measurable (fun ω : κ → Ω => fun i => X (ω i)) :=
    Measurable.of_eval fun i => hX.comp (measurable_pi_apply i)
  have hy : Measurable (fun ω : κ → Ω => fun i => Y (ω i)) :=
    Measurable.of_eval fun i => hY.comp (measurable_pi_apply i)
  apply (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable).2
  rw [Measure.pi_map_pi (fun _ => hX.aemeasurable),
    Measure.pi_map_pi (fun _ => hY.aemeasurable)]
  calc
    _ = ((Measure.pi fun _ : κ => P).map
        (fun ω i => (X (ω i), Y (ω i)))).map
          (MeasurableEquiv.arrowProdEquivProdArrow E G κ) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = (Measure.pi fun _ : κ => (P.map X).prod (P.map Y)).map
          (MeasurableEquiv.arrowProdEquivProdArrow E G κ) := by
      rw [Measure.pi_map_pi (fun _ => (hX.prodMk hY).aemeasurable),
        hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
    _ = _ := (measurePreserving_arrowProdEquivProdArrow E G κ
      (fun _ => P.map X) (fun _ => P.map Y)).map_eq

/-- Independence pulls back along a measure-preserving map. -/
theorem indepFun_pullback {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ}
    [IsProbabilityMeasure Q] {f : Ξ → Ω} (hf : MeasurePreserving f Q P)
    {X : Ω → E} {Y : Ω → G} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y P) : IndepFun (X ∘ f) (Y ∘ f) Q := by
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (hX.comp hf.measurable).aemeasurable (hY.comp hf.measurable).aemeasurable).2
  have he := hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  rw [← hf.map_eq, Measure.map_map (hX.prodMk hY) hf.measurable,
    Measure.map_map hX hf.measurable, Measure.map_map hY hf.measurable] at he
  exact he

/-- Independent pairs on each factor give independent whole vectors, with no
pairwise-to-joint independence shortcut. Finite cylinders determine the result. -/
theorem indepFun_infinitePi_vectors (ι : Type*) {X : Ω → E} {Y : Ω → G}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P) :
    IndepFun (fun ω : ι → Ω => fun i => X (ω i))
      (fun ω : ι → Ω => fun i => Y (ω i)) (Measure.infinitePi fun _ => P) := by
  classical
  apply IndepFun.process_indepFun_process
    (fun i => hX.comp (measurable_pi_apply i))
    (fun i => hY.comp (measurable_pi_apply i))
  intro I J
  let K := I ∪ J
  have hR : MeasurePreserving K.restrict (Measure.infinitePi fun _ : ι => P)
      (Measure.pi fun _ : K => P) :=
    ⟨by fun_prop, Measure.infinitePi_map_restrict _⟩
  have h := indepFun_pullback hR
    (Measurable.of_eval fun i => hX.comp (measurable_pi_apply i))
    (Measurable.of_eval fun i => hY.comp (measurable_pi_apply i))
    (indepFun_finitePi_vectors K hX hY hXY)
  have hr := h.comp
    (φ := fun x : K → E => fun i : I => x ⟨i.1, Finset.mem_union_left J i.2⟩)
    (ψ := fun x : K → G => fun j : J => x ⟨j.1, Finset.mem_union_right I j.2⟩)
    (by fun_prop) (by fun_prop)
  exact hr

end IndependentProducts

abbrev ScalarPath := C(Time, ℝ)
abbrev Sample := ℤ → ScalarPath

/-- The countable product of the supplied scalar continuous-path law. -/
noncomputable def productMeasure (μ : Measure ScalarPath) : Measure Sample :=
  Measure.infinitePi fun _ : ℤ => μ

instance productMeasure_isProbabilityMeasure (μ : Measure ScalarPath) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (productMeasure μ) := by
  unfold productMeasure
  infer_instance

def coordinate : Particles Sample := fun i t ω => ω i t

def vectorProcess : Time → Sample → ℤ → ℝ := fun t ω i => ω i t

theorem measurable_vectorProcess (t : Time) : Measurable (vectorProcess t) :=
  Measurable.of_eval fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)

/-- The natural filtration of the complete integer-indexed vector process. -/
def jointFiltration : Filtration Time (inferInstance : MeasurableSpace Sample) :=
  Filtration.natural vectorProcess fun t => (measurable_vectorProcess t).stronglyMeasurable

theorem jointFiltration_eq_brownianPast (t : Time) :
    jointFiltration t = brownianPast coordinate t := by
  change (⨆ j, ⨆ (_ : j ≤ t), MeasurableSpace.comap (vectorProcess j) inferInstance) = _
  simp only [brownianPast, iSup_subtype']
  rfl

theorem coordinate_stronglyAdapted (i : ℤ) : StronglyAdapted jointFiltration (coordinate i) := by
  intro t
  exact (continuous_apply i).comp_stronglyMeasurable
    (Filtration.stronglyAdapted_natural
      (fun t => (measurable_vectorProcess t).stronglyMeasurable) t)

/-- Each coordinate has precisely the supplied Brownian law. -/
theorem coordinate_brownian (μ : Measure ScalarPath) [IsProbabilityMeasure μ]
    (hμ : IsBrownianReal (fun t (ω : ScalarPath) => ω t) μ) (i : ℤ) :
    IsBrownianReal (coordinate i) (productMeasure μ) where
  hasLaw I := (hμ.hasLaw I).comp (measurePreserving_eval_infinitePi (fun _ : ℤ => μ) i).hasLaw
  cont := (measurePreserving_eval_infinitePi (fun _ : ℤ => μ) i).quasiMeasurePreserving.ae hμ.cont

/-- The complete increment vector is independent of every coordinate's whole past. -/
theorem increments_indep_past (μ : Measure ScalarPath) [IsProbabilityMeasure μ]
    (hμ : IsBrownianReal (fun t (ω : ScalarPath) => ω t) μ)
    (s t : Time) (hst : s ≤ t) :
    IndepFun (fun ω : Sample => fun i => ω i t - ω i s)
      (fun ω : Sample => fun u : Iic s => fun i => ω i u) (productMeasure μ) := by
  have hm (u : Time) : Measurable (fun ω : ScalarPath => ω u) := ContinuousMap.measurable_eval u
  have hscalar : IndepFun (fun ω : ScalarPath => ω t - ω s)
      (fun ω : ScalarPath => fun u : Iic s => ω u) μ := by
    have h := (hμ.toIsPreBrownianReal.indepFun_shift s).comp
      (measurable_pi_apply (t - s)) measurable_id
    simpa only [Function.comp_def, id_eq, add_tsub_cancel_of_le hst] using h
  have h := indepFun_infinitePi_vectors ℤ ((hm t).sub (hm s))
    (Measurable.of_eval fun _ => hm _) hscalar
  exact h.comp (φ := id) (ψ := fun x : ℤ → Iic s → ℝ => fun u i => x i u)
    measurable_id (by fun_prop)

/-- Conditional on a scalar Wiener law, its integer product satisfies the full
source-facing Brownian-family contract in the joint natural filtration. -/
theorem brownianFamily (μ : Measure ScalarPath) [IsProbabilityMeasure μ]
    (hμ : IsBrownianReal (fun t (ω : ScalarPath) => ω t) μ) :
    BrownianFamily (productMeasure μ) jointFiltration coordinate := by
  refine ⟨fun i => ⟨coordinate_brownian μ hμ i, (coordinate_stronglyAdapted i).adapted⟩, ?_, ?_⟩
  · exact iIndepFun_infinitePi (X := fun _ : ℤ => fun ω : ScalarPath => fun t => ω t)
      (fun _ => Measurable.of_eval fun t => ContinuousMap.measurable_eval t)
  · intro s t hst
    rw [jointFiltration, Filtration.natural_eq_comap]
    exact (increments_indep_past μ hμ s t hst).symm

end InfiniteDyson.CountableBrownianBasis
