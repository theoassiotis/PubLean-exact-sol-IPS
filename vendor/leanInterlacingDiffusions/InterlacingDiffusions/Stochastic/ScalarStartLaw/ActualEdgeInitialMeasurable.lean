module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarHigherSource
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Actual terminal measurability for signed compact edge actions. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

theorem measurable_edgeLower_positive {I : Set ℝ} (hI : MeasurableSet I)
    (p : ℝ → ℝ → ℝ → ℝ) (m : ℤ) (hm : 0<m) (t x : ℝ)
    (hp : Measurable (p t x)) : Measurable (edgeLowerScalarEntry I p m t x) := by
  let d := (m-1).toNat
  let A : Set (ℝ×ℝ) := {q | q.2∈I ∧ q.2≤q.1}
  let G : ℝ×ℝ → ℝ := A.indicator (fun q => (q.1-q.2)^d/(d.factorial:ℝ)*p t x q.2)
  have hA : MeasurableSet A := (hI.preimage measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)
  have hG : Measurable G := ((by fun_prop : Continuous (fun q : ℝ×ℝ => (q.1-q.2)^d/(d.factorial:ℝ))).measurable.mul
    (hp.comp measurable_snd)).indicator hA
  have hh := hG.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  convert hh.measurable using 1
  funext y
  rw [edgeLowerScalarEntry,ite_eq_left hm,← integral_indicator (hI.inter measurableSet_Iic)]
  rfl

theorem measurable_edgeUpper_positive {I : Set ℝ} (hI : MeasurableSet I)
    (p : ℝ → ℝ → ℝ → ℝ) (m : ℤ) (hm : 0<m) (t x : ℝ)
    (hp : Measurable (p t x)) : Measurable (edgeUpperScalarEntry I p m t x) := by
  let d := (m-1).toNat
  let A : Set (ℝ×ℝ) := {q | q.2∈I ∧ q.1≤q.2}
  let G : ℝ×ℝ → ℝ := A.indicator (fun q => (q.1-q.2)^d/(d.factorial:ℝ)*p t x q.2)
  have hA : MeasurableSet A := (hI.preimage measurable_snd).inter
    (measurableSet_le measurable_fst measurable_snd)
  have hG : Measurable G := ((by fun_prop : Continuous (fun q : ℝ×ℝ => (q.1-q.2)^d/(d.factorial:ℝ))).measurable.mul
    (hp.comp measurable_snd)).indicator hA
  have hh := hG.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  convert hh.neg.measurable using 1
  funext y
  rw [edgeUpperScalarEntry,ite_eq_left hm,← integral_indicator (hI.inter measurableSet_Ici)]
  rfl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (haS : ContDiffOn ℝ ∞ a I) (hbS : ContDiffOn ℝ ∞ b I)
  (hNull : ∀N : Set Ω,P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c∈I) {k : ℝ} (hk : 0<k)

include haS hbS

theorem actualEdge_entries_aestronglyMeasurable_terminal
    {N : ℕ} (μ : Measure (Fin N → ℝ)) {W : Set (Fin N → ℝ)} (hW : MeasurableSet W)
    {v w : ℝ} (hchart : Icc v w⊆I) (hKW : W⊆Set.univ.pi (fun _ : Fin N => Icc v w))
    (x : I) (t : ℝ≥0) (ht : 0<t) (m : ℤ) (j : Fin N) :
    let p := fun r : ℝ => actualLifetimeRegularDensity F R hNull hc hk (Real.toNNReal r)
    AEStronglyMeasurable (fun z => edgeLowerScalarEntry I p m t x.val (z j)) (μ.restrict W) ∧
    AEStronglyMeasurable (fun z => edgeUpperScalarEntry I p m t x.val (z j)) (μ.restrict W) := by
  let p := fun r : ℝ => actualLifetimeRegularDensity F R hNull hc hk (Real.toNNReal r)
  by_cases hm : 0<m
  · have hp : Measurable (p t x.val) := by
      simpa only [p,Real.toNNReal_coe,Function.comp_def] using
        (actualLifetimeRegularDensity_measurable F R hNull hc hk).comp
          (measurable_const.prodMk measurable_id : Measurable (fun z : ℝ => ((x,⟨t,ht⟩),z)))
    exact ⟨((measurable_edgeLower_positive R.isOpen.measurableSet p m hm t x.val hp).comp
      (measurable_pi_apply j)).aestronglyMeasurable,
      ((measurable_edgeUpper_positive R.isOpen.measurableSet p m hm t x.val hp).comp
      (measurable_pi_apply j)).aestronglyMeasurable⟩
  · let K := Set.univ.pi (fun _ : Fin N => Icc v w)
    have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    have hcont := (edgeHigher_contDiffOn_iteratedDeriv R.isOpen
      (actualLifetimeRegularDensity_contDiffOn_terminal_of_smooth F R hNull hc hk haS hbS ht x)
      (-m).toNat).continuousOn
    have hcK : ContinuousOn (fun z : Fin N → ℝ =>
        iteratedDeriv (-m).toNat (actualLifetimeRegularDensity F R hNull hc hk t x.val) (z j)) K :=
      hcont.comp (continuous_apply j).continuousOn (fun z hz => hchart (Set.mem_univ_pi.mp hz j))
    have hAE := hcK.aestronglyMeasurable_of_subset_isCompact hK hW hKW (μ := μ)
    simpa only [p,edgeLowerScalarEntry,edgeUpperScalarEntry,ite_eq_right hm,Real.toNNReal_coe] using
      (And.intro hAE hAE)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
