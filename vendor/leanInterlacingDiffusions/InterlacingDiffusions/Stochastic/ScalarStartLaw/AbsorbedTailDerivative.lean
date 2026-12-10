module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedTerminalDerivative

/-! Interior threshold differentiation of the full EReal upper tail. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (G : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- A full absorbed upper tail has derivative minus its actual interior
density at each interior threshold. Exterior atoms remain in the tail. -/
theorem hasDerivAt_absorbedLaw_Ici_threshold
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (z : I) {t : ℝ≥0} (ht : 0 < t) (p : ℝ → ℝ)
    (hDensity : G.kernel R (z,t) = volume.withDensity (fun y => ENNReal.ofReal (p y)))
    (hC : ContinuousOn p I) (hn : ∀ x ∈ I, 0 ≤ p x)
    {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (fun y : ℝ => ((G.interior z).absorbedLaw t).real (Ici (y : EReal))) (-p x) x := by
  let μ := (G.interior z).absorbedLaw t
  let : IsProbabilityMeasure μ := (G.interior z).absorbedLaw_probability _
  have hd := G.hasDerivAt_absorbedRealCDF_terminal R hnull z t p hDensity hC hn hx
  apply (hd.const_sub 1).congr_of_eventuallyEq
  filter_upwards [R.isOpen.mem_nhds hx] with y hy
  have hAtom : μ ({(y : EReal)} : Set EReal) = 0 :=
    (G.interior z).absorbedLaw_singleton_interior R hnull ht hy
  have hAtom' : μ.real ({(y : EReal)} : Set EReal) = 0 := by rw [Measure.real,hAtom,ENNReal.toReal_zero]
  have h := measureReal_union_add_inter (μ := μ) (s := Iic (y : EReal)) (t := Ici (y : EReal))
    measurableSet_Ici
  rw [Iic_union_Ici,inter_comm (Iic (y : EReal)) (Ici (y : EReal)),Ici_inter_Iic,Icc_self,hAtom',
    probReal_univ,add_zero] at h
  change μ.real (Ici (y : EReal)) = 1-G.absorbedRealCDF t z.val y
  rw [G.absorbedRealCDF_apply z.property]
  linarith only [h]

/-- A genuine Siegmund upper-tail identity differentiates the literal
source cumulative, without any global boundary or integrability premise
beyond the actual density at the fixed positive-time row. -/
theorem hasDerivAt_of_eqOn_absorbedLaw_Ici
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (z : I) {t : ℝ≥0} (ht : 0 < t) (p : ℝ → ℝ)
    (hDensity : G.kernel R (z,t) = volume.withDensity (fun y => ENNReal.ofReal (p y)))
    (hC : ContinuousOn p I) (hn : ∀ x ∈ I, 0 ≤ p x)
    {U : ℝ → ℝ}
    (hDual : EqOn U (fun y : ℝ => ((G.interior z).absorbedLaw t).real (Ici (y : EReal))) I)
    {x : ℝ} (hx : x ∈ I) :
    HasDerivAt U (-p x) x := by
  apply (G.hasDerivAt_absorbedLaw_Ici_threshold R hnull z ht p hDensity hC hn hx).congr_of_eventuallyEq
  filter_upwards [R.isOpen.mem_nhds hx] with y hy using hDual hy

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
