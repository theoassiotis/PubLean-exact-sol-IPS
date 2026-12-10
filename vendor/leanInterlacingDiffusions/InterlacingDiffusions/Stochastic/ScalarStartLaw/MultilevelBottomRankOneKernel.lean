module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomReference
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerTypedYProjection
public import InterlacingDiffusions.Kernel.IndependentTilt

/-! The rank-one Karlin–McGregor kernel is the actual killed scalar
diffusion, on the literal one-particle chamber. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

/-- A one-particle lower killed law used by the source pair theorem
is exactly the scalar interior-lifetime law. -/
theorem actualFellerKMKernel_rankOne (t : ℝ≥0) :
    actualFellerKMKernel (n := 1) F R hNull hc hk t =
      scalarBottomRowKernel (F.interiorTransition R t) := by
  let e := scalarBottomRowEquiv I
  by_cases ht : 0 < t
  · ext1 x
    let v : (Fin 1 → ℝ) → ℝ := fun y => y 0
    have hv : Measurable v := measurable_pi_apply 0
    have he : MeasurableEmbedding (v ∘ (Subtype.val : GTInteriorRow I 0 → GTPhysicalRow 0)) := by
      change MeasurableEmbedding ((Subtype.val : I → ℝ) ∘ e.symm)
      exact (MeasurableEmbedding.subtype_coe R.isOpen.measurableSet).comp e.symm.measurableEmbedding
    have hRight : Measure.map (v ∘ (Subtype.val : GTInteriorRow I 0 → GTPhysicalRow 0))
        (scalarBottomRowKernel (F.interiorTransition R t) x) =
        F.kernel R (e.symm x,t) := by
      rw [scalarBottomRowKernel,Kernel.map_apply _ e.measurable,Kernel.comap_apply,
        Measure.map_map he.measurable e.measurable]
      exact F.interiorTransition_map R (e.symm x) t
    apply he.map_injective
    rw [hRight,← Measure.map_map hv measurable_subtype_coe,
      actualFellerKMKernel_map F R hNull hc hk ht]
    have hOne : strictChamber 1 = univ := by
      ext y
      constructor
      · exact fun _ => mem_univ _
      · intro _ i j hij
        have hh : i = j := by omega
        exact (not_lt_of_ge hh.ge hij).elim
    let w : ℝ → ℝ≥0∞ := fun y =>
      ENNReal.ofReal (actualLifetimeRegularDensity F R hNull hc hk t (e.symm x).val y)
    have hw : Measurable w := Measurable.ennreal_ofReal <|
      (actualLifetimeRegularDensity_measurable F R hNull hc hk).comp
        (measurable_const.prodMk measurable_id :
          Measurable (fun y : ℝ => ((e.symm x, (⟨t,ht⟩ : ScalarPositiveTime)),y)))
    have hDet (y : Fin 1 → ℝ) :
        ENNReal.ofReal (determinantKernel (actualLifetimeRegularDensity F R hNull hc hk t) x.val y) =
          (w ∘ v) y := by
      unfold determinantKernel
      rw [Matrix.det_fin_one]
      rfl
    have hPi : Measure.map v (Measure.pi fun _ : Fin 1 => (volume : Measure ℝ)) = volume := by
      have h := (measurePreserving_funUnique (volume : Measure ℝ) (Fin 1)).map_eq
      change Measure.map (fun z : Fin 1 → ℝ => z default) _ = _ at h
      rw [show (default : Fin 1) = 0 by omega] at h
      exact h
    rw [actualLifetimeRegularKMMeasure,hOne,Measure.restrict_univ,funext hDet,
      map_withDensity_observable _ v w hv hw,hPi]
    exact ((actualLifetimeRegularDensity_properties F R hNull hc hk ht).1 (e.symm x)).2.symm
  · have h₀ : t = 0 := le_antisymm (not_lt.mp ht) bot_le
    rw [h₀,actualFellerKMKernel_zero,F.interiorTransition_zero R]
    ext1 x
    rw [scalarBottomRowKernel,Kernel.map_apply _ e.measurable,Kernel.comap_apply,
      Kernel.id_apply,Kernel.id_apply,Measure.map_dirac' e.measurable,e.apply_symm_apply]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
