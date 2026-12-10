module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedSiegmund

/-! Either reflecting-wall orientation of the actual compact mixed
Siegmund law. Swapping the generators and using interior atomlessness
preserves the inclusive inequalities in both directions. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic

theorem scalar_measureReal_Iic_add_Ici_of_no_atom {α : Type*}
    [LinearOrder α] [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (v : α) (hm : MeasurableSet (Ici v)) (hAtom : μ {v} = 0) :
    μ.real (Iic v) + μ.real (Ici v) = 1 := by
  have h := measureReal_union_add_inter (μ := μ) (s := Iic v) (t := Ici v) hm
  have hz : μ.real ({v} : Set α) = 0 := by rw [measureReal_def,hAtom,ENNReal.toReal_zero]
  rw [Iic_union_Ici,inter_comm (Iic v) (Ici v),Ici_inter_Iic,Icc_self,hz,add_zero,probReal_univ] at h
  exact h.symm

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l u C c x y : ℝ}

theorem ScalarCompactReflectedScaleFamily.mixedPath_aemeasurable_of_regular
    (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hlu : l < u) (hl : l ∈ I) (hu : u ∈ I)
    (j : Bool) (t : ℝ≥0) : AEMeasurable (F.mixedPath j t) P := by
  have hW := R.scalePrimitive_strictMonoOn hc (by norm_num : (0 : ℝ) < 1) hl hu hlu
  obtain ⟨Z,hZm,hZ⟩ := F.exists_mixedPath_measurable_version hW j
  exact (hZm t).aemeasurable.congr (hZ.mono fun _ he => he t)

private theorem mixedPath_cast_drift
    {a b d : ℝ → ℝ} (he : b = d)
    (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c)
    (reflectLower : Bool) (t : ℝ≥0) :
    (he ▸ F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a d I A l x u C c).mixedPath
      reflectLower t = F.mixedPath reflectLower t := by
  cases he
  rfl

/-- The actual compact comparison permits either wall orientation at
every positive time and strict interior starting states. -/
theorem compact_mixed_siegmund_oriented
    (F : ∀ z : Icc l u, ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l z.val u C c)
    (G : ∀ z : Icc l u, ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a
      (fun w => deriv a w - b w) I A l z.val u C c)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ Ioo A C) (hAl : A < l) (hlu : l < u)
    (huC : u < C) (hSeg : Icc A C ⊆ I) (hx : x ∈ Ioo l u) (hy : y ∈ Ioo l u)
    (reflectLower : Bool) {t : ℝ≥0} (ht : 0 < t) :
    (Measure.map ((F ⟨x,Ioo_subset_Icc_self hx⟩).mixedPath reflectLower t) P).real (Iic y) =
      (Measure.map ((G ⟨y,Ioo_subset_Icc_self hy⟩).mixedPath (!reflectLower) t) P).real (Ici x) := by
  cases reflectLower
  · let aX : Icc l u := ⟨x,Ioo_subset_Icc_self hx⟩
    let aY : Icc l u := ⟨y,Ioo_subset_Icc_self hy⟩
    have hInv : b = fun z => deriv a z - (deriv a z - b z) := by
      funext z
      exact (sub_sub_cancel _ _).symm
    let H (z : Icc l u) : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a
        (fun w => deriv a w - (deriv a w - b w)) I A l z.val u C c := hInv ▸ F z
    have hRev := compact_mixed_siegmund G R.dual hc hAl hlu huC hSeg hy hx (H aX) t
    rw [show (H aX).mixedPath false t = (F aX).mixedPath false t from
      mixedPath_cast_drift hInv (F aX) false t] at hRev
    let μ := Measure.map ((F aX).mixedPath false t) P
    let ν := Measure.map ((G aY).mixedPath true t) P
    have hI := (Icc_subset_Icc hAl.le huC.le).trans hSeg
    have hl : l ∈ I := hI ⟨le_rfl,hlu.le⟩
    have hu : u ∈ I := hI ⟨hlu.le,le_rfl⟩
    have hc' : c ∈ I := hSeg (Ioo_subset_Icc_self hc)
    let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
      ((F aX).mixedPath_aemeasurable_of_regular R hc' hlu hl hu false t)).mpr inferInstance
    let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
      ((G aY).mixedPath_aemeasurable_of_regular R.dual hc' hlu hl hu true t)).mpr inferInstance
    have hμ := scalar_measureReal_Iic_add_Ici_of_no_atom μ y measurableSet_Ici
      ((F aX).mixedPath_fixedTime_singleton_zero R hc' hAl hlu huC hSeg false ht hy)
    have hν := scalar_measureReal_Iic_add_Ici_of_no_atom ν x measurableSet_Ici
      ((G aY).mixedPath_fixedTime_singleton_zero R.dual hc' hAl hlu huC hSeg true ht hx)
    change ν.real (Iic x) = μ.real (Ici y) at hRev
    change μ.real (Iic y) = ν.real (Ici x)
    linarith only [hμ,hν,hRev]
  · exact compact_mixed_siegmund F R hc hAl hlu huC hSeg hx hy
      (G ⟨y,Ioo_subset_Icc_self hy⟩) t

end InterlacingDiffusions.Stochastic
