module

public import InterlacingDiffusions.Stochastic.FiniteIndependentBrownianComplete
public import Mathlib.MeasureTheory.Measure.Prod

/-! Independent initial data on a completed product probability space. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InterlacingDiffusions.Stochastic

/-- Reveal the entire initial parameter at time zero, alongside the original past. -/
def initialProductFiltration {A Ω : Type*} [mA : MeasurableSpace A]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (A × Ω)) where
  seq t := mA.prod (ℱ t)
  mono' := fun _ _ hst => sup_le_sup le_rfl (MeasurableSpace.comap_mono (ℱ.mono hst))
  le' t := sup_le_sup le_rfl (MeasurableSpace.comap_mono (ℱ.le t))

/-- Initial enlargement by an independent product coordinate preserves the
full increment versus past independence, including vector increments. -/
theorem indep_initialProduct {A Ω E : Type*} [mA : MeasurableSpace A]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    (μ : Measure A) [IsProbabilityMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : MeasurableSpace Ω) (hG : G ≤ mΩ) (f : Ω → E) (hf : @Measurable Ω E mΩ _ f)
    (hind : @Indep Ω (MeasurableSpace.comap f inferInstance) G mΩ P) :
    Indep (MeasurableSpace.comap (fun p : A × Ω => f p.2) inferInstance)
      (mA.prod G) (@Measure.prod A Ω mA mΩ μ P) := by
  let : MeasurableSpace Ω := mΩ
  apply (@Indep_iff (A × Ω) _ _ (mA.prod mΩ) (@Measure.prod A Ω mA mΩ μ P)).2
  intro S D hS hD
  obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  have hD' : MeasurableSet D := (sup_le_sup le_rfl (MeasurableSpace.comap_mono hG)) D hD
  have hS' : MeasurableSet ((fun p : A × Ω => f p.2) ⁻¹' U) :=
    (hf.comp measurable_snd) hU
  have hsec (a : A) : MeasurableSet[G] (Prod.mk a ⁻¹' D) :=
    (@measurable_prodMk_left A Ω mA G a) hD
  rw [Measure.prod_apply (hS'.inter hD'), Measure.prod_apply hD']
  have hpre : (fun p : A × Ω => f p.2) ⁻¹' U = Set.univ ×ˢ (f ⁻¹' U) := by ext; simp
  rw [hpre, Measure.prod_prod, measure_univ, one_mul]
  have hm : Measurable fun a : A => P (Prod.mk a ⁻¹' D) := measurable_measure_prodMk_left hD'
  rw [← lintegral_const_mul _ hm]
  apply lintegral_congr
  intro a
  have he : Prod.mk a ⁻¹' (Set.univ ×ˢ (f ⁻¹' U)) = f ⁻¹' U := by
    ext ω
    simp
  rw [preimage_inter, he]
  exact (Indep_iff _ _ _).1 hind _ _ (MeasurableSpace.measurableSet_comap.mpr ⟨U,hU,rfl⟩) (hsec a)

/-- Completed ambient sample space with an independent initial parameter. -/
abbrev InitialProductSpace {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (μ : Measure A) (P : Measure Ω) := NullMeasurableSpace (A × Ω) (μ.prod P)

/-- Time filtration with the initial coordinate and all ambient null events. -/
def initialProductCompleteFiltration {A Ω : Type*} [MeasurableSpace A]
    {mΩ : MeasurableSpace Ω} (μ : Measure A) (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (InitialProductSpace μ P)) :=
  nullAugmentedFiltration (completionFiltration (initialProductFiltration (A := A) ℱ)
    (μ.prod P)) (μ.prod P).completion

theorem initialProductCompleteFiltration_initial_measurable {A Ω : Type*}
    [MeasurableSpace A] {mΩ : MeasurableSpace Ω} (μ : Measure A) (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) :
    Measurable[initialProductCompleteFiltration μ P ℱ 0]
      (fun p : InitialProductSpace μ P => p.1) := by
  have hRaw : Measurable[initialProductFiltration (A := A) ℱ 0]
      (fun p : A × Ω => p.1) := @measurable_fst A Ω _ (ℱ 0)
  have hLe := le_nullAugmentedFiltration
    (completionFiltration (initialProductFiltration (A := A) ℱ) (μ.prod P))
    (μ.prod P).completion 0
  exact hRaw.mono hLe le_rfl

theorem initialProductCompleteFiltration_initial_hasLaw {A Ω : Type*}
    [MeasurableSpace A] [MeasurableSpace Ω] (μ : Measure A) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    HasLaw (fun p : InitialProductSpace μ P => p.1) μ (μ.prod P).completion := by
  have hm : Measurable (fun p : InitialProductSpace μ P => p.1) :=
    measurable_fst.mono (fun _ h => h.nullMeasurableSet) le_rfl
  refine ⟨hm.aemeasurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  change (μ.prod P) (Prod.fst ⁻¹' S) = μ S
  rw [← Measure.map_apply measurable_fst hS, (measurePreserving_fst (μ := μ) (ν := P)).map_eq]

theorem initialProductCompleteFiltration_null_initial {A Ω : Type*}
    [MeasurableSpace A] {mΩ : MeasurableSpace Ω} (μ : Measure A) (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) (N : Set (InitialProductSpace μ P))
    (hN : (μ.prod P).completion N = 0) :
    MeasurableSet[initialProductCompleteFiltration μ P ℱ 0] N :=
  nullAugmentedFiltration_null_initial _ _ N hN

/-- The actual copied drivers stay Brownian and adapted on the enlarged
product basis, with the complete original past. -/
theorem initialProductComplete_brownian {A Ω : Type*} [MeasurableSpace A]
    {mΩ : MeasurableSpace Ω} (μ : Measure A) (P : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B) :
    IsBrownianReal (fun t (p : InitialProductSpace μ P) => B t p.2) (μ.prod P).completion ∧
    StronglyAdapted (initialProductCompleteFiltration μ P ℱ)
      (fun t (p : InitialProductSpace μ P) => B t p.2) := by
  have he := measurePreserving_snd (μ := μ) (ν := P)
  have hCopy : IsBrownianReal (fun t (p : A × Ω) => B t p.2) (μ.prod P) := by
    refine ⟨⟨fun I => ?_⟩, he.quasiMeasurePreserving.ae hB.cont⟩
    exact (hB.hasLaw I).comp he.hasLaw
  refine ⟨completion_isBrownianReal _ _ hCopy (fun t => ((hBa t).mono (ℱ.le t)).measurable.comp
    measurable_snd), ?_⟩
  intro t
  have hRaw : StronglyMeasurable[initialProductFiltration (A := A) ℱ t]
      (fun p : A × Ω => B t p.2) := (hBa t).comp_measurable
    (@measurable_snd A Ω _ (ℱ t))
  have hLe := le_nullAugmentedFiltration
    (completionFiltration (initialProductFiltration (A := A) ℱ) (μ.prod P))
    (μ.prod P).completion t
  exact hRaw.mono hLe

/-- Full independence from the enlarged past for any copied measurable observable. -/
theorem indep_initialProductComplete {A Ω E : Type*} [MeasurableSpace A]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    (μ : Measure A) [IsProbabilityMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) (f : Ω → E) (hf : Measurable f)
    (hind : Indep (MeasurableSpace.comap f inferInstance) (ℱ s) P) :
    Indep (MeasurableSpace.comap (fun p : InitialProductSpace μ P => f p.2) inferInstance)
      (initialProductCompleteFiltration μ P ℱ s) (μ.prod P).completion :=
  indep_nullAugmentation_of_absolutelyContinuous (Measure.AbsolutelyContinuous.rfl) _ _
    (indep_completion (μ.prod P) _ _ (indep_initialProduct μ P (ℱ s) (ℱ.le s) f hf hind))

end InterlacingDiffusions.Stochastic
