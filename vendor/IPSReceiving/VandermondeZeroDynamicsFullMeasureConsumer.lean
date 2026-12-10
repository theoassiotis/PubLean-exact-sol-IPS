import VandermondeZeroDynamicsStoppedBracketConsumer

open Filter Function MeasureTheory ProbabilityTheory Set
open MatrixBougerol.CanonicalItoTimeShift
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

/-- Pull back exactly the original past sigma algebras to a measurable
probability-one set of continuous paths. -/
def vandermondeSubtypeFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (S : Set Ω) :
    Filtration ℝ≥0 (Subtype.instMeasurableSpace (p := (· ∈ S))) where
  seq t := MeasurableSpace.comap (Subtype.val : S → Ω) (F t)
  mono' := fun _ _ hst => MeasurableSpace.comap_mono (F.mono hst)
  le' := fun t => MeasurableSpace.comap_mono (F.le t)

theorem measurePreserving_vandermondeFullMeasureSubtype
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Set Ω}
    (hS : MeasurableSet S) (hFull : ∀ᵐ ω ∂μ, ω ∈ S) :
    MeasurePreserving (Subtype.val : S → Ω) (μ.comap (Subtype.val : S → Ω)) μ := by
  refine ⟨measurable_subtype_coe,?_⟩
  rw [map_comap_subtype_coe hS,Measure.restrict_eq_self_of_ae_mem hFull]

private theorem probability_of_measurePreserving
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] {f : Ω' → Ω} (hf : MeasurePreserving f ν μ) : IsProbabilityMeasure ν := by
  refine ⟨?_⟩
  have h : (ν.map f) univ = 1 := hf.map_eq ▸ measure_univ
  rwa [Measure.map_apply hf.measurable MeasurableSet.univ,preimage_univ] at h

/-- Conditional expectations are unchanged under the inclusion of an
ambient measurable probability-one subset when the past is pulled back. -/
theorem condExp_vandermondeFullMeasureSubtype
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Set Ω}
    (hS : MeasurableSet S) (hFull : ∀ᵐ ω ∂μ, ω ∈ S) {f : Ω → ℝ} (hf : Integrable f μ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    let ι := (Subtype.val : S → Ω)
    let μS := @Measure.comap S Ω (@Subtype.instMeasurableSpace Ω (· ∈ S) mΩ) mΩ ι μ
    condExp (m.comap ι) μS (f ∘ ι) =ᵐ[μS] (@condExp Ω ℝ m mΩ _ _ μ f) ∘ ι := by
  let : MeasurableSpace Ω := mΩ
  intro ι μS
  have hμS := measurePreserving_vandermondeFullMeasureSubtype (μ := μ) hS hFull
  let : IsProbabilityMeasure μS := probability_of_measurePreserving hμS
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe hS
  have hComp : @Measurable S Ω (m.comap ι) m ι := fun A hA => ⟨A,hA,rfl⟩
  have hA : StronglyMeasurable[m.comap ι] ((condExp m μ f) ∘ ι) :=
    stronglyMeasurable_condExp.comp_measurable hComp
  have hfi : Integrable (f ∘ ι) μS := hμS.integrable_comp_of_integrable hf
  have hGi : Integrable ((condExp m μ f) ∘ ι) μS :=
    hμS.integrable_comp_of_integrable (integrable_condExp (f := f) (μ := μ) (m := m))
  apply Filter.EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq
    (show m.comap ι ≤ @Subtype.instMeasurableSpace Ω (· ∈ S) mΩ from
      MeasurableSpace.comap_mono hm) hfi
      (fun _ _ _ => hGi.integrableOn) ?_ hA.aestronglyMeasurable
  rintro A ⟨B,hB,rfl⟩ _
  have hPull (g : Ω → ℝ) : (∫ ω in ι ⁻¹' B, (g ∘ ι) ω ∂μS) = ∫ ω in B, g ω ∂μ := by
    calc
      _ = ∫ ω, (ι ⁻¹' B).indicator (g ∘ ι) ω ∂μS :=
        (integral_indicator (μ := μS) (f := g ∘ ι) (hι.measurable (hm B hB))).symm
      _ = ∫ ω, B.indicator g ω ∂μ := hμS.integral_comp hι (B.indicator g)
      _ = _ := integral_indicator (μ := μ) (f := g) (hm B hB)
  rw [hPull,hPull]
  exact setIntegral_condExp (μ := μ) hm hf hB

theorem Martingale.vandermondeFullMeasureSubtype
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Set Ω}
    (hS : MeasurableSet S) (hFull : ∀ᵐ ω ∂μ, ω ∈ S) {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F μ) :
    Martingale (fun t (ω : S) => M t ω) (vandermondeSubtypeFiltration F S)
      (μ.comap (Subtype.val : S → Ω)) := by
  have hμS := measurePreserving_vandermondeFullMeasureSubtype (μ := μ) hS hFull
  refine ⟨fun t => (hM.stronglyMeasurable t).comp_measurable ?_,fun s t hst => ?_⟩
  · exact fun A hA => ⟨A,hA,rfl⟩
  · have h := condExp_vandermondeFullMeasureSubtype hS hFull (hM.integrable t) (F.le s)
    exact h.trans (hμS.quasiMeasurePreserving.ae_eq_comp (hM.condExp_ae_eq hst))

/-- Subtype representation of the same stochastic law. The measure-preserving
inclusion witnesses equality of every measurable path functional. -/
def Process.vandermondeFullMeasureSubtype {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    (P : Process Ω N) (S : Set Ω) (hS : MeasurableSet S)
    (hFull : ∀ᵐ ω ∂P.law, ω ∈ S) : Process S N where
  law := P.law.comap (Subtype.val : S → Ω)
  probabilityLaw := by
    let := P.probabilityLaw
    exact probability_of_measurePreserving (measurePreserving_vandermondeFullMeasureSubtype hS hFull)
  filtration := vandermondeSubtypeFiltration P.filtration S
  path t ω := P.path t ω
  adapted t := (P.adapted t).comp_measurable (fun A hA => ⟨A,hA,rfl⟩)
  continuous := (measurePreserving_vandermondeFullMeasureSubtype hS hFull).quasiMeasurePreserving.ae P.continuous

theorem HasTransitions.vandermondeFullMeasureSubtype
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ} {P : Process Ω N}
    {Q : ℝ≥0 → (Fin N → ℝ) → Measure (Fin N → ℝ)} (hQ : HasTransitions P Q)
    {S : Set Ω} (hS : MeasurableSet S) (hFull : ∀ᵐ ω ∂P.law, ω ∈ S) :
    HasTransitions (P.vandermondeFullMeasureSubtype S hS hFull) Q := by
  let := P.probabilityLaw
  intro s t A hA
  let f (ω : Ω) := A.indicator (fun _ => (1 : ℝ)) (P.path (s+t) ω)
  have hfM : Measurable f := (measurable_const.indicator hA).comp
    (((P.adapted (s+t)).mono (P.filtration.le (s+t))).measurable)
  have hf : Integrable f P.law :=
    (integrable_const (1 : ℝ)).mono' hfM.aestronglyMeasurable (Eventually.of_forall fun ω => by
      by_cases h : P.path (s+t) ω ∈ A <;> simp [f,h])
  have hμS := measurePreserving_vandermondeFullMeasureSubtype hS hFull
  have h := condExp_vandermondeFullMeasureSubtype hS hFull hf (P.filtration.le s)
  exact h.trans (hμS.quasiMeasurePreserving.ae_eq_comp (hQ s t A hA))

#print axioms condExp_vandermondeFullMeasureSubtype
#print axioms HasTransitions.vandermondeFullMeasureSubtype

end ExactSolIPS
