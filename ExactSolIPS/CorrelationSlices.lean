module

public import ExactSolIPS.GapInclusionExclusion
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace ExactSolIPS

noncomputable section

private theorem pi_count_fin (k M : ℕ) :
    Measure.pi (fun _ : Fin k => (Measure.count : Measure (Fin M))) = Measure.count := by
  apply Measure.ext_of_singleton
  intro x
  simp only [Measure.pi_singleton, Measure.count_singleton, Finset.prod_const_one]

/-- Split the space-time factorial reference into vectors of time labels and
spatial coordinates. The spatial factor retains the physical interval. -/
theorem measurePreserving_correlationSlice (I : Interval) (M k : ℕ) :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow (Fin M) ℝ (Fin k))
      (Measure.pi fun _ : Fin k => spaceMeasure I M)
      ((Measure.count : Measure (Fin k → Fin M)).prod
        (Measure.pi fun _ : Fin k => volume.restrict I.carrier)) := by
  simpa only [spaceMeasure, pi_count_fin] using
    measurePreserving_arrowProdEquivProdArrow (Fin M) ℝ (Fin k)
      (fun _ => (Measure.count : Measure (Fin M))) (fun _ => volume.restrict I.carrier)

/-- Integrability and integration with respect to the space-time reference
follow from all the fixed-time slices. -/
theorem integral_correlationReference_eq_sum_slices {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {I : Interval} {M k : ℕ} (H : (Fin k → Fin M × ℝ) → E)
    (hH : Measurable H)
    (hslice : ∀ ℓ : Fin k → Fin M, Integrable (fun z : Fin k → ℝ => H (fun i => (ℓ i, z i)))
      (Measure.pi fun _ : Fin k => volume.restrict I.carrier)) :
    Integrable H (Measure.pi fun _ : Fin k => spaceMeasure I M) ∧
      (∫ u, H u ∂Measure.pi (fun _ : Fin k => spaceMeasure I M)) =
        ∑ ℓ : Fin k → Fin M, ∫ z : Fin k → ℝ, H (fun i => (ℓ i, z i))
          ∂Measure.pi (fun _ : Fin k => volume.restrict I.carrier) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow (Fin M) ℝ (Fin k)
  let ν : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => volume.restrict I.carrier
  have hν : SigmaFinite ν := by dsimp [ν]; infer_instance
  let J : (Fin k → Fin M) × (Fin k → ℝ) → E := H ∘ e.symm
  have hm : Measurable J := hH.comp e.symm.measurable
  have hi : Integrable J ((Measure.count : Measure (Fin k → Fin M)).prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    rw [Measure.ae_count_iff]
    refine ⟨hslice, ?_⟩
    rw [integrable_count_iff]
    exact (hasSum_fintype _).summable
  have he := measurePreserving_correlationSlice I M k
  change MeasurePreserving e _ _ at he
  have hcomp : J ∘ e = H := by
    funext u
    simp [J]
  refine ⟨?_, ?_⟩
  · simpa only [hcomp] using
      he.integrable_comp_of_integrable hi
  · calc
      _ = ∫ p, J p ∂((Measure.count : Measure (Fin k → Fin M)).prod ν) :=
        (he.symm e).integral_comp' H |>.symm
      _ = ∑ ℓ : Fin k → Fin M, ∫ z, J (ℓ, z) ∂ν := by
        rw [integral_prod _ hi, integral_count]

/-- The finite counting factor permits assembly from almost-everywhere
measurability on each slice. In particular, values outside the physical
interval need no global regularity convention. -/
theorem integral_correlationReference_eq_sum_integrable_slices {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {I : Interval} {M k : ℕ} (H : (Fin k → Fin M × ℝ) → E)
    (hslice : ∀ ℓ : Fin k → Fin M, Integrable (fun z : Fin k → ℝ => H (fun i => (ℓ i, z i)))
      (Measure.pi fun _ : Fin k => volume.restrict I.carrier)) :
    Integrable H (Measure.pi fun _ : Fin k => spaceMeasure I M) ∧
      (∫ u, H u ∂Measure.pi (fun _ : Fin k => spaceMeasure I M)) =
        ∑ ℓ : Fin k → Fin M, ∫ z : Fin k → ℝ, H (fun i => (ℓ i, z i))
          ∂Measure.pi (fun _ : Fin k => volume.restrict I.carrier) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow (Fin M) ℝ (Fin k)
  let ν : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => volume.restrict I.carrier
  let J : (Fin k → Fin M) × (Fin k → ℝ) → E := H ∘ e.symm
  have hRef : (Measure.count : Measure (Fin k → Fin M)).prod ν =
      Measure.sum (fun ℓ : Fin k → Fin M => Measure.map (Prod.mk ℓ) ν) := by
    rw [Measure.count, Measure.prod_sum_left]
    simp_rw [Measure.dirac_prod]
  have hi (ℓ : Fin k → Fin M) : Integrable J (Measure.map (Prod.mk ℓ) ν) :=
    (measurableEmbedding_prodMk_left ℓ).integrable_map_iff.mpr (hslice ℓ)
  have hJ : Integrable J ((Measure.count : Measure (Fin k → Fin M)).prod ν) := by
    rw [hRef]
    exact integrable_sum_measure hi (hasSum_fintype _).summable
  have hE := measurePreserving_correlationSlice I M k
  change MeasurePreserving e _ _ at hE
  have hcomp : J ∘ e = H := by
    funext u
    simp [J]
  refine ⟨by simpa only [hcomp] using hE.integrable_comp_of_integrable hJ, ?_⟩
  have hMap := hE.integral_comp' J
  change (∫ u, (J ∘ e) u ∂Measure.pi (fun _ : Fin k => spaceMeasure I M)) =
    ∫ w, J w ∂((Measure.count : Measure (Fin k → Fin M)).prod ν) at hMap
  rw [hcomp, hRef] at hMap
  rw [hMap]
  rw [hRef] at hJ
  rw [integral_sum_measure hJ, tsum_fintype]
  apply Finset.sum_congr rfl
  intro ℓ _
  exact (measurableEmbedding_prodMk_left ℓ).integral_map _

/-- The bounded factorial test on a deterministic observation grid. The
noninjective tuples in the observable contribute zero. -/
def gridFactorialObservable {N M k : ℕ} (f : (Fin k → Fin M × ℝ) → ℂ)
    (y : Fin M → Fin N → ℝ) : ℂ :=
  ∑ a : Fin k ↪ Fin M × Fin N, f (fun i => ((a i).1, y (a i).1 (a i).2))

theorem gridFactorialObservable_eq_factorialObservable
    {Ω : Type*} [MeasurableSpace Ω] {N M k : ℕ} (P : Process Ω N)
    (times : Fin M → ℝ≥0) (f : (Fin k → Fin M × ℝ) → ℂ) (ω : Ω) :
    gridFactorialObservable f (fun i => P.path (times i) ω) =
      factorialObservable P times f ω := by
  classical
  unfold gridFactorialObservable factorialObservable
  let e : (Fin k ↪ Fin M × Fin N) ≃ {a : Fin k → Fin M × Fin N // Function.Injective a} :=
    ⟨fun a => ⟨a, a.injective⟩, fun a => ⟨a, a.property⟩, fun _ => rfl, fun _ => rfl⟩
  let G (a : Fin k → Fin M × Fin N) :=
    f (fun i => ((a i).1, P.path (times (a i).1) ω (a i).2))
  calc
    _ = ∑ a : {a : Fin k → Fin M × Fin N // Function.Injective a}, G a.val :=
      e.sum_comp (fun a => G a.val)
    _ = _ := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter Function.Injective) (fun a => by simp) G).symm

/-- The contribution of one prescribed vector of time labels to (26). -/
def gridFactorialSliceObservable
    {N M k : ℕ} (f : (Fin k → Fin M × ℝ) → ℂ) (ℓ : Fin k → Fin M)
    (y : Fin M → Fin N → ℝ) : ℂ :=
  ∑ a : Fin k ↪ Fin M × Fin N,
    if ∀ i, (a i).1 = ℓ i then f (fun i => (ℓ i, y (a i).1 (a i).2)) else 0

theorem measurable_gridFactorialSliceObservable {N M k : ℕ}
    {f : (Fin k → Fin M × ℝ) → ℂ} (hf : Measurable f) (ℓ : Fin k → Fin M) :
    Measurable (gridFactorialSliceObservable (N := N) f ℓ) := by
  unfold gridFactorialSliceObservable
  classical
  apply Finset.measurable_sum
  intro a _
  by_cases ha : ∀ i, (a i).1 = ℓ i
  · simp only [ite_eq_left ha]
    apply hf.comp
    exact Measurable.of_eval fun i =>
      measurable_const.prodMk ((measurable_pi_apply (a i).2).comp (measurable_pi_apply (a i).1))
  · simp only [ite_eq_right ha]
    exact measurable_const

theorem norm_gridFactorialSliceObservable_le {N M k : ℕ}
    {f : (Fin k → Fin M × ℝ) → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ u, ‖f u‖ ≤ C) (ℓ : Fin k → Fin M) (y : Fin M → Fin N → ℝ) :
    ‖gridFactorialSliceObservable f ℓ y‖ ≤ (Fintype.card (Fin k ↪ Fin M × Fin N) : ℝ) * C := by
  classical
  unfold gridFactorialSliceObservable
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _a : Fin k ↪ Fin M × Fin N, C := by
      apply Finset.sum_le_sum
      intro a _
      split_ifs
      · exact hf _
      · simpa only [norm_zero] using hC
    _ = _ := by simp

/-- Independent permutations of observation rows leave every factorial
slice test invariant. This is the symmetry needed to pass to labelled rows. -/
theorem gridFactorialSliceObservable_rowPermInvariant {N M k : ℕ}
    (f : (Fin k → Fin M × ℝ) → ℂ) (ℓ : Fin k → Fin M)
    (σ : Fin M → Equiv.Perm (Fin N)) (y : Fin M → Fin N → ℝ) :
    gridFactorialSliceObservable f ℓ (fun l i => y l (σ l i)) =
      gridFactorialSliceObservable f ℓ y := by
  classical
  let e : (Fin M × Fin N) ≃ (Fin M × Fin N) :=
    ⟨fun a => (a.1, σ a.1 a.2), fun a => (a.1, (σ a.1).symm a.2),
      fun a => by simp, fun a => by simp⟩
  unfold gridFactorialSliceObservable
  exact ((Equiv.refl (Fin k)).embeddingCongr e).sum_comp
    (fun a : Fin k ↪ Fin M × Fin N =>
      if ∀ i, (a i).1 = ℓ i then f (fun i => (ℓ i, y (a i).1 (a i).2)) else 0)

/-- A labelled full-product density gives the same expectations as the
observed process on bounded tests symmetric in each time row. -/
def HasLabelledObservationDensity {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (P : Process Ω N) (times : Fin M → ℝ≥0) (ρ : (Fin M → Fin N → ℝ) → ℝ) : Prop :=
  ∀ G : (Fin M → Fin N → ℝ) → ℂ, Measurable G → (∃ C : ℝ, ∀ y, ‖G y‖ ≤ C) →
    (∀ (σ : Fin M → Equiv.Perm (Fin N)) y, G (fun l i => y l (σ l i)) = G y) →
    (∫ ω, G (fun l => P.path (times l) ω) ∂P.law) = ∫ y, G y * (ρ y : ℂ)

/-- A bounded test of the observation grid is integrable under the process law. -/
theorem integrable_observationGrid {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (P : Process Ω N) (times : Fin M → ℝ≥0) {G : (Fin M → Fin N → ℝ) → ℂ}
    (hG : Measurable G) {C : ℝ} (hC : ∀ y, ‖G y‖ ≤ C) :
    Integrable (fun ω => G (fun l => P.path (times l) ω)) P.law := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  have hobs : Measurable (fun ω => fun l => P.path (times l) ω) :=
    Measurable.of_eval fun l => ((P.adapted (times l)).measurable.mono
      (P.filtration.le _) le_rfl)
  exact Integrable.of_bound (hG.comp hobs).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => hC (fun l => P.path (times l) ω))

/-- A tuple belongs to one time-label slice. This counts ordered distinct
particle slots, as required by the factorial convention in (26). -/
theorem gridFactorialObservable_eq_sum_slices
    {N M k : ℕ} (f : (Fin k → Fin M × ℝ) → ℂ) (y : Fin M → Fin N → ℝ) :
    gridFactorialObservable f y = ∑ ℓ : Fin k → Fin M, gridFactorialSliceObservable f ℓ y := by
  classical
  rw [gridFactorialObservable]
  simp only [gridFactorialSliceObservable]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have he (ℓ : Fin k → Fin M) : (∀ i, (a i).1 = ℓ i) ↔ ℓ = fun i => (a i).1 :=
    ⟨fun h => (funext h).symm, fun h i => by rw [h]⟩
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]

/-- Proposition 5.6 assembled from its fixed-time factorial test identities.
No symmetry or product form is required of the test. -/
theorem hasDeterminantalCorrelations_of_slices
    {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} (I : Interval) (P : Process Ω N)
    (times : Fin M → ℝ≥0) (K : (Fin M × ℝ) → (Fin M × ℝ) → ℂ)
    (hK : Measurable (Function.uncurry K))
    (hSlice : ∀ (k : ℕ), 0 < k → ∀ (f : (Fin k → Fin M × ℝ) → ℂ), CorrelationTest I f →
      ∀ ℓ : Fin k → Fin M,
      let G := fun z : Fin k → ℝ => f (fun i => (ℓ i, z i)) *
        (Matrix.of fun i j => K (ℓ i, z i) (ℓ j, z j)).det
      let F := fun ω => gridFactorialSliceObservable f ℓ (fun i => P.path (times i) ω)
      let ν := Measure.pi fun _ : Fin k => volume.restrict I.carrier
      Integrable G ν ∧ Integrable F P.law ∧ (∫ z, G z ∂ν) = ∫ ω, F ω ∂P.law) :
    HasDeterminantalCorrelations I P times K := by
  classical
  intro k hk f hf
  let H (u : Fin k → Fin M × ℝ) :=
    f u * (Matrix.of fun i j => K (u i) (u j)).det
  let F (ℓ : Fin k → Fin M) (ω : Ω) :=
    gridFactorialSliceObservable f ℓ (fun i => P.path (times i) ω)
  have hH : Measurable H := by
    apply hf.1.mul
    simp only [Matrix.det_apply', Matrix.of_apply]
    apply Finset.measurable_sum
    intro σ _
    apply measurable_const.mul
    apply Finset.measurable_prod
    intro i _
    have hpair : Measurable (fun u : Fin k → Fin M × ℝ => (u (σ i), u i)) :=
      (measurable_pi_apply (σ i)).prodMk (measurable_pi_apply i)
    exact hK.comp hpair
  have h := integral_correlationReference_eq_sum_slices H hH
    (fun ℓ => (hSlice k hk f hf ℓ).1)
  have hF (ℓ : Fin k → Fin M) : Integrable (F ℓ) P.law := (hSlice k hk f hf ℓ).2.1
  have hObs : factorialObservable P times f = fun ω => ∑ ℓ, F ℓ ω := by
    funext ω
    rw [← gridFactorialObservable_eq_factorialObservable P times f ω,
      gridFactorialObservable_eq_sum_slices]
  refine ⟨h.1, ?_, ?_⟩
  · rw [hObs]
    exact integrable_finsetSum _ (fun ℓ _ => hF ℓ)
  · change (∫ u, H u ∂Measure.pi (fun _ : Fin k => spaceMeasure I M)) = _
    rw [h.2, hObs, integral_finsetSum _ (fun ℓ _ => hF ℓ)]
    exact Finset.sum_congr rfl (fun ℓ _ => (hSlice k hk f hf ℓ).2.2)

end
end ExactSolIPS
