import ExactSolIPS.CorrelationSlices
import ExactSolIPS.NewtonEntranceCorrelation
import LabelledChainConsumer
import ExactSolIPS.TransitionExpectations
import InfiniteDyson.FiniteMarkedGridFubini
import InfiniteDyson.FiniteMarkedTransfer

open MeasureTheory
open scoped BigOperators Classical Matrix NNReal

noncomputable section

/-- Given the actual marked partition function, the finite transfer and
inclusion-exclusion yield its full factorial minor. The unmarked slot
measure is ordinary Lebesgue measure in this consumer. -/
theorem gridMarkedFibreSum_eq_extended_det {m n k : ℕ} (level : Fin k → Fin m)
    (z : Fin k → ℝ) (H : ((Fin m × Fin n) → ℝ) → ℝ)
    (U : Matrix (Fin n) (Fin k) ℝ) (V : Matrix (Fin k) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin k) ℝ)
    (hW : ∀ i j, ¬ level i < level j → W i j = 0)
    (hcollision : ∀ y l i j, i ≠ j → y (l, i) = y (l, j) → H y = 0)
    (hH : Integrable H (InfiniteDyson.markedProductMeasure InfiniteDyson.markedDysonSlotBase
      (InfiniteDyson.markedDysonSlotMark level z) Finset.univ))
    (hpartition : ∀ S : Finset (Fin k),
      let D := Matrix.diagonal (fun i => if i ∈ S then (1 : ℝ) else 0)
      (∫ y, H y ∂InfiniteDyson.markedProductMeasure InfiniteDyson.markedDysonSlotBase
        (InfiniteDyson.markedDysonSlotMark level z) S) =
          (1 + U * ((1 - D * W)⁻¹ * D) * V).det) :
    InfiniteDyson.gridMarkedFibreSum level H z = ((V * U - W)ᵀ).det := by
  classical
  rw [← InfiniteDyson.alternating_markedDyson_integral_eq_fibre level z H hcollision hH]
  simp_rw [smul_eq_mul, hpartition, InfiniteDyson.det_marked_pairing_eq_extended level U V W _ hW]
  rw [InfiniteDyson.sum_alternating_det_marked_indicator, Matrix.det_transpose]

/-- Insert complex tests into the real signed density. Each assignment uses
the existing Dirac-to-Lebesgue Fubini theorem after pulling the test back
along the distinct slot injection. -/
theorem integral_gridMarkedFibreSum_complex {m n k : ℕ}
    (level : Fin k → Fin m) (H : ((Fin m × Fin n) → ℝ) → ℝ) (hH : Integrable H)
    (g : (Fin k → ℝ) → ℂ) (hg : Measurable g) (C : ℝ) (hC : ∀ z, ‖g z‖ ≤ C) :
    Integrable (fun z => g z * (InfiniteDyson.gridMarkedFibreSum level H z : ℂ)) ∧
      (∫ z, g z * (InfiniteDyson.gridMarkedFibreSum level H z : ℂ)) =
        ∫ y, (∑ e : Fin k ↪ Fin m × Fin n,
          if InfiniteDyson.gridMarkCompatible level e then g (y ∘ e) else 0) * (H y : ℂ) := by
  classical
  let term (e : Fin k ↪ Fin m × Fin n) (z : Fin k → ℝ) :=
    if InfiniteDyson.gridMarkCompatible level e then
      g z * (((∫ y, H y ∂InfiniteDyson.markedAssignmentMeasure (fun _ => volume)
        (fun _ i => Measure.dirac (z i)) (InfiniteDyson.markedAssignmentOfSlot e)) : ℝ) : ℂ)
    else 0
  let test (e : Fin k ↪ Fin m × Fin n) (y : (Fin m × Fin n) → ℝ) :=
    if InfiniteDyson.gridMarkCompatible level e then g (y ∘ e) * (H y : ℂ) else 0
  have hterm (e : Fin k ↪ Fin m × Fin n) : Integrable (term e) ∧ Integrable (test e) ∧
      (∫ z, term e z) = ∫ y, test e y := by
    by_cases he : InfiniteDyson.gridMarkCompatible level e
    · let F (y : (Fin m × Fin n) → ℝ) := g (y ∘ e) * (H y : ℂ)
      have hmeas : Measurable (fun y : (Fin m × Fin n) → ℝ => g (y ∘ e)) :=
        hg.comp (Measurable.of_eval fun i => measurable_pi_apply (e i))
      have hC' : Integrable (fun y => (H y : ℂ)) := hH.ofReal
      have hF : Integrable F := hC'.bdd_mul hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => hC (y ∘ e))
      let assignment := InfiniteDyson.markedAssignmentOfSlot e
      let A (z : Fin k → ℝ) := InfiniteDyson.markedAssignmentMeasure (fun _ => volume)
        (fun _ i => Measure.dirac (z i)) assignment
      have hfixed (z : Fin k → ℝ) : ∀ᵐ y ∂A z, y ∘ e = z := by
        let μ (a : Fin m × Fin n) := InfiniteDyson.markedSlotMeasure (fun _ => volume)
          (fun _ i => Measure.dirac (z i)) a (assignment a)
        let : ∀ a, SigmaFinite (μ a) := fun a => by
          dsimp only [μ]
          cases assignment a <;> dsimp only [InfiniteDyson.markedSlotMeasure] <;> infer_instance
        change ∀ᵐ y ∂Measure.pi μ, y ∘ e = z
        have hf (i : Fin k) : ∀ᵐ y ∂Measure.pi μ, y (e i) = z i := by
          have hm : μ (e i) = Measure.dirac (z i) := by
            simp only [μ, assignment, InfiniteDyson.markedAssignmentOfSlot_mark,
              InfiniteDyson.markedSlotMeasure]
          have ha : ∀ᵐ u ∂μ (e i), u = z i := by
            rw [hm, ae_dirac_eq]
            simp
          exact (Measure.quasiMeasurePreserving_eval μ (e i)).ae ha
        filter_upwards [ae_all_iff.mpr hf] with y hy
        exact funext hy
      have hcomm (z : Fin k → ℝ) :
          (∫ y, F y ∂A z) = term e z := by
        calc
          _ = ∫ y, g z * (H y : ℂ) ∂A z := by
            apply integral_congr_ae
            filter_upwards [hfixed z] with y hy
            simp only [F, hy]
          _ = _ := by
            rw [integral_const_mul, integral_complex_ofReal]
            simp only [term, he, ite_true, A, assignment]
      have hi := InfiniteDyson.integrable_markedAssignmentMeasure_section assignment
        (InfiniteDyson.markedAssignmentOfSlot_exactlyOnce e) F (fun _ => 1)
        (by simpa only [one_smul] using hF)
      have hEq := InfiniteDyson.integral_markedAssignmentMeasure_fubini assignment
        (InfiniteDyson.markedAssignmentOfSlot_exactlyOnce e) F (fun _ => 1)
        (by simpa only [one_smul] using hF)
      simp only [one_smul] at hi hEq
      have hfun : (fun z => ∫ y, F y ∂A z) = term e := funext hcomm
      change Integrable (fun z => ∫ y, F y ∂A z) at hi
      change (∫ z, ∫ y, F y ∂A z) = ∫ y, F y at hEq
      rw [hfun] at hi hEq
      refine ⟨hi, ?_, ?_⟩
      · simpa only [test, he, ite_true] using hF
      · simpa only [test, he, ite_true] using hEq
    · simp [term, test, he]
  have hleft (z : Fin k → ℝ) :
      g z * (InfiniteDyson.gridMarkedFibreSum level H z : ℂ) = ∑ e, term e z := by
    simp only [InfiniteDyson.gridMarkedFibreSum, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : InfiniteDyson.gridMarkCompatible level e <;> simp [term, he]
  have hright (y : (Fin m × Fin n) → ℝ) :
      (∑ e : Fin k ↪ Fin m × Fin n,
        if InfiniteDyson.gridMarkCompatible level e then g (y ∘ e) else 0) * (H y : ℂ) =
      ∑ e, test e y := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : InfiniteDyson.gridMarkCompatible level e <;> simp [test, he]
  simp_rw [hleft, hright]
  refine ⟨integrable_finsetSum _ (fun e _ => (hterm e).1), ?_⟩
  rw [integral_finsetSum _ (fun e _ => (hterm e).1),
    integral_finsetSum _ (fun e _ => (hterm e).2.1)]
  exact Finset.sum_congr rfl fun e _ => (hterm e).2.2

open ExactSolIPS

/-- Assemble factorial correlations for a grid measure from its time slices. -/
theorem hasGridCorrelations_of_slices {n m : ℕ} (I : Interval)
    (μ : Measure (Fin m → Fin n → ℝ))
    (K : (Fin m × ℝ) → (Fin m × ℝ) → ℂ) (hK : Measurable (Function.uncurry K))
    (hSlice : ∀ k, 0 < k → ∀ f : (Fin k → Fin m × ℝ) → ℂ, CorrelationTest I f →
      ∀ ℓ : Fin k → Fin m,
      let J := fun z : Fin k → ℝ => f (fun i => (ℓ i,z i)) *
        (Matrix.of fun i j => K (ℓ i,z i) (ℓ j,z j)).det
      let G := gridFactorialSliceObservable (N := n) f ℓ
      Integrable J (Measure.pi fun _ : Fin k => volume.restrict I.carrier) ∧
        Integrable G μ ∧
        (∫ z, J z ∂Measure.pi fun _ : Fin k => volume.restrict I.carrier) = ∫ y, G y ∂μ) :
    HasGridCorrelations I μ K := by
  classical
  intro k hk f hf
  let H (u : Fin k → Fin m × ℝ) := f u * (Matrix.of fun i j => K (u i) (u j)).det
  let F (ℓ : Fin k → Fin m) := gridFactorialSliceObservable (N := n) f ℓ
  have hH : Measurable H := by
    apply hf.1.mul
    simp only [Matrix.det_apply',Matrix.of_apply]
    apply Finset.measurable_sum
    intro σ _
    apply measurable_const.mul
    apply Finset.measurable_prod
    intro i _
    have hp : Measurable (fun u : Fin k → Fin m × ℝ => (u (σ i),u i)) :=
      (measurable_pi_apply (σ i)).prodMk (measurable_pi_apply i)
    exact hK.comp hp
  have h := integral_correlationReference_eq_sum_slices H hH (fun ℓ => (hSlice k hk f hf ℓ).1)
  have hF (ℓ : Fin k → Fin m) : Integrable (F ℓ) μ := (hSlice k hk f hf ℓ).2.1
  have hObs : gridFactorialObservable (N := n) f = fun y => ∑ ℓ, F ℓ y := by
    funext y
    exact gridFactorialObservable_eq_sum_slices f y
  refine ⟨h.1,?_⟩
  change (∫ u, H u ∂Measure.pi fun _ : Fin k => spaceMeasure I m) = _
  rw [h.2,hObs,integral_finsetSum _ (fun ℓ _ => hF ℓ)]
  exact Finset.sum_congr rfl (fun ℓ _ => (hSlice k hk f hf ℓ).2.2)

/-- A process with this observation map inherits a grid correlation law,
without any stochastic dynamics assumption. -/
theorem hasDeterminantalCorrelations_of_gridMap
    {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} (I : Interval)
    (P : Process Ω n) (times : Fin m → ℝ≥0)
    (K : (Fin m × ℝ) → (Fin m × ℝ) → ℂ)
    (h : HasGridCorrelations I (Measure.map (fun ω => fun i => P.path (times i) ω) P.law) K) :
    HasDeterminantalCorrelations I P times K := by
  intro k hk f hf
  obtain ⟨hi,he⟩ := h k hk f hf
  have ho : Measurable (fun ω => fun i => P.path (times i) ω) :=
    Measurable.of_eval (fun i => ((P.adapted _).measurable.mono (P.filtration.le _) le_rfl))
  have hg := measurable_gridFactorialObservable (N := n) hf.1
  obtain ⟨B,hB⟩ := hf.2.1
  have hObs : (fun ω => gridFactorialObservable f (fun i => P.path (times i) ω)) =
      factorialObservable P times f := funext (gridFactorialObservable_eq_factorialObservable P times f)
  refine ⟨hi,?_,?_⟩
  · simpa only [hObs] using integrable_observationGrid P times hg (norm_gridFactorialObservable_le B hB)
  · change (∫ u, f u * (Matrix.of fun i j => K (u i) (u j)).det
      ∂Measure.pi fun _ : Fin k => spaceMeasure I m) = _
    rw [he,integral_map ho.aemeasurable hg.aestronglyMeasurable]
    simp_rw [gridFactorialObservable_eq_factorialObservable]

/-- A fixed-time marked minor on the actual full labelled density gives
the factorial test against the observed process on the interval.
The complex tests may be nonsymmetric in the labelled marks. -/
theorem hasGridCorrelations_of_markedFibres
    {n m : ℕ} (I : Interval)
    (μ : Measure (Fin m → Fin n → ℝ)) [IsFiniteMeasure μ]
    (ρ : (Fin m → Fin n → ℝ) → ℝ) (hρ : Integrable ρ)
    (hLaw : HasLabelledGridDensity μ ρ)
    (K : (Fin m × ℝ) → (Fin m × ℝ) → ℝ) (hK : Measurable (Function.uncurry K))
    (hFibre : ∀ (k : ℕ), 0 < k → ∀ (ℓ : Fin k → Fin m) (z : Fin k → ℝ),
      (∀ i, z i ∈ I.carrier) →
      InfiniteDyson.gridMarkedFibreSum ℓ (fun y => ρ (fun l i => y (l, i))) z =
        (Matrix.of fun i j => K (ℓ i, z i) (ℓ j, z j)).det) :
    HasGridCorrelations I μ (fun u v => (K u v : ℂ)) := by
  let e := MeasurableEquiv.curry (Fin m) (Fin n) ℝ
  have he : MeasurePreserving e volume volume := by
    simpa only [volume_pi] using InfiniteDyson.measurePreserving_finite_array_curry
      (fun _ : Fin m × Fin n => (volume : Measure ℝ))
  let H (y : (Fin m × Fin n) → ℝ) := ρ (e y)
  have hH : Integrable H := he.integrable_comp_of_integrable hρ
  apply hasGridCorrelations_of_slices I μ (fun u v => (K u v : ℂ))
    (Complex.continuous_ofReal.measurable.comp hK)
  intro k hk f hf ℓ
  obtain ⟨C, hC⟩ := hf.2.1
  let g (z : Fin k → ℝ) := f (fun i => (ℓ i, z i))
  let G := gridFactorialSliceObservable (N := n) f ℓ
  have hg : Measurable g := hf.1.comp (Measurable.of_eval fun i =>
    measurable_const.prodMk (measurable_pi_apply i))
  have hG : Measurable G := measurable_gridFactorialSliceObservable hf.1 ℓ
  have hGb (y : Fin m → Fin n → ℝ) : ‖G y‖ ≤
      (Fintype.card (Fin k ↪ Fin m × Fin n) : ℝ) * max C 0 :=
    norm_gridFactorialSliceObservable_le (le_max_right C 0) (fun u => (hC u).trans (le_max_left _ _)) ℓ y
  have hreal := integral_gridMarkedFibreSum_complex ℓ H hH g hg C
    (fun z => hC (fun i => (ℓ i, z i)))
  let J (z : Fin k → ℝ) :=
    g z * (Matrix.of fun i j => (K (ℓ i, z i) (ℓ j, z j) : ℂ)).det
  let S : Set (Fin k → ℝ) := Set.univ.pi fun _ => I.carrier
  have hS : MeasurableSet S := MeasurableSet.univ_pi (fun _ => I.measurableSet_carrier)
  have hν : (Measure.pi (fun _ : Fin k => volume.restrict I.carrier)) = volume.restrict S := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hJi : S.indicator J = fun z => g z * (InfiniteDyson.gridMarkedFibreSum ℓ H z : ℂ) := by
    funext z
    by_cases hz : z ∈ S
    · have hzI : ∀ i, z i ∈ I.carrier := fun i => hz i (Set.mem_univ i)
      have hFibre' : InfiniteDyson.gridMarkedFibreSum ℓ H z =
          (Matrix.of fun i j => K (ℓ i, z i) (ℓ j, z j)).det := hFibre k hk ℓ z hzI
      rw [Set.indicator_of_mem hz, hFibre']
      unfold J
      exact congrArg (g z * ·) (Complex.ofRealHom.map_det
        (Matrix.of fun i j => K (ℓ i, z i) (ℓ j, z j))).symm
    · obtain ⟨F, _, hFi, hFz⟩ := hf.2.2
      have hnot : (fun i => (ℓ i, z i)) ∉ F := by
        intro h
        exact hz (fun i _ => hFi _ h i)
      have hg0 : g z = 0 := hFz _ hnot
      rw [Set.indicator_of_notMem hz, hg0, zero_mul]
  change Integrable J _ ∧ Integrable G μ ∧ _
  refine ⟨?_, Integrable.of_bound hG.aestronglyMeasurable _ (Filter.Eventually.of_forall hGb), ?_⟩
  · rw [hν]
    change IntegrableOn J S volume
    rw [← integrable_indicator_iff hS, hJi]
    exact hreal.1
  · change (∫ z, J z ∂Measure.pi (fun _ : Fin k => volume.restrict I.carrier)) = _
    rw [hν, ← integral_indicator hS, hJi, hreal.2,
      hLaw G hG ⟨_, hGb⟩ (gridFactorialSliceObservable_rowPermInvariant f ℓ)]
    have hsum (y : (Fin m × Fin n) → ℝ) :
        (∑ a : Fin k ↪ Fin m × Fin n,
          if InfiniteDyson.gridMarkCompatible ℓ a then g (y ∘ a) else 0) = G (e y) := by
      unfold G gridFactorialSliceObservable
      apply Finset.sum_congr rfl
      intro a _
      unfold InfiniteDyson.gridMarkCompatible
      by_cases ha : ∀ i, (a i).1 = ℓ i
      · simp only [ite_eq_left ha]
        congr 1
      · simp only [ite_eq_right ha]
    simp_rw [hsum]
    exact he.integral_comp' (fun y => G y * (ρ y : ℂ))

theorem hasDeterminantalCorrelations_of_markedFibres
    {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} (I : Interval)
    (P : Process Ω n) (times : Fin m → ℝ≥0)
    (ρ : (Fin m → Fin n → ℝ) → ℝ) (hρ : Integrable ρ)
    (hLaw : HasLabelledObservationDensity P times ρ)
    (K : (Fin m × ℝ) → (Fin m × ℝ) → ℝ) (hK : Measurable (Function.uncurry K))
    (hFibre : ∀ (k : ℕ), 0 < k → ∀ (ℓ : Fin k → Fin m) (z : Fin k → ℝ),
      (∀ i, z i ∈ I.carrier) →
      InfiniteDyson.gridMarkedFibreSum ℓ (fun y => ρ (fun l i => y (l, i))) z =
        (Matrix.of fun i j => K (ℓ i, z i) (ℓ j, z j)).det) :
    HasDeterminantalCorrelations I P times (fun u v => (K u v : ℂ)) := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  have ho : Measurable (fun ω => fun i => P.path (times i) ω) :=
    Measurable.of_eval (fun i => ((P.adapted _).measurable.mono (P.filtration.le _) le_rfl))
  let : IsProbabilityMeasure (Measure.map (fun ω => fun i => P.path (times i) ω) P.law) :=
    (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).mpr inferInstance
  have hGridLaw : HasLabelledGridDensity (Measure.map (fun ω => fun i => P.path (times i) ω) P.law) ρ := by
    intro G hG hBound hSym
    rw [integral_map ho.aemeasurable hG.aestronglyMeasurable]
    exact hLaw G hG hBound hSym
  exact hasDeterminantalCorrelations_of_gridMap I P times _
    (hasGridCorrelations_of_markedFibres I _ ρ hρ hGridLaw K hK hFibre)

#print axioms gridMarkedFibreSum_eq_extended_det
#print axioms integral_gridMarkedFibreSum_complex
#print axioms hasDeterminantalCorrelations_of_markedFibres
