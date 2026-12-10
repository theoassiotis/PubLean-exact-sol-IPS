module

public import InfiniteDyson.ConfigurationTightness
public import InfiniteDyson.DeterminantalTightness
public import Mathlib.MeasureTheory.Constructions.Cylinders

/-! Rational bounded-interval joint counts determine the configuration
laws. This is the measurable uniqueness reduction in Proposition 2.5. -/

@[expose] public section

open MeasureTheory MeasurableSpace Set Filter Topology TopologicalSpace
open scoped Classical ENNReal BigOperators

namespace InfiniteDyson

noncomputable section

/-- Bounded Borel evaluations suffice to prove measurability into the configuration space. -/
theorem measurable_configuration_of_bounded_evaluations {E : Type*} [MeasurableSpace E]
    (f : E → Configuration)
    (hf : ∀ A : Set ℝ, MeasurableSet A → Bornology.IsBounded A →
      Measurable (fun x => (f x).mass A)) : Measurable f := by
  apply measurable_configuration_iff_evaluations.mpr
  intro A hA
  let D := fun n : ℕ => Icc (-(n : ℝ)) (n : ℝ)
  have hD : Monotone D := fun n m h =>
    Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr h)) (Nat.cast_le.mpr h)
  have hU : (⋃ n, D n) = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨n, hn⟩ := exists_nat_gt |z|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn.le⟩
  have he (x : E) : (f x).mass A = ⨆ n, (f x).mass (A ∩ D n) := by
    calc
      _ = (f x).mass (⋃ n, A ∩ D n) := by rw [← inter_iUnion, hU, inter_univ]
      _ = _ := (show Monotone (fun n => A ∩ D n) from fun n m h =>
        inter_subset_inter_right A (hD h)).measure_iUnion
  simp_rw [he]
  exact Measurable.iSup fun n => hf (A ∩ D n) (hA.inter measurableSet_Icc)
    ((Metric.isBounded_Icc _ _).subset inter_subset_right)

namespace Configuration

/-- Counts of bounded closed intervals with rational endpoints. -/
def rationalIntervalCounts (ξ : Configuration) (a : ℚ × ℚ) : ℕ :=
  ξ.count (Icc (a.1 : ℝ) (a.2 : ℝ))

theorem measurable_rationalIntervalCounts : Measurable rationalIntervalCounts :=
  measurable_pi_iff.mpr fun _a => measurable_count measurableSet_Icc

/-- The rational count code generates exactly the existing vague Borel sigma-field. -/
theorem measurableSpace_eq_comap_rationalIntervalCounts :
    (inferInstance : MeasurableSpace Configuration) =
      MeasurableSpace.comap rationalIntervalCounts inferInstance := by
  apply le_antisymm _ measurable_rationalIntervalCounts.comap_le
  let m : MeasurableSpace Configuration := .comap rationalIntervalCounts inferInstance
  suffices hid : @Measurable Configuration Configuration m
      InfiniteDyson.instMeasurableSpaceConfiguration id by
    simpa only [MeasurableSpace.comap_id, m] using hid.comap_le
  apply @measurable_configuration_of_bounded_evaluations Configuration m id
  intro A hA hAb
  let S : Set (Set ℝ) := {U | ∃ a b : ℚ, (a : ℝ) ≤ (b : ℝ) ∧ Icc (a : ℝ) (b : ℝ) = U}
  have hgen : (inferInstance : MeasurableSpace ℝ) = .generateFrom S := by
    have hd : Dense (range (fun a : ℚ => (a : ℝ))) := Rat.denseRange_cast
    rw [(BorelSpace.measurable_eq : (inferInstance : MeasurableSpace ℝ) = borel ℝ),
      hd.borel_eq_generateFrom_Icc_mem]
    congr 1
    ext U
    simp [S, and_assoc, and_comm]
  have hpi : IsPiSystem S := isPiSystem_Icc (fun a : ℚ => (a : ℝ)) (fun b : ℚ => (b : ℝ))
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hAb
  obtain ⟨j, hj⟩ := exists_nat_gt R
  let D : Set ℝ := Icc (-(j : ℝ)) (j : ℝ)
  have hSub : A ⊆ D := by
    intro z hz
    apply abs_le.mp
    have hzr : |z| ≤ R := by simpa only [Real.norm_eq_abs] using hR z hz
    exact hzr.trans hj.le
  let μ := fun ξ : Configuration => ξ.mass.restrict D
  have (ξ : Configuration) : IsFiniteMeasure (μ ξ) := by
    let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
    exact ⟨by simpa [μ, D, Measure.restrict_apply MeasurableSet.univ] using
      (isCompact_Icc : IsCompact D).measure_lt_top (μ := ξ.mass)⟩
  have hEval (a b : ℚ) : @Measurable Configuration ℝ≥0∞ m inferInstance
      (fun ξ => ξ.mass (Icc (a : ℝ) (b : ℝ))) := by
    have hCount : @Measurable Configuration ℕ m inferInstance
        (fun ξ => rationalIntervalCounts ξ (a, b)) :=
      (measurable_pi_apply (a, b)).comp (comap_measurable rationalIntervalCounts)
    simp_rw [fun ξ : Configuration => ξ.measure_eq_count
      (A := Icc (a : ℝ) (b : ℝ)) measurableSet_Icc (Metric.isBounded_Icc _ _)]
    exact (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp hCount
  have hMass : @Measurable Configuration ℝ≥0∞ m inferInstance (fun ξ => μ ξ univ) := by
    simpa [μ, D, Measure.restrict_apply MeasurableSet.univ] using hEval (-(j : ℚ)) (j : ℚ)
  have hInt : ∀ T ∈ S, @Measurable Configuration ℝ≥0∞ m inferInstance (fun ξ => μ ξ T) := by
    rintro _ ⟨a, b, _, rfl⟩
    simp only [μ, Measure.restrict_apply measurableSet_Icc, D, Icc_inter_Icc]
    simpa only [Rat.cast_max, Rat.cast_min, Rat.cast_neg, Rat.cast_natCast] using
      hEval (max a (-(j : ℚ))) (min b (j : ℚ))
  have hμ : @Measurable Configuration (Measure ℝ) m inferInstance μ :=
    @Measurable.measure_of_isPiSystem _ _ m _ μ _ S hgen hpi hInt hMass
  have hEvalA := (Measure.measurable_coe hA).comp hμ
  exact (show (fun ξ : Configuration => (id ξ).mass A) = (fun ξ => μ ξ A) from
    funext fun ξ => (Measure.restrict_eq_self ξ.mass hSub).symm) ▸ hEvalA

theorem rationalIntervalCounts_injective : Function.Injective rationalIntervalCounts := by
  intro ξ η he
  have hs : MeasurableSet[MeasurableSpace.comap rationalIntervalCounts inferInstance]
      ({ξ} : Set Configuration) :=
    measurableSpace_eq_comap_rationalIntervalCounts.le _ (measurableSet_singleton ξ)
  obtain ⟨B, _hB, hpre⟩ := hs
  have hξ : rationalIntervalCounts ξ ∈ B := by
    change ξ ∈ rationalIntervalCounts ⁻¹' B
    rw [hpre]
    simp
  have hη : η ∈ ({ξ} : Set Configuration) := by
    rw [← hpre]
    change rationalIntervalCounts η ∈ B
    rw [← he]
    exact hξ
  exact (mem_singleton_iff.mp hη).symm

theorem measurableEmbedding_rationalIntervalCounts : MeasurableEmbedding rationalIntervalCounts :=
  measurable_rationalIntervalCounts.measurableEmbedding rationalIntervalCounts_injective

end Configuration

/-- The countable rational-window code for a finite configuration product. -/
def jointRationalCountCode (J : Finset ℝ) (x : J → Configuration) (a : J × (ℚ × ℚ)) : ℕ :=
  Configuration.rationalIntervalCounts (x a.1) a.2

theorem measurable_jointRationalCountCode (J : Finset ℝ) : Measurable (jointRationalCountCode J) :=
  measurable_pi_iff.mpr fun a => (measurable_pi_apply a.2).comp
    (Configuration.measurable_rationalIntervalCounts.comp (measurable_pi_apply a.1))

theorem jointRationalCountCode_injective (J : Finset ℝ) : Function.Injective (jointRationalCountCode J) := by
  intro x y h
  funext t
  apply Configuration.rationalIntervalCounts_injective
  funext a
  exact congrFun h (t, a)

theorem measurableEmbedding_jointRationalCountCode (J : Finset ℝ) :
    MeasurableEmbedding (jointRationalCountCode J) :=
  (measurable_jointRationalCountCode J).measurableEmbedding (jointRationalCountCode_injective J)

/-- Finite joint rational-window count laws determine a finite configuration-product law. -/
theorem configuration_product_law_eq_of_joint_rational_counts (J : Finset ℝ)
    (μ ν : Measure (J → Configuration)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : ∀ I : Finset (J × (ℚ × ℚ)),
      μ.map (fun x => I.restrict (jointRationalCountCode J x)) =
        ν.map (fun x => I.restrict (jointRationalCountCode J x))) : μ = ν := by
  have hc := measurableEmbedding_jointRationalCountCode J
  have hmap : μ.map (jointRationalCountCode J) = ν.map (jointRationalCountCode J) := by
    apply ext_of_generate_finite (measurableCylinders (fun _ : J × (ℚ × ℚ) => ℕ))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    · intro A hA
      obtain ⟨I, T, hT, rfl⟩ := (mem_measurableCylinders A).mp hA
      have hI := congrArg (fun ρ : Measure (I → ℕ) => ρ T) (hfin I)
      have hmI : Measurable (fun x => I.restrict (jointRationalCountCode J x)) :=
        (Finset.measurable_restrict I).comp hc.measurable
      rw [Measure.map_apply hmI hT, Measure.map_apply hmI hT] at hI
      change (μ.map (jointRationalCountCode J)) (I.restrict ⁻¹' T) =
        (ν.map (jointRationalCountCode J)) (I.restrict ⁻¹' T)
      rw [Measure.map_apply hc.measurable (hT.preimage (Finset.measurable_restrict I)),
        Measure.map_apply hc.measurable (hT.preimage (Finset.measurable_restrict I))]
      exact hI
    · simp only [Measure.map_apply hc.measurable MeasurableSet.univ, preimage_univ, measure_univ]
  exact hc.map_injective hmap

/-- A finite joint count observation on the original coordinate-path space. -/
def pathJointRationalCounts (J : Finset ℝ) (I : Finset (J × (ℚ × ℚ)))
    (x : ℝ → Configuration) (a : I) : ℕ :=
  Configuration.rationalIntervalCounts (x a.val.1) a.val.2

theorem measurable_pathJointRationalCounts (J : Finset ℝ) (I : Finset (J × (ℚ × ℚ))) :
    Measurable (pathJointRationalCounts J I) :=
  measurable_pi_iff.mpr fun a => (measurable_pi_apply a.val.2).comp
    (Configuration.measurable_rationalIntervalCounts.comp (measurable_pi_apply (a.val.1 : ℝ)))

/-- Genuine reduction of configuration-process uniqueness to finite joint count
laws. The remaining premise concerns only natural-valued observation vectors. -/
theorem sameLawOn_of_joint_rational_counts (S : Set ℝ) (P Q : ConfigurationLaw)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hcounts : ∀ J : Finset ℝ, (↑J : Set ℝ) ⊆ S → ∀ I : Finset (J × (ℚ × ℚ)),
      P.map (pathJointRationalCounts J I) = Q.map (pathJointRationalCounts J I)) :
    SameLawOn S P Q := by
  intro J hJ
  let : IsProbabilityMeasure (marginals J P) := isProbabilityMeasure_marginals J P
  let : IsProbabilityMeasure (marginals J Q) := isProbabilityMeasure_marginals J Q
  apply configuration_product_law_eq_of_joint_rational_counts J (marginals J P) (marginals J Q)
  intro I
  have hm : Measurable (fun x : J → Configuration => I.restrict (jointRationalCountCode J x)) :=
    (Finset.measurable_restrict I).comp (measurable_jointRationalCountCode J)
  have hr : Measurable (fun x : ℝ → Configuration => fun j : J => x j) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℝ)
  rw [marginals, marginals, Measure.map_map hm hr, Measure.map_map hm hr]
  exact hcounts J hJ I

/-- A form of the uniqueness reduction using ordinary finite observation
vectors: repeated times and overlapping bounded Borel windows are allowed. -/
theorem sameLawOn_of_bounded_joint_count_laws (S : Set ℝ) (P Q : ConfigurationLaw)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hcounts : ∀ (m : ℕ) (t : Fin m → ℝ), (∀ i, t i ∈ S) →
      ∀ W : Fin m → Set ℝ, (∀ i, MeasurableSet (W i)) →
      (∀ i, Bornology.IsBounded (W i)) →
      P.map (fun x => fun i => (x (t i)).count (W i)) =
        Q.map (fun x => fun i => (x (t i)).count (W i))) : SameLawOn S P Q := by
  apply sameLawOn_of_joint_rational_counts S P Q
  intro J hJ I
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let t : Fin m → ℝ := fun i => (e i).val.1
  let W : Fin m → Set ℝ := fun i => Icc ((e i).val.2.1 : ℝ) ((e i).val.2.2 : ℝ)
  let obs := fun (x : ℝ → Configuration) (i : Fin m) => (x (t i)).count (W i)
  have hObs : Measurable obs := measurable_pi_iff.mpr fun i =>
    (Configuration.measurable_count measurableSet_Icc).comp (measurable_pi_apply (t i))
  have hfin : P.map obs = Q.map obs := hcounts m t
    (fun i => hJ (e i).val.1.property) W (fun _ => measurableSet_Icc) (fun _ => Metric.isBounded_Icc _ _)
  let decode := fun (z : Fin m → ℕ) (a : I) => z (e.symm a)
  have hd : Measurable decode := measurable_pi_iff.mpr fun a => measurable_pi_apply (e.symm a)
  have h := congrArg (fun ρ : Measure (Fin m → ℕ) => ρ.map decode) hfin
  rw [Measure.map_map hd hObs, Measure.map_map hd hObs] at h
  have he : decode ∘ obs = pathJointRationalCounts J I := by
    funext x a
    change (x ((e (e.symm a)).val.1 : ℝ)).count
        (Icc ((e (e.symm a)).val.2.1 : ℝ) ((e (e.symm a)).val.2.2 : ℝ)) = _
    rw [e.apply_symm_apply]
    rfl
  rw [he] at h
  exact h

end
end InfiniteDyson
