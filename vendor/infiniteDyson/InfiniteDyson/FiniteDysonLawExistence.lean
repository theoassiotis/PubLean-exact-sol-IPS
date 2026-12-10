module

public import InfiniteDyson.FiniteStrongDysonExistence
public import InfiniteDyson.ScalarWienerLaw
public import InfiniteDyson.ConfigurationSimple
public import InfiniteDyson.FiniteConfigurationConvergence
public import Mathlib.Data.Finset.Sort

/-! Finite simple Dyson laws on the canonical countable Wiener space.
The finite SDE existence and the measurable configuration pushforward are
proved here; no determinantal kernel identification or repeated-root entrance
claim is included. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace InfiniteDyson
noncomputable section

/-- The finite active row, regarded as a configuration with multiplicity. -/
def finiteParticleConfiguration (I : Finset ℤ) (x : ℤ → ℝ) : Configuration :=
  Configuration.ofTuple (fun k : Fin I.card => x (I.equivFin.symm k))

theorem finiteParticleConfiguration_mass (I : Finset ℤ) (x : ℤ → ℝ) :
    (finiteParticleConfiguration I x).mass = countingMeasure I x := by
  change (∑ k : Fin I.card, Measure.dirac (x (I.equivFin.symm k))) =
    ∑ i ∈ I, Measure.dirac (x i)
  rw [← Finset.sum_coe_sort I]
  exact I.equivFin.symm.sum_comp (fun i : I => Measure.dirac (x i))

theorem measurable_finiteParticleConfiguration (I : Finset ℤ) :
    Measurable (finiteParticleConfiguration I) :=
  (Configuration.continuous_ofTuple I.card).measurable.comp
    (Measurable.of_eval fun k => measurable_pi_apply (I.equivFin.symm k : ℤ))

theorem Configuration.simple_of_ordered_countingMeasure (ξ : Configuration)
    (I : Finset ℤ) (x : ℤ → ℝ) (hx : StrictMonoOn x (↑I : Set ℤ))
    (hξ : ξ.mass = countingMeasure I x) : ξ.Simple := by
  classical
  intro y
  rw [hξ, countingMeasure, Measure.finsetSum_apply]
  by_cases hy : ∃ i ∈ I, x i = y
  · obtain ⟨i, hi, hiy⟩ := hy
    have he : (∑ j ∈ I, Measure.dirac (x j) {y}) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [hiy]
      · intro j hj hji
        have hjy : x j ≠ y := fun h => hji (hx.injOn hj hi (h.trans hiy.symm))
        simp [hjy]
      · exact fun hn => (hn hi).elim
    rw [he]
  · have he : (∑ j ∈ I, Measure.dirac (x j) {y}) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjy : x j ≠ y := fun h => hy ⟨j, hj, h⟩
      simp [hjy]
    rw [he]
    exact zero_le

/-- An ordered finite initial row has an exact finite simple Dyson law.
The witness space is the countable product of continuous Brownian
paths, and the configuration pushforward is defined measurably everywhere. -/
theorem exists_finiteSimpleDysonLaw_of_ordered_countingMeasure
    (ξ : Configuration) (I : Finset ℤ) (x : ℤ → ℝ)
    (hx : StrictMonoOn x (↑I : Set ℤ)) (hξ : ξ.mass = countingMeasure I x) :
    ∃ P : ConfigurationLaw, FiniteSimpleDysonLaw ξ P ∧
      (∀ᵐ η ∂P, η 0 = ξ) := by
  let μ := CountableBrownianBasis.productMeasure scalarWienerLaw
  let F := CountableBrownianBasis.jointFiltration
  let B := CountableBrownianBasis.coordinate
  have hB : BrownianFamily μ F B := scalarWienerLaw_countableBrownianFamily
  obtain ⟨X, hX, _hStrong⟩ := exists_finite_strong_dyson hB I 2 (by norm_num) x hx
  let f : CountableBrownianBasis.Sample → ℝ → Configuration := fun ω t =>
    finiteParticleConfiguration I (fun i => X i t.toNNReal ω)
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro t
    apply (Configuration.continuous_ofTuple I.card).measurable.comp
    exact Measurable.of_eval fun k =>
      ((hX.1 (I.equivFin.symm k) (I.equivFin.symm k).property t.toNNReal).mono
        (F.le t.toNNReal) le_rfl)
  have he : ∀ᵐ ω ∂μ, ∀ t : Time,
      (f ω t).mass = countingMeasure I (fun i => X i t ω) := by
    exact Eventually.of_forall fun ω t => by
      simpa only [f, Real.toNNReal_coe] using
        finiteParticleConfiguration_mass I (fun i => X i t ω)
  have hzero : ∀ᵐ ω ∂μ, f ω 0 = ξ := by
    filter_upwards [hX.2, ae_all_iff.mpr fun i =>
      (hB.1 i).1.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω hz
    apply Configuration.ext_mass
    rw [show (f ω 0).mass = countingMeasure I (fun i => X i 0 ω) by
      simpa only [f, Real.toNNReal_zero] using
        finiteParticleConfiguration_mass I (fun i => X i 0 ω), hξ]
    apply Finset.sum_congr rfl
    intro i hi
    have hh := (hω.2.2 i hi 0).2
    simpa only [NNReal.coe_zero, intervalIntegral.integral_same, hz, add_zero, mul_zero] using
      congrArg (fun r : ℝ => Measure.dirac r) hh
  let P : ConfigurationLaw := μ.map f
  refine ⟨P, ?_, ?_⟩
  · refine ⟨?_,
      ξ.simple_of_ordered_countingMeasure I x hx hξ, I, x, hx, hξ,
      μ, inferInstance, F, X, f, hB, hX, hf, he, ?_⟩
    · exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    · intro J hJ
      rfl
  · apply (ae_map_iff hf.aemeasurable ?_).mpr hzero
    exact measurableSet_eq_fun (measurable_pi_apply 0) measurable_const

/-- Every simple configuration with finite prescribed cardinality admits an
ordered integer-labelled enumeration. The empty configuration is included. -/
theorem Configuration.exists_ordered_countingMeasure_of_hasCardinality
    (ξ : Configuration) (hξ : ξ.Simple) {n : ℕ} (hn : HasCardinality ξ n) :
    ∃ I : Finset ℤ, ∃ x : ℤ → ℝ,
      StrictMonoOn x (↑I : Set ℤ) ∧ ξ.mass = countingMeasure I x := by
  classical
  obtain ⟨A, _hA, _hOne, hRep⟩ := ξ.exists_finset_sum_dirac_of_inside
    MeasurableSet.univ (by simp [Configuration.Inside]) hn hξ
  let e : Fin A.card ↪ ℤ :=
    ⟨fun k => (k.val : ℤ), fun i j hij => Fin.ext (Int.ofNat.inj hij)⟩
  let I : Finset ℤ := Finset.univ.map e
  let y : Fin A.card → ℝ := A.orderEmbOfFin rfl
  let x : ℤ → ℝ := Function.extend e y (fun _ => 0)
  have he (k : Fin A.card) : x (e k) = y k := e.injective.extend_apply _ _ k
  have hx : StrictMonoOn x (↑I : Set ℤ) := by
    intro i hi j hj hij
    obtain ⟨k, _hk, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨l, _hl, rfl⟩ := Finset.mem_map.mp hj
    rw [he, he]
    apply (A.orderEmbOfFin rfl).strictMono
    apply Fin.mk_lt_mk.mpr
    change (k.val : ℤ) < l.val at hij
    exact_mod_cast hij
  refine ⟨I, x, hx, ?_⟩
  rw [hRep]
  symm
  change (∑ i ∈ I, Measure.dirac (x i)) = ∑ a ∈ A, Measure.dirac a
  simp only [I, Finset.sum_map, he]
  rw [← Finset.sum_coe_sort A]
  exact (A.orderIsoOfFin rfl).toEquiv.sum_comp (fun a : A => Measure.dirac (a : ℝ))

/-- Arbitrary finite simple initial configurations have a finite simple Dyson
law, with the actual initial multiset preserved by the pushforward. -/
theorem exists_finiteSimpleDysonLaw_of_hasCardinality
    (ξ : Configuration) (hξ : ξ.Simple) {n : ℕ} (hn : HasCardinality ξ n) :
    ∃ P : ConfigurationLaw, FiniteSimpleDysonLaw ξ P ∧ (∀ᵐ η ∂P, η 0 = ξ) := by
  obtain ⟨I, x, hx, hmass⟩ := ξ.exists_ordered_countingMeasure_of_hasCardinality hξ hn
  exact exists_finiteSimpleDysonLaw_of_ordered_countingMeasure ξ I x hx hmass

/-- Finite total mass of an integer-valued locally finite configuration is
a natural number. This also excludes an infinite collection of unit atoms. -/
theorem Configuration.exists_hasCardinality_of_isFiniteMeasure
    (ξ : Configuration) [IsFiniteMeasure ξ.mass] : ∃ n : ℕ, HasCardinality ξ n := by
  classical
  have hs : ξ.mass.support.Finite := by
    by_contra hf
    obtain ⟨n, hn⟩ := exists_nat_gt (ξ.mass univ).toReal
    obtain ⟨A, hA, hcard⟩ := Set.Infinite.exists_subset_card_eq hf n
    have hle : (A.card : ℝ≥0∞) ≤ ξ.mass (A : Set ℝ) := by
      rw [← sum_measure_singleton]
      simpa using Finset.sum_le_sum (fun y hy =>
        ξ.one_le_measure_singleton_of_mem_support (hA hy))
    have hb := ENNReal.toReal_mono (measure_ne_top ξ.mass univ)
      (hle.trans (measure_mono (subset_univ _)))
    rw [hcard, ENNReal.toReal_natCast] at hb
    exact (not_le_of_gt hn) hb
  obtain ⟨n, hn⟩ := ξ.naturalMass ξ.mass.support hs.measurableSet hs.isBounded
  have hfull : ξ.mass ξ.mass.support = ξ.mass univ :=
    (ae_mem_iff_measure_eq hs.measurableSet.nullMeasurableSet).mp Measure.support_mem_ae
  exact ⟨n, hfull.symm.trans hn⟩

/-- Every finite simple configuration admits the exact finite
Dyson law; Brownian and SDE existence are both discharged. -/
theorem exists_finiteSimpleDysonLaw (ξ : Configuration) [IsFiniteMeasure ξ.mass]
    (hξ : ξ.Simple) :
    ∃ P : ConfigurationLaw, FiniteSimpleDysonLaw ξ P ∧ (∀ᵐ η ∂P, η 0 = ξ) := by
  obtain ⟨n, hn⟩ := ξ.exists_hasCardinality_of_isFiniteMeasure
  exact exists_finiteSimpleDysonLaw_of_hasCardinality ξ hξ hn

/-- The approximating finite simple laws in the entrance definition exist for
every finite multiset of the prescribed cardinality. -/
theorem exists_finiteSimpleDysonLaw_approximation {ξ : Configuration} {n : ℕ}
    (hξ : HasCardinality ξ n) :
    ∃ ξN : ℕ → Configuration, ∃ PN : ℕ → ConfigurationLaw,
      (∀ N, HasCardinality (ξN N) n ∧ FiniteSimpleDysonLaw (ξN N) (PN N)) ∧
      Tendsto ξN atTop (𝓝 ξ) := by
  obtain ⟨ξN, hN, hlim⟩ := Configuration.exists_simple_approximation_of_hasCardinality hξ
  choose PN hPN using fun N =>
    exists_finiteSimpleDysonLaw_of_hasCardinality (ξN N) (hN N).2 (hN N).1
  exact ⟨ξN, PN, fun N => ⟨(hN N).1, (hPN N).1⟩, hlim⟩

end
end InfiniteDyson
