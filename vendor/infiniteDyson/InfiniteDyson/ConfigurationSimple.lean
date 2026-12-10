module

public import InfiniteDyson.ConfigurationCountDetermination

/-! Measurability of simplicity on the configuration Borel space.
The rational-interval separation proof is a narrow port from SineBetaDLR
ConfigurationSimple.lean,
adapted through the mass, restriction and finite atomic representation. -/

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal BigOperators

namespace InfiniteDyson.Configuration

noncomputable section

/-- Restriction preserves simplicity. -/
theorem restrict_simple {γ : Configuration} (hγ : γ.Simple) {A : Set ℝ}
    (hA : MeasurableSet A) : (γ.restrict A hA).Simple := by
  intro y
  exact (Measure.restrict_apply_le _ _).trans (hγ y)

/-- A carried simple configuration has unit atomic coefficients. -/
theorem exists_finset_sum_dirac_of_inside (γ : Configuration) {s : Set ℝ} {n : ℕ}
    (hs : MeasurableSet s) (hi : γ ∈ Inside s) (hn : γ.mass s = n) (hγ : γ.Simple) :
    ∃ X : Finset ℝ, (↑X : Set ℝ) ⊆ s ∧ (∀ x ∈ X, γ.mass {x} = 1) ∧
      γ.mass = ∑ x ∈ X, Measure.dirac x := by
  obtain ⟨X, hXs, hNat, hRep⟩ := γ.exists_finset_sum_smul_dirac_of_inside hs hi hn
  have hOne : ∀ x ∈ X, γ.mass {x} = 1 := by
    intro x hx
    obtain ⟨k, hk, hEq⟩ := hNat x hx
    apply le_antisymm (hγ x)
    rw [hEq]
    exact_mod_cast hk
  refine ⟨X, hXs, hOne, ?_⟩
  rw [hRep]
  exact Finset.sum_congr rfl fun x hx => by rw [hOne x hx, one_smul]

private theorem exists_separation (X : Finset ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ε ≤ |x - y| := by
  let pairs := (X.product X).filter fun p => p.1 ≠ p.2
  let distances := insert 1 (pairs.image fun p => |p.1 - p.2|)
  have hne : distances.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨distances.min' hne, ?_, ?_⟩
  · have hmem := distances.min'_mem hne
    rcases Finset.mem_insert.mp hmem with heq | himage
    · rw [heq]
      exact zero_lt_one
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp himage
    rw [← heq]
    exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
  · intro x hx y hy hxy
    apply Finset.min'_le
    exact Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩)

private def boundedBox (m : ℕ) : Set ℝ := Icc (-(m : ℝ)) (m : ℝ)

private theorem simple_iff_forall_rational_intervals (γ : Configuration) :
    γ.Simple ↔ ∀ m : ℕ, ∃ δ : ℚ, 0 < (δ : ℝ) ∧
      ∀ p q : ℚ, Icc (p : ℝ) (q : ℝ) ⊆ boundedBox m →
        (q : ℝ) - p < δ → γ.mass (Icc (p : ℝ) (q : ℝ)) ≤ 1 := by
  constructor
  · intro hγ m
    have hb : MeasurableSet (boundedBox m) := measurableSet_Icc
    have hbounded : Bornology.IsBounded (boundedBox m) := Metric.isBounded_Icc _ _
    let η := γ.restrict _ hb
    obtain ⟨X, _, _, hX⟩ := η.exists_finset_sum_dirac_of_inside hb (γ.restrict_inside hb)
      (γ.restrict_fibre hb hbounded).2 (restrict_simple hγ hb)
    obtain ⟨ε, hε, hsep⟩ := exists_separation X
    obtain ⟨δ, hδ, hδε⟩ := exists_rat_btwn hε
    refine ⟨δ, hδ, ?_⟩
    intro p q hsub hwidth
    let J := Icc (p : ℝ) (q : ℝ)
    have hcard : (X.filter fun x => x ∈ J).card ≤ 1 := by
      apply Finset.card_le_one_iff.mpr
      intro x y hx hy
      by_contra hne
      obtain ⟨hxX, hxp, hxq⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyX, hyp, hyq⟩ := Finset.mem_filter.mp hy
      have hdist : |x - y| ≤ (q : ℝ) - p := abs_le.mpr
        ⟨by change (p : ℝ) ≤ x at hxp; change y ≤ (q : ℝ) at hyq; linarith,
          by change (p : ℝ) ≤ y at hyp; change x ≤ (q : ℝ) at hxq; linarith⟩
      exact (not_lt_of_ge (hsep x hxX y hyX hne)) ((hdist.trans_lt hwidth).trans hδε)
    change γ.mass J ≤ 1
    rw [← Measure.restrict_eq_self γ.mass hsub]
    change η.mass J ≤ 1
    rw [hX, Measure.finsetSum_apply]
    calc
      (∑ x ∈ X, Measure.dirac x J) = ∑ x ∈ X.filter (fun y => y ∈ J), (1 : ℝ≥0∞) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun x _ => by by_cases hx : x ∈ J <;> simp [Measure.dirac_apply, hx])
      _ = ((X.filter fun y => y ∈ J).card : ℝ≥0∞) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  · intro h x
    obtain ⟨m, hm⟩ := exists_nat_gt |x|
    obtain ⟨δ, hδ, hδsmall⟩ := h m
    have hmlo : -(m : ℝ) < x := (neg_lt_neg hm).trans_le (neg_abs_le x)
    have hmhi : x < (m : ℝ) := (le_abs_self x).trans_lt hm
    obtain ⟨p, hp, hpx⟩ := exists_rat_btwn
      (max_lt hmlo (sub_lt_self x (half_pos hδ)))
    obtain ⟨q, hxq, hq⟩ := exists_rat_btwn
      (lt_min hmhi (lt_add_of_pos_right x (half_pos hδ)))
    have hpBox : -(m : ℝ) < (p : ℝ) := (le_max_left _ _).trans_lt hp
    have hqBox : (q : ℝ) < (m : ℝ) := hq.trans_le (min_le_left _ _)
    have hpε : x - (δ : ℝ) / 2 < (p : ℝ) := (le_max_right _ _).trans_lt hp
    have hqε : (q : ℝ) < x + (δ : ℝ) / 2 := hq.trans_le (min_le_right _ _)
    have hsub : Icc (p : ℝ) (q : ℝ) ⊆ boundedBox m :=
      Icc_subset_Icc hpBox.le hqBox.le
    calc
      γ.mass {x} ≤ γ.mass (Icc (p : ℝ) (q : ℝ)) :=
        measure_mono (singleton_subset_iff.mpr ⟨hpx.le, hxq.le⟩)
      _ ≤ 1 := hδsmall p q hsub (by linarith)

theorem measurableSet_simple : MeasurableSet {γ : Configuration | γ.Simple} := by
  simp_rw [simple_iff_forall_rational_intervals, ofPred_forall, ofPred_exists]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iUnion
  intro δ
  rw [show {γ : Configuration | 0 < (δ : ℝ) ∧
      ∀ p q : ℚ, Icc (p : ℝ) (q : ℝ) ⊆ boundedBox m →
        (q : ℝ) - p < δ → γ.mass (Icc (p : ℝ) (q : ℝ)) ≤ 1} =
      {γ : Configuration | 0 < (δ : ℝ)} ∩
        ⋂ p : ℚ, ⋂ q : ℚ, ⋂ (_ : Icc (p : ℝ) (q : ℝ) ⊆ boundedBox m),
          ⋂ (_ : (q : ℝ) - p < δ),
            {γ : Configuration | γ.mass (Icc (p : ℝ) (q : ℝ)) ≤ 1} by
    ext γ
    simp]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun p =>
    MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_configuration_mass_apply measurableSet_Icc) measurable_const)

end

end InfiniteDyson.Configuration
