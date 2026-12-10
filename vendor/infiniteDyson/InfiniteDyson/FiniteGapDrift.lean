module

public import InfiniteDyson.RegularReciprocal
public import Mathlib.Tactic

/-! Deterministic finite gap drifts and exterior compression in
Assiotis–Li, arXiv:2609.26386v1, Lemma 8.14(ii), especially (8.15).
Gap label `i` represents the paper's half-integer label `i + 1/2`. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

/-- The adjacent-particle interaction difference from Lemma 8.14(ii). -/
def finiteGapDrift (I : Finset ℤ) (x : ℤ → ℝ) (i : ℤ) : ℝ :=
  finiteDrift I x (i + 1) - finiteDrift I x i

/-- The nonnegative compression contributed by particles outside the
smaller label interval in (8.15). -/
def exteriorGapCompression (I J : Finset ℤ) (x : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑ k ∈ J \ I, realGaps x i / (|x (i + 1) - x k| * |x i - x k|)

/-- The zero diagonal permits including the omitted particle in the sum. -/
theorem finiteDrift_eq_sum (I : Finset ℤ) (x : ℤ → ℝ) (i : ℤ) :
    finiteDrift I x i = ∑ k ∈ I, (x i - x k)⁻¹ := by
  classical
  unfold finiteDrift
  by_cases hi : i ∈ I
  · rw [← Finset.sum_erase_add _ _ hi]
    simp
  · rw [Finset.erase_eq_of_notMem hi]

/-- Finite adjacent interaction differences are a single finite sum. -/
theorem finiteGapDrift_eq_sum (I : Finset ℤ) (x : ℤ → ℝ) (i : ℤ) :
    finiteGapDrift I x i = ∑ k ∈ I, ((x (i + 1) - x k)⁻¹ - (x i - x k)⁻¹) := by
  rw [finiteGapDrift, finiteDrift_eq_sum, finiteDrift_eq_sum, Finset.sum_sub_distrib]

/-- A particle on either side of an adjacent pair compresses its gap by
exactly the summand displayed after (8.15). -/
theorem reciprocal_difference_eq_neg_compression {a b c : ℝ}
    (hab : a < b) (hc : c < a ∨ b < c) :
    (b - c)⁻¹ - (a - c)⁻¹ = -(b - a) / (|b - c| * |a - c|) := by
  rcases hc with hc | hc
  · rw [abs_of_pos (by linarith : 0 < b - c), abs_of_pos (by linarith : 0 < a - c)]
    field_simp [ne_of_gt (by linarith : 0 < b - c), ne_of_gt (by linarith : 0 < a - c)]
    ring
  · rw [abs_of_neg (by linarith : b - c < 0), abs_of_neg (by linarith : a - c < 0)]
    field_simp [ne_of_lt (by linarith : b - c < 0), ne_of_lt (by linarith : a - c < 0)]
    ring

/-- Pointwise exterior-particle identity in the proof of (8.15). -/
theorem interval_exterior_reciprocal_difference {l u i k : ℤ} {x : ℤ → ℝ}
    {J : Finset ℤ} (hsub : Finset.Icc l u ⊆ J) (hx : StrictMonoOn x (↑J : Set ℤ))
    (hi : i ∈ Finset.Icc l u) (hi1 : i + 1 ∈ Finset.Icc l u)
    (hk : k ∈ J \ Finset.Icc l u) :
    (x (i + 1) - x k)⁻¹ - (x i - x k)⁻¹ =
      -(realGaps x i) / (|x (i + 1) - x k| * |x i - x k|) := by
  apply reciprocal_difference_eq_neg_compression (hx (hsub hi) (hsub hi1) (by omega))
  have hkJ : k ∈ J := (Finset.mem_sdiff.mp hk).1
  have hkI : k ∉ Finset.Icc l u := (Finset.mem_sdiff.mp hk).2
  simp only [Finset.mem_Icc] at hi hi1 hkI
  by_cases hkl : k < l
  · exact Or.inl (hx hkJ (hsub (Finset.mem_Icc.mpr hi)) (by omega))
  · exact Or.inr (hx (hsub (Finset.mem_Icc.mpr hi1)) hkJ (by omega))

/-- The exterior compression in (8.15) is nonnegative. -/
theorem exteriorGapCompression_nonneg {l u i : ℤ} {J : Finset ℤ} {x : ℤ → ℝ}
    (hsub : Finset.Icc l u ⊆ J) (hx : StrictMonoOn x (↑J : Set ℤ))
    (hi : i ∈ Finset.Icc l u) (hi1 : i + 1 ∈ Finset.Icc l u) :
    0 ≤ exteriorGapCompression (Finset.Icc l u) J x i := by
  have hg : 0 < realGaps x i := sub_pos.mpr (hx (hsub hi) (hsub hi1) (by omega))
  exact Finset.sum_nonneg fun k _ => div_nonneg hg.le (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- The exact finite restriction identity (8.15): removing exterior
particles removes their nonnegative compression of an internal gap. -/
theorem finiteGapDrift_eq_internal_sub_exterior {l u i : ℤ} {J : Finset ℤ} {x : ℤ → ℝ}
    (hsub : Finset.Icc l u ⊆ J) (hx : StrictMonoOn x (↑J : Set ℤ))
    (hi : i ∈ Finset.Icc l u) (hi1 : i + 1 ∈ Finset.Icc l u) :
    finiteGapDrift J x i = finiteGapDrift (Finset.Icc l u) x i -
      exteriorGapCompression (Finset.Icc l u) J x i := by
  let f := fun k => (x (i + 1) - x k)⁻¹ - (x i - x k)⁻¹
  have hs : (∑ k ∈ J, f k) = (∑ k ∈ Finset.Icc l u, f k) +
      ∑ k ∈ J \ Finset.Icc l u, f k := by
    rw [add_comm]
    exact (Finset.sum_sdiff hsub).symm
  rw [finiteGapDrift_eq_sum, finiteGapDrift_eq_sum]
  change (∑ k ∈ J, f k) = (∑ k ∈ Finset.Icc l u, f k) - _
  rw [hs]
  congr 1
  unfold exteriorGapCompression
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  simpa only [neg_div] using interval_exterior_reciprocal_difference hsub hx hi hi1 hk

/-- Exterior particles in a larger finite interval can only decrease the
interaction drift of an internal gap. -/
theorem finiteGapDrift_Icc_le_internal {l u L U i : ℤ} {x : ℤ → ℝ}
    (hLl : L ≤ l) (huU : u ≤ U) (hx : StrictMonoOn x (Set.Icc L U))
    (hi : i ∈ Finset.Icc l u) (hi1 : i + 1 ∈ Finset.Icc l u) :
    finiteGapDrift (Finset.Icc L U) x i ≤ finiteGapDrift (Finset.Icc l u) x i := by
  have hsub : Finset.Icc l u ⊆ Finset.Icc L U := Finset.Icc_subset_Icc hLl huU
  have hx' : StrictMonoOn x (↑(Finset.Icc L U) : Set ℤ) := by simpa using hx
  rw [finiteGapDrift_eq_internal_sub_exterior hsub hx' hi hi1]
  exact sub_le_self _ (exteriorGapCompression_nonneg hsub hx' hi hi1)

/-- Separating the two mutual interactions gives the finite gap drift as
`2/gap` minus the sum of all remaining compression terms. -/
theorem finiteGapDrift_eq_two_div_sub_sum (J : Finset ℤ) (x : ℤ → ℝ) (i : ℤ)
    (hx : StrictMonoOn x (↑J : Set ℤ)) (hi : i ∈ J) (hi1 : i + 1 ∈ J) :
    finiteGapDrift J x i = 2 / realGaps x i -
      ∑ k ∈ (J.erase i).erase (i + 1),
        realGaps x i / (|x (i + 1) - x k| * |x i - x k|) := by
  let f := fun k => (x (i + 1) - x k)⁻¹ - (x i - x k)⁻¹
  have hi1e : i + 1 ∈ J.erase i := Finset.mem_erase.mpr ⟨by omega, hi1⟩
  have hs : (∑ k ∈ J, f k) = (∑ k ∈ (J.erase i).erase (i + 1), f k) + f (i + 1) + f i := by
    rw [← Finset.sum_erase_add J f hi, ← Finset.sum_erase_add (J.erase i) f hi1e]
  have hreverse : (x i - x (i + 1))⁻¹ = -(realGaps x i)⁻¹ := by
    rw [show x i - x (i + 1) = -(realGaps x i) from by dsimp [realGaps]; ring, inv_neg]
  have hfi : f i = (realGaps x i)⁻¹ := by simp [f, realGaps]
  have hfi1 : f (i + 1) = (realGaps x i)⁻¹ := by
    simp only [f, sub_self, inv_zero, hreverse, zero_sub, neg_neg]
  have he : (∑ k ∈ (J.erase i).erase (i + 1), f k) =
      -(∑ k ∈ (J.erase i).erase (i + 1),
        realGaps x i / (|x (i + 1) - x k| * |x i - x k|)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hki1 := Finset.ne_of_mem_erase hk
    have hke := Finset.mem_of_mem_erase hk
    have hki := Finset.ne_of_mem_erase hke
    have hkJ := Finset.mem_of_mem_erase hke
    have hside : x k < x i ∨ x (i + 1) < x k := by
      by_cases hlt : k < i
      · exact Or.inl (hx hkJ hi hlt)
      · exact Or.inr (hx hi1 hkJ (by omega))
    simpa only [f, realGaps, neg_div] using
      reciprocal_difference_eq_neg_compression (hx hi hi1 (by omega)) hside
  rw [finiteGapDrift_eq_sum]
  change (∑ k ∈ J, f k) = _
  rw [hs, he, hfi, hfi1]
  simp only [div_eq_mul_inv]
  ring

/-- Telescoping makes a segment distance monotone in all its internal gaps. -/
theorem particle_distance_le_of_realGaps_le {l u a b : ℤ} {x y : ℤ → ℝ}
    (ha : a ∈ Finset.Icc l u) (hb : b ∈ Finset.Icc l u) (hab : a ≤ b)
    (hg : ∀ k ∈ Finset.Ico l u, realGaps x k ≤ realGaps y k) :
    x b - x a ≤ y b - y a := by
  rw [← sum_realGaps_Ico x hab, ← sum_realGaps_Ico y hab]
  apply Finset.sum_le_sum
  intro k hk
  apply hg k
  simp only [Finset.mem_Icc] at ha hb
  simp only [Finset.mem_Ico] at hk ⊢
  omega

/-- Absolute particle distances on an ordered interval increase when all
internal gaps increase, by the telescoping segment identity. -/
theorem abs_particle_sub_le_of_realGaps_le {l u a b : ℤ} {x y : ℤ → ℝ}
    (hx : StrictMonoOn x (Set.Icc l u)) (hy : StrictMonoOn y (Set.Icc l u))
    (ha : a ∈ Finset.Icc l u) (hb : b ∈ Finset.Icc l u)
    (hg : ∀ k ∈ Finset.Ico l u, realGaps x k ≤ realGaps y k) :
    |x a - x b| ≤ |y a - y b| := by
  have ha' : a ∈ Set.Icc l u := Finset.mem_Icc.mp ha
  have hb' : b ∈ Set.Icc l u := Finset.mem_Icc.mp hb
  by_cases hab : a ≤ b
  · rw [abs_of_nonpos (sub_nonpos.mpr (hx.monotoneOn ha' hb' hab)),
      abs_of_nonpos (sub_nonpos.mpr (hy.monotoneOn ha' hb' hab))]
    have hd := particle_distance_le_of_realGaps_le ha hb hab hg
    linarith
  · have hba : b ≤ a := le_of_not_ge hab
    rw [abs_of_nonneg (sub_nonneg.mpr (hx.monotoneOn hb' ha' hba)),
      abs_of_nonneg (sub_nonneg.mpr (hy.monotoneOn hb' ha' hba))]
    exact particle_distance_le_of_realGaps_le hb ha hba hg

/-- At equal own gap, enlarging the other internal gaps decreases every
off-diagonal compression term, the pointwise comparison prerequisite. -/
theorem gap_compression_antitone_at_equal_gap {l u i k : ℤ} {x y : ℤ → ℝ}
    (hx : StrictMonoOn x (Set.Icc l u)) (hy : StrictMonoOn y (Set.Icc l u))
    (hi : i ∈ Finset.Icc l u) (hi1 : i + 1 ∈ Finset.Icc l u)
    (hk : k ∈ ((Finset.Icc l u).erase i).erase (i + 1))
    (hg : ∀ j ∈ Finset.Ico l u, realGaps x j ≤ realGaps y j)
    (heq : realGaps x i = realGaps y i) :
    realGaps y i / (|y (i + 1) - y k| * |y i - y k|) ≤
      realGaps x i / (|x (i + 1) - x k| * |x i - x k|) := by
  have hki1 := Finset.ne_of_mem_erase hk
  have hke := Finset.mem_of_mem_erase hk
  have hki := Finset.ne_of_mem_erase hke
  have hkI := Finset.mem_of_mem_erase hke
  have hi' : i ∈ Set.Icc l u := Finset.mem_Icc.mp hi
  have hi1' : i + 1 ∈ Set.Icc l u := Finset.mem_Icc.mp hi1
  have hk' : k ∈ Set.Icc l u := Finset.mem_Icc.mp hkI
  have hδ : 0 < realGaps x i := sub_pos.mpr (hx hi' hi1' (by omega))
  have hp1 : 0 < |x (i + 1) - x k| := abs_pos.mpr
    (sub_ne_zero.mpr (fun h => hki1 (hx.injOn hi1' hk' h).symm))
  have hp0 : 0 < |x i - x k| := abs_pos.mpr
    (sub_ne_zero.mpr (fun h => hki (hx.injOn hi' hk' h).symm))
  have hd : |x (i + 1) - x k| * |x i - x k| ≤ |y (i + 1) - y k| * |y i - y k| :=
    mul_le_mul (abs_particle_sub_le_of_realGaps_le hx hy hi1 hkI hg)
      (abs_particle_sub_le_of_realGaps_le hx hy hi hkI hg) (abs_nonneg _) (abs_nonneg _)
  rw [← heq]
  exact div_le_div_of_nonneg_left hδ.le (mul_pos hp1 hp0) hd

/-- Quasimonotonicity needed for same-driver finite gap comparison:
when the distinguished gap is equal, a coordinatewise larger internal gap
vector has a larger finite gap drift. -/
theorem finiteGapDrift_mono_at_equal_gap {l u i : ℤ} {x y : ℤ → ℝ}
    (hx : StrictMonoOn x (Set.Icc l u)) (hy : StrictMonoOn y (Set.Icc l u))
    (hi : i ∈ Finset.Ico l u)
    (hg : ∀ j ∈ Finset.Ico l u, realGaps x j ≤ realGaps y j)
    (heq : realGaps x i = realGaps y i) :
    finiteGapDrift (Finset.Icc l u) x i ≤ finiteGapDrift (Finset.Icc l u) y i := by
  have hi0 : i ∈ Finset.Icc l u := by simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Icc]; omega
  have hi1 : i + 1 ∈ Finset.Icc l u := by simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Icc]; omega
  have hx' : StrictMonoOn x (↑(Finset.Icc l u) : Set ℤ) := by simpa using hx
  have hy' : StrictMonoOn y (↑(Finset.Icc l u) : Set ℤ) := by simpa using hy
  rw [finiteGapDrift_eq_two_div_sub_sum _ x i hx' hi0 hi1,
    finiteGapDrift_eq_two_div_sub_sum _ y i hy' hi0 hi1, heq]
  simpa only [heq] using sub_le_sub_left (Finset.sum_le_sum
    (fun k hk => gap_compression_antitone_at_equal_gap hx hy hi0 hi1 hk hg heq)) (2 / realGaps y i)

/-- The finite gap drift depends only on the internal gaps, so particle
reconstruction up to translation in Lemma 8.14(ii) is harmless. -/
theorem finiteGapDrift_eq_of_realGaps_eq {l u i : ℤ} {x y : ℤ → ℝ}
    (hx : StrictMonoOn x (Set.Icc l u)) (hy : StrictMonoOn y (Set.Icc l u))
    (hi : i ∈ Finset.Ico l u)
    (hg : ∀ j ∈ Finset.Ico l u, realGaps x j = realGaps y j) :
    finiteGapDrift (Finset.Icc l u) x i = finiteGapDrift (Finset.Icc l u) y i := by
  apply le_antisymm
  · exact finiteGapDrift_mono_at_equal_gap hx hy hi (fun j hj => (hg j hj).le) (hg i hi)
  · exact finiteGapDrift_mono_at_equal_gap hy hx hi (fun j hj => (hg j hj).symm.le) (hg i hi).symm

/-- The drift inequality at a contact gap for the mixed-boundary comparison
of Lemma 8.14(ii): the larger external system has additional compression. -/
theorem finiteGapDrift_comparison_with_exterior {l u i : ℤ} {J : Finset ℤ} {x y : ℤ → ℝ}
    (hsub : Finset.Icc l u ⊆ J)
    (hx : StrictMonoOn x (Set.Icc l u)) (hy : StrictMonoOn y (↑J : Set ℤ))
    (hi : i ∈ Finset.Ico l u)
    (hg : ∀ j ∈ Finset.Ico l u, realGaps y j ≤ realGaps x j)
    (heq : realGaps y i = realGaps x i) :
    finiteGapDrift J y i ≤ finiteGapDrift (Finset.Icc l u) x i := by
  have hyI : StrictMonoOn y (Set.Icc l u) := by
    intro a ha b hb hab
    exact hy (hsub (Finset.mem_Icc.mpr ha)) (hsub (Finset.mem_Icc.mpr hb)) hab
  have hi0 : i ∈ Finset.Icc l u := by simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Icc]; omega
  have hi1 : i + 1 ∈ Finset.Icc l u := by simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Icc]; omega
  calc
    finiteGapDrift J y i ≤ finiteGapDrift (Finset.Icc l u) y i := by
      rw [finiteGapDrift_eq_internal_sub_exterior hsub hy hi0 hi1]
      exact sub_le_self _ (exteriorGapCompression_nonneg hsub hy hi0 hi1)
    _ ≤ finiteGapDrift (Finset.Icc l u) x i := finiteGapDrift_mono_at_equal_gap hyI hx hi hg heq

/-- Subtracting adjacent finite Dyson equations gives the exact finite gap
equation used immediately after Lemma 8.14 and in (8.15). The event works
simultaneously for all active adjacent labels and all times. -/
theorem FiniteDysonSolution.ae_adjacent_gap_equation
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B X : Particles Ω} {β : ℝ} {J : Finset ℤ} {x : ℤ → ℝ}
    (hX : FiniteDysonSolution P F B β J x X) :
    ∀ᵐ ω ∂P, ∀ i : ℤ, i ∈ J → i + 1 ∈ J → ∀ T : Time,
      IntervalIntegrable (fun r : ℝ => finiteGapDrift J (fun j => X j r.toNNReal ω) i)
        volume 0 (T : ℝ) ∧
      realGaps (fun j => X j T ω) i = realGaps x i + (B (i + 1) T ω - B i T ω) +
        β / 2 * ∫ r in (0 : ℝ)..(T : ℝ), finiteGapDrift J (fun j => X j r.toNNReal ω) i := by
  filter_upwards [hX.2] with ω hω
  intro i hi hi1 T
  have h0 := hω.2.2 i hi T
  have h1 := hω.2.2 (i + 1) hi1 T
  refine ⟨h1.1.sub h0.1, ?_⟩
  have hInt : (∫ r in (0 : ℝ)..(T : ℝ), finiteGapDrift J (fun j => X j r.toNNReal ω) i) =
      (∫ r in (0 : ℝ)..(T : ℝ), finiteDrift J (fun j => X j r.toNNReal ω) (i + 1)) -
      (∫ r in (0 : ℝ)..(T : ℝ), finiteDrift J (fun j => X j r.toNNReal ω) i) :=
    intervalIntegral.integral_sub h1.1 h0.1
  change X (i + 1) T ω - X i T ω = x (i + 1) - x i + _ + _
  rw [hInt, h1.2, h0.2]
  ring

end
end InfiniteDyson
