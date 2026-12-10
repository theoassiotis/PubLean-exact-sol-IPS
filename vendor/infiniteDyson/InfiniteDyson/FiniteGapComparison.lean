module

public import InfiniteDyson.FiniteDysonUniqueness
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Same-noise finite gap comparison for Assiotis–Li, Lemma 8.14(ii).
The elementary comparison argument uses squared positive parts and a proved
finite-dimensional Grönwall estimate. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

/-- Squaring the positive part removes the derivative corner at zero. -/
theorem hasDerivAt_max_zero_sq (a : ℝ) :
    HasDerivAt (fun r : ℝ => max r 0 ^ 2) (2 * max a 0) a := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [max_eq_right ha.le, mul_zero]
    apply (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ha] with r hr
    simp [max_eq_right hr.le]
  · subst a
    have hl : HasDerivWithinAt (fun r : ℝ => max r 0 ^ 2) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr_of_mem
      · intro r hr
        simp [max_eq_right hr]
      · simp
    have hr : HasDerivWithinAt (fun r : ℝ => max r 0 ^ 2) 0 (Ici 0) 0 := by
      have hs : HasDerivAt (fun r : ℝ => r ^ 2) 0 0 := by
        convert! (hasDerivAt_id (0 : ℝ)).pow 2 using 1
        simp
      apply hs.hasDerivWithinAt.congr_of_mem
      · intro r hr
        simp [max_eq_left hr]
      · simp
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ, max_self, mul_zero] using hl.union hr
  · rw [max_eq_left ha.le]
    have hs : HasDerivAt (fun r : ℝ => r ^ 2) (2 * a) a := by
      convert! (hasDerivAt_id a).pow 2 using 1
      simp
    apply hs.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ha] with r hr
    rw [max_eq_left hr.le]

/-- Finite-dimensional one-sided Grönwall comparison. Only the derivatives
of positive violations need an upper bound; negative coordinates contribute
zero to the squared positive-part energy. -/
theorem finite_comparison_of_one_sided_bound {ι : Type*} [Fintype ι]
    (d d' : ι → ℝ → ℝ) (hd : ∀ i t, HasDerivAt (d i) (d' i t) t)
    (K T : ℝ) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hzero : ∀ i, d i 0 ≤ 0)
    (hbound : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, 0 < d i t →
      d' i t ≤ K * ∑ j, max (d j t) 0) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ i, d i t ≤ 0 := by
  let p := fun i t => max (d i t) 0
  let E := fun t => ∑ i, p i t ^ 2
  let C := 2 * K * (Fintype.card ι : ℝ)
  let W := fun t => Real.exp (-C * t) * E t
  have hE (t : ℝ) : HasDerivAt E (∑ i, 2 * p i t * d' i t) t := by
    convert! HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (hasDerivAt_max_zero_sq (d i t)).comp t (hd i t)) using 1
  have hEbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (∑ i, 2 * p i t * d' i t) ≤ C * E t := by
    have hp (i : ι) : 0 ≤ p i t := le_max_right _ _
    have hterm (i : ι) : 2 * p i t * d' i t ≤ 2 * p i t * (K * ∑ j, p j t) := by
      by_cases hi : 0 < d i t
      · exact mul_le_mul_of_nonneg_left (hbound t ht i hi) (by positivity)
      · have hz : p i t = 0 := max_eq_right (le_of_not_gt hi)
        simp only [hz, mul_zero, zero_mul, le_refl]
    have hcs : (∑ i, p i t) ^ 2 ≤ (Fintype.card ι : ℝ) * E t := by
      simpa [E] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : ι => (1 : ℝ)) (fun i => p i t)
    calc
      (∑ i, 2 * p i t * d' i t) ≤ ∑ i, 2 * p i t * (K * ∑ j, p j t) :=
        Finset.sum_le_sum (fun i _ => hterm i)
      _ = (2 * K) * (∑ i, p i t) ^ 2 := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      _ ≤ (2 * K) * ((Fintype.card ι : ℝ) * E t) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = C * E t := by dsimp [C]; ring
  have hW (t : ℝ) : HasDerivAt W
      (Real.exp (-C * t) * ((∑ i, 2 * p i t * d' i t) - C * E t)) t := by
    have he := ((hasDerivAt_id t).const_mul (-C)).exp
    convert! he.mul (hE t) using 1
    simp only [id_eq]
    ring
  have hWdiff : Differentiable ℝ W := fun t => (hW t).differentiableAt
  have hanti : AntitoneOn W (Icc (0 : ℝ) T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hWdiff.continuous.continuousOn hWdiff.differentiableOn
    intro t ht
    rw [(hW t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hEbound t (interior_subset ht)))
  have hEzero : E 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [p, max_eq_right (hzero i), zero_pow (by decide : 2 ≠ 0)]
  intro t ht i
  have hWle : W t ≤ 0 := by
    have h := hanti (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩) ht ht.1
    simpa only [W, hEzero, mul_zero] using h
  have hWnonneg : 0 ≤ W t := mul_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun j _ => sq_nonneg (p j t))
  have hEeq : E t = 0 := by
    have hw : Real.exp (-C * t) * E t = 0 := le_antisymm hWle hWnonneg
    exact (mul_eq_zero.mp hw).resolve_left (Real.exp_ne_zero _)
  have hs : p i t ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (p j t))).mp hEeq i (Finset.mem_univ i)
  have hpz : p i t = 0 := by nlinarith
  exact (le_max_left (d i t) 0).trans_eq hpz

/-- Reconstructing ordered particles from the finite gap coordinates. -/
def reconstructFiniteGaps (l : ℤ) (g : ℤ → ℝ) (k : ℤ) : ℝ :=
  ∑ j ∈ Finset.Ico l k, g j

/-- Reconstruction has exactly the prescribed internal adjacent gaps. -/
theorem realGaps_reconstructFiniteGaps (l : ℤ) (g : ℤ → ℝ) {k : ℤ} (hk : l ≤ k) :
    realGaps (reconstructFiniteGaps l g) k = g k := by
  unfold realGaps reconstructFiniteGaps
  rw [← Finset.sum_Ico_add_eq_sum_Ico_add_one hk]
  ring

/-- Positive gap coordinates reconstruct a strictly ordered finite row. -/
theorem strictMonoOn_reconstructFiniteGaps {l u : ℤ} {g : ℤ → ℝ}
    (hg : ∀ j ∈ Finset.Ico l u, 0 < g j) :
    StrictMonoOn (reconstructFiniteGaps l g) (Set.Icc l u) := by
  intro a ha b hb hab
  simp only [Set.mem_Icc] at ha hb
  have hs := sum_realGaps_Ico (reconstructFiniteGaps l g) hab.le
  have hg' (j : ℤ) (hj : j ∈ Finset.Ico a b) : 0 < g j := by
    apply hg j
    simp only [Finset.mem_Ico] at hj ⊢
    omega
  have he : (∑ j ∈ Finset.Ico a b, realGaps (reconstructFiniteGaps l g) j) =
      ∑ j ∈ Finset.Ico a b, g j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact realGaps_reconstructFiniteGaps l g (by simp only [Finset.mem_Ico] at hj; omega)
  have hp : 0 < ∑ j ∈ Finset.Ico a b, g j :=
    (hg' a (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩)).trans_le
      (Finset.single_le_sum (fun j hj => (hg' j hj).le) (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩))
  rw [he] at hs
  linarith

/-- The coordinatewise maximum changes a gap by exactly its positive violation. -/
theorem abs_max_sub_left_eq (a b : ℝ) : |max a b - a| = max (b - a) 0 := by
  by_cases hab : a ≤ b
  · rw [max_eq_right hab, abs_of_nonneg (sub_nonneg.mpr hab), max_eq_left (sub_nonneg.mpr hab)]
  · have hba : b ≤ a := le_of_not_ge hab
    rw [max_eq_left hba, sub_self, abs_zero, max_eq_right (sub_nonpos.mpr hba)]

/-- Contact monotonicity and an explicit uniform gap-L¹ Lipschitz bound
control every positive gap violation. This is the algebraic comparison step. -/
theorem finiteGapDrift_one_sided_of_lipschitz {l u i : ℤ} {x y : ℤ → ℝ}
    (ε L : ℝ) (hε : 0 < ε)
    (hLip : ∀ q r : ℤ → ℝ, StrictMonoOn q (Set.Icc l u) → StrictMonoOn r (Set.Icc l u) →
      (∀ j ∈ Finset.Ico l u, ε ≤ realGaps q j) →
      (∀ j ∈ Finset.Ico l u, ε ≤ realGaps r j) → ∀ j ∈ Finset.Ico l u,
      |finiteGapDrift (Finset.Icc l u) q j - finiteGapDrift (Finset.Icc l u) r j| ≤
        L * ∑ k : Finset.Ico l u, |realGaps q k - realGaps r k|)
    (hx : StrictMonoOn x (Set.Icc l u)) (hy : StrictMonoOn y (Set.Icc l u))
    (hxε : ∀ j ∈ Finset.Ico l u, ε ≤ realGaps x j)
    (hi : i ∈ Finset.Ico l u) (hbad : realGaps x i < realGaps y i) :
    finiteGapDrift (Finset.Icc l u) y i - finiteGapDrift (Finset.Icc l u) x i ≤
      L * ∑ j : Finset.Ico l u, max (realGaps y j - realGaps x j) 0 := by
  let g := fun j => max (realGaps x j) (realGaps y j)
  let q := reconstructFiniteGaps l g
  have hqgap (j : ℤ) (hj : j ∈ Finset.Ico l u) : realGaps q j = g j :=
    realGaps_reconstructFiniteGaps l g (Finset.mem_Ico.mp hj).1
  have hqε (j : ℤ) (hj : j ∈ Finset.Ico l u) : ε ≤ realGaps q j := by
    rw [hqgap j hj]
    exact (hxε j hj).trans (le_max_left _ _)
  have hq : StrictMonoOn q (Set.Icc l u) := strictMonoOn_reconstructFiniteGaps
    (fun j hj => hε.trans_le ((hxε j hj).trans (le_max_left _ _)))
  have hmono : finiteGapDrift (Finset.Icc l u) y i ≤ finiteGapDrift (Finset.Icc l u) q i := by
    apply finiteGapDrift_mono_at_equal_gap hy hq hi
    · intro j hj
      rw [hqgap j hj]
      exact le_max_right _ _
    · rw [hqgap i hi]
      exact (max_eq_right hbad.le).symm
  have hdist : (∑ j : Finset.Ico l u, |realGaps q j - realGaps x j|) =
      ∑ j : Finset.Ico l u, max (realGaps y j - realGaps x j) 0 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hqgap j j.property]
    exact abs_max_sub_left_eq _ _
  calc
    _ ≤ finiteGapDrift (Finset.Icc l u) q i - finiteGapDrift (Finset.Icc l u) x i :=
      sub_le_sub_right hmono _
    _ ≤ |finiteGapDrift (Finset.Icc l u) q i - finiteGapDrift (Finset.Icc l u) x i| := le_abs_self _
    _ ≤ L * ∑ j : Finset.Ico l u, |realGaps q j - realGaps x j| := hLip q x hq hx hqε hxε i hi
    _ = _ := by rw [hdist]

/-- Same-noise finite gap comparison with an explicit uniform Lipschitz
bound on gaps bounded below by `ε`. The larger particle system contributes
exactly the nonnegative exterior compression of (8.15). -/
theorem finite_gap_comparison_of_uniform_lipschitz {l u : ℤ} (J : Finset ℤ)
    (hsub : Finset.Icc l u ⊆ J) (β : ℝ) (hβ : 0 ≤ β)
    (X Y : ℤ → Time → ℝ)
    (hXc : ∀ i ∈ Finset.Icc l u, Continuous (X i)) (hYc : ∀ i ∈ J, Continuous (Y i))
    (hXo : ∀ t, StrictMonoOn (fun i => X i t) (Set.Icc l u))
    (hYo : ∀ t, StrictMonoOn (fun i => Y i t) (↑J : Set ℤ))
    (T : Time) (ε L : ℝ) (hε : 0 < ε) (hL : 0 ≤ L)
    (hLip : ∀ q r : ℤ → ℝ, StrictMonoOn q (Set.Icc l u) → StrictMonoOn r (Set.Icc l u) →
      (∀ j ∈ Finset.Ico l u, ε ≤ realGaps q j) →
      (∀ j ∈ Finset.Ico l u, ε ≤ realGaps r j) → ∀ j ∈ Finset.Ico l u,
      |finiteGapDrift (Finset.Icc l u) q j - finiteGapDrift (Finset.Icc l u) r j| ≤
        L * ∑ k : Finset.Ico l u, |realGaps q k - realGaps r k|)
    (hXε : ∀ t ≤ T, ∀ j ∈ Finset.Ico l u, ε ≤ realGaps (fun i => X i t) j)
    (hzero : ∀ j ∈ Finset.Ico l u, realGaps (fun i => Y i 0) j ≤ realGaps (fun i => X i 0) j)
    (heq : ∀ j ∈ Finset.Ico l u, ∀ t : Time,
      realGaps (fun i => Y i t) j - realGaps (fun i => X i t) j =
        realGaps (fun i => Y i 0) j - realGaps (fun i => X i 0) j +
        β / 2 * ∫ r in (0 : ℝ)..(t : ℝ),
          finiteGapDrift J (fun i => Y i r.toNNReal) j -
            finiteGapDrift (Finset.Icc l u) (fun i => X i r.toNNReal) j) :
    ∀ t ≤ T, ∀ j ∈ Finset.Ico l u, realGaps (fun i => Y i t) j ≤ realGaps (fun i => X i t) j := by
  let S := Finset.Ico l u
  let a := fun j => realGaps (fun i => Y i 0) j - realGaps (fun i => X i 0) j
  let v := fun (j : S) (r : ℝ) => finiteGapDrift J (fun i => Y i r.toNNReal) j -
    finiteGapDrift (Finset.Icc l u) (fun i => X i r.toNNReal) j
  let d := fun (j : S) (r : ℝ) => a j + β / 2 * ∫ s in (0 : ℝ)..r, v j s
  let d' := fun (j : S) (r : ℝ) => β / 2 * v j r
  have hYoI (t) : StrictMonoOn (fun i => Y i t) (Set.Icc l u) := by
    intro i hi j hj hij
    exact hYo t (hsub (Finset.mem_Icc.mpr hi)) (hsub (Finset.mem_Icc.mpr hj)) hij
  have hcont (A : Finset ℤ) (Z : ℤ → Time → ℝ)
      (hc : ∀ i ∈ A, Continuous (Z i)) (ho : ∀ t, StrictMonoOn (fun i => Z i t) (↑A : Set ℤ))
      (j : ℤ) (hj : j ∈ A) (hj1 : j + 1 ∈ A) : Continuous (fun r : ℝ => finiteGapDrift A (fun i => Z i r.toNNReal) j) := by
    exact (((continuous_finiteDrift A (fun t i => Z i t) hc
      (fun t i k hi hk hik => ho t hi hk hik) hj1).sub
      (continuous_finiteDrift A (fun t i => Z i t) hc
        (fun t i k hi hk hik => ho t hi hk hik) hj)).comp continuous_real_toNNReal)
  have hv (j : S) : Continuous (v j) := by
    have hj0 : (j : ℤ) ∈ Finset.Icc l u := by have := j.property; simp only [S, Finset.mem_Ico] at this; simp only [Finset.mem_Icc]; omega
    have hj1 : (j : ℤ) + 1 ∈ Finset.Icc l u := by have := j.property; simp only [S, Finset.mem_Ico] at this; simp only [Finset.mem_Icc]; omega
    exact (hcont J Y hYc hYo j (hsub hj0) (hsub hj1)).sub
      (hcont (Finset.Icc l u) X hXc (by simpa using hXo) j hj0 hj1)
  have hd (j : S) (r : ℝ) : HasDerivAt (d j) (d' j r) r := by
    convert! ((intervalIntegral.integral_hasDerivAt_right ((hv j).intervalIntegrable _ _)
      (hv j).aestronglyMeasurable.stronglyMeasurableAtFilter (hv j).continuousAt).const_mul (β / 2)).const_add (a j) using 1
  have hdiff (j : S) (r : ℝ) (hr : 0 ≤ r) :
      d j r = realGaps (fun i => Y i r.toNNReal) j - realGaps (fun i => X i r.toNNReal) j := by
    have h := heq j j.property r.toNNReal
    simpa only [Real.coe_toNNReal r hr] using h.symm
  have hbound (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (T : ℝ)) (j : S) (hj : 0 < d j r) :
      d' j r ≤ (β / 2 * L) * ∑ k : S, max (d k r) 0 := by
    have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have hj0 : (j : ℤ) ∈ Finset.Icc l u := by have := j.property; simp only [S, Finset.mem_Ico] at this; simp only [Finset.mem_Icc]; omega
    have hj1 : (j : ℤ) + 1 ∈ Finset.Icc l u := by have := j.property; simp only [S, Finset.mem_Ico] at this; simp only [Finset.mem_Icc]; omega
    have hex : finiteGapDrift J (fun i => Y i r.toNNReal) j ≤
        finiteGapDrift (Finset.Icc l u) (fun i => Y i r.toNNReal) j := by
      rw [finiteGapDrift_eq_internal_sub_exterior hsub (hYo r.toNNReal) hj0 hj1]
      exact sub_le_self _ (exteriorGapCompression_nonneg hsub (hYo r.toNNReal) hj0 hj1)
    have hb := finiteGapDrift_one_sided_of_lipschitz ε L hε hLip (hXo r.toNNReal) (hYoI r.toNNReal)
      (hXε r.toNNReal hrT) j.property
      (by rw [hdiff j r hr.1] at hj; linarith)
    have hsum : (∑ k : S, max (d k r) 0) =
        ∑ k : Finset.Ico l u, max (realGaps (fun i => Y i r.toNNReal) k - realGaps (fun i => X i r.toNNReal) k) 0 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hdiff k r hr.1]
    rw [hsum]
    change β / 2 * _ ≤ _
    calc
      _ ≤ β / 2 * (L * ∑ k : Finset.Ico l u,
          max (realGaps (fun i => Y i r.toNNReal) k - realGaps (fun i => X i r.toNNReal) k) 0) :=
        mul_le_mul_of_nonneg_left ((sub_le_sub_right hex _).trans hb) (by positivity)
      _ = _ := by ring
  have hcmp := finite_comparison_of_one_sided_bound d d' hd (β / 2 * L) T
    (by positivity) T.coe_nonneg (fun j => by simpa [d, a] using hzero j j.property) hbound
  intro t ht j hj
  have h := hcmp t ⟨t.coe_nonneg, by exact_mod_cast ht⟩ ⟨j, hj⟩
  rw [hdiff ⟨j, hj⟩ t t.coe_nonneg] at h
  simpa only [Real.toNNReal_coe, sub_nonpos] using h

/-- Telescoping bounds a segment-distance error by the L¹ error of all gaps. -/
theorem abs_segment_difference_le_gap_l1 {l u a b : ℤ} (x y : ℤ → ℝ)
    (ha : a ∈ Finset.Icc l u) (hb : b ∈ Finset.Icc l u) (hab : a ≤ b) :
    |(x b - x a) - (y b - y a)| ≤ ∑ j ∈ Finset.Ico l u, |realGaps x j - realGaps y j| := by
  have he : (x b - x a) - (y b - y a) =
      ∑ j ∈ Finset.Ico a b, (realGaps x j - realGaps y j) := by
    rw [Finset.sum_sub_distrib, sum_realGaps_Ico x hab, sum_realGaps_Ico y hab]
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    simp only [Finset.mem_Icc] at ha hb
    simp only [Finset.mem_Ico] at hj ⊢
    omega
  · intro j _ _
    exact abs_nonneg _

/-- The same segment-error bound for either orientation of the endpoints. -/
theorem abs_particle_distance_difference_le_gap_l1 {l u a b : ℤ} (x y : ℤ → ℝ)
    (ha : a ∈ Finset.Icc l u) (hb : b ∈ Finset.Icc l u) :
    |(x a - x b) - (y a - y b)| ≤ ∑ j ∈ Finset.Ico l u, |realGaps x j - realGaps y j| := by
  by_cases hab : a ≤ b
  · rw [show (x a - x b) - (y a - y b) = -((x b - x a) - (y b - y a)) from by ring, abs_neg]
    exact abs_segment_difference_le_gap_l1 x y ha hb hab
  · exact abs_segment_difference_le_gap_l1 x y hb ha (le_of_not_ge hab)

/-- A positive lower bound on adjacent gaps bounds every nonzero segment distance below. -/
theorem epsilon_le_particle_distance {l u a b : ℤ} (x : ℤ → ℝ) {ε : ℝ}
    (hε : 0 < ε) (ha : a ∈ Finset.Icc l u) (hb : b ∈ Finset.Icc l u) (hab : a < b)
    (hg : ∀ j ∈ Finset.Ico l u, ε ≤ realGaps x j) : ε ≤ x b - x a := by
  rw [← sum_realGaps_Ico x hab.le]
  have hsub : Finset.Ico a b ⊆ Finset.Ico l u := by
    intro j hj
    simp only [Finset.mem_Icc] at ha hb
    simp only [Finset.mem_Ico] at hj ⊢
    omega
  exact (hg a (hsub (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩))).trans
    (Finset.single_le_sum (fun j hj => hε.le.trans (hg j (hsub hj)))
      (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩))

/-- Directed particle distances have absolute value at least the smallest internal gap. -/
theorem epsilon_le_abs_particle_sub {l u a b : ℤ} (x : ℤ → ℝ) {ε : ℝ}
    (hε : 0 < ε) (ha : a ∈ Finset.Icc l u) (hb : b ∈ Finset.Icc l u) (hab : a ≠ b)
    (hg : ∀ j ∈ Finset.Ico l u, ε ≤ realGaps x j) : ε ≤ |x a - x b| := by
  rcases lt_or_gt_of_ne hab with hab | hab
  · have h := epsilon_le_particle_distance x hε ha hb hab hg
    rw [abs_sub_comm, abs_of_nonneg (hε.le.trans h)]
    exact h
  · have h := epsilon_le_particle_distance x hε hb ha hab hg
    rw [abs_of_nonneg (hε.le.trans h)]
    exact h

/-- Reciprocal differences are uniformly Lipschitz away from zero. -/
theorem abs_inv_sub_inv_le_of_abs_ge {a b ε R : ℝ} (hε : 0 < ε)
    (ha : ε ≤ |a|) (hb : ε ≤ |b|) (hR : |a - b| ≤ R) :
    |a⁻¹ - b⁻¹| ≤ R / ε ^ 2 := by
  have ha0 : a ≠ 0 := abs_pos.mp (hε.trans_le ha)
  have hb0 : b ≠ 0 := abs_pos.mp (hε.trans_le hb)
  have he : a⁻¹ - b⁻¹ = -(a - b) / (a * b) := by field_simp; ring
  rw [he, abs_div, abs_neg, abs_mul]
  have hd : ε ^ 2 ≤ |a| * |b| := by
    simpa only [pow_two] using mul_le_mul ha hb hε.le (abs_nonneg a)
  exact div_le_div₀ ((abs_nonneg _).trans hR) hR (sq_pos_of_pos hε) hd

/-- Uniform gap-L¹ Lipschitz estimate for one finite particle drift. -/
theorem finiteDrift_lipschitz_gap_l1 {l u i : ℤ} (x y : ℤ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hx : ∀ j ∈ Finset.Ico l u, ε ≤ realGaps x j)
    (hy : ∀ j ∈ Finset.Ico l u, ε ≤ realGaps y j) (hi : i ∈ Finset.Icc l u) :
    |finiteDrift (Finset.Icc l u) x i - finiteDrift (Finset.Icc l u) y i| ≤
      ((Finset.Icc l u).card : ℝ) *
        ((∑ j ∈ Finset.Ico l u, |realGaps x j - realGaps y j|) / ε ^ 2) := by
  let R := ∑ j ∈ Finset.Ico l u, |realGaps x j - realGaps y j|
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he : finiteDrift (Finset.Icc l u) x i - finiteDrift (Finset.Icc l u) y i =
      ∑ k ∈ (Finset.Icc l u).erase i, ((x i - x k)⁻¹ - (y i - y k)⁻¹) := by
    rw [finiteDrift, finiteDrift, Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ k ∈ (Finset.Icc l u).erase i, |(x i - x k)⁻¹ - (y i - y k)⁻¹| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ (Finset.Icc l u).erase i, R / ε ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hkI := Finset.mem_of_mem_erase hk
      have hik : i ≠ k := Ne.symm (Finset.ne_of_mem_erase hk)
      exact abs_inv_sub_inv_le_of_abs_ge hε
        (epsilon_le_abs_particle_sub x hε hi hkI hik hx)
        (epsilon_le_abs_particle_sub y hε hi hkI hik hy)
        (abs_particle_distance_difference_le_gap_l1 x y hi hkI)
    _ = (((Finset.Icc l u).erase i).card : ℝ) * (R / ε ^ 2) := by simp
    _ ≤ ((Finset.Icc l u).card : ℝ) * (R / ε ^ 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.erase_subset i _))
        (div_nonneg hR (sq_nonneg _))

/-- The needed uniform Lipschitz premise is a theorem: on gaps at least ε,
the finite gap drift has gap-L¹ constant `2 * card(I) / ε²`. -/
theorem finiteGapDrift_lipschitz_gap_l1 {l u i : ℤ} (x y : ℤ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hx : ∀ j ∈ Finset.Ico l u, ε ≤ realGaps x j)
    (hy : ∀ j ∈ Finset.Ico l u, ε ≤ realGaps y j) (hi : i ∈ Finset.Ico l u) :
    |finiteGapDrift (Finset.Icc l u) x i - finiteGapDrift (Finset.Icc l u) y i| ≤
      (2 * ((Finset.Icc l u).card : ℝ) / ε ^ 2) *
        ∑ j : Finset.Ico l u, |realGaps x j - realGaps y j| := by
  have hi0 : i ∈ Finset.Icc l u := by simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Icc]; omega
  have hi1 : i + 1 ∈ Finset.Icc l u := by simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Icc]; omega
  have hattach : (∑ j : Finset.Ico l u, |realGaps x j - realGaps y j|) =
      ∑ j ∈ Finset.Ico l u, |realGaps x j - realGaps y j| := by
    simpa only [Finset.attach_eq_univ] using Finset.sum_attach (Finset.Ico l u)
      (fun j => |realGaps x j - realGaps y j|)
  rw [hattach]
  have he : finiteGapDrift (Finset.Icc l u) x i - finiteGapDrift (Finset.Icc l u) y i =
      (finiteDrift (Finset.Icc l u) x (i + 1) - finiteDrift (Finset.Icc l u) y (i + 1)) -
      (finiteDrift (Finset.Icc l u) x i - finiteDrift (Finset.Icc l u) y i) := by
    dsimp [finiteGapDrift]
    ring
  rw [he]
  apply (abs_sub _ _).trans
  apply (add_le_add (finiteDrift_lipschitz_gap_l1 x y ε hε hx hy hi1)
    (finiteDrift_lipschitz_gap_l1 x y ε hε hx hy hi0)).trans_eq
  ring

/-- Finite continuous positive trajectories have one strictly positive
lower bound on each compact horizon. The proof bounds the sum of reciprocals. -/
theorem exists_uniform_positive_lower_bound {ι : Type*} [Fintype ι]
    (f : ι → Time → ℝ) (hc : ∀ i, Continuous (f i)) (hp : ∀ i t, 0 < f i t) (T : Time) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i t, t ≤ T → ε ≤ f i t := by
  let F := fun t => ∑ i, (f i t)⁻¹
  have hF : Continuous F := continuous_finsetSum _ fun i _ =>
    (hc i).inv₀ (fun t => (hp i t).ne')
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : Time) T)).exists_bound_of_continuousOn hF.continuousOn
  let C := |M| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨1 / C, by positivity, ?_⟩
  intro i t ht
  have hi : (f i t)⁻¹ ≤ F t := Finset.single_le_sum
    (fun j _ => (inv_pos.mpr (hp j t)).le) (Finset.mem_univ i)
  have hbound : (f i t)⁻¹ ≤ C := hi.trans ((Real.le_norm_self _).trans
    ((hM t ⟨bot_le, ht⟩).trans (by dsimp [C]; linarith [le_abs_self M])))
  apply (div_le_iff₀ hC).mpr
  have hmul := mul_le_mul_of_nonneg_left hbound (hp i t).le
  rwa [mul_inv_cancel₀ (hp i t).ne'] at hmul

/-- Full deterministic same-noise finite gap comparison. Compact positivity
supplies ε and the proved reciprocal-distance estimate supplies its uniform
Lipschitz constant; no comparison or Lipschitz premise remains. -/
theorem finite_gap_paths_comparison {l u : ℤ} (J : Finset ℤ)
    (hsub : Finset.Icc l u ⊆ J) (β : ℝ) (hβ : 0 ≤ β)
    (X Y : ℤ → Time → ℝ)
    (hXc : ∀ i ∈ Finset.Icc l u, Continuous (X i)) (hYc : ∀ i ∈ J, Continuous (Y i))
    (hXo : ∀ t, StrictMonoOn (fun i => X i t) (Set.Icc l u))
    (hYo : ∀ t, StrictMonoOn (fun i => Y i t) (↑J : Set ℤ))
    (hzero : ∀ j ∈ Finset.Ico l u, realGaps (fun i => Y i 0) j ≤ realGaps (fun i => X i 0) j)
    (heq : ∀ j ∈ Finset.Ico l u, ∀ t : Time,
      realGaps (fun i => Y i t) j - realGaps (fun i => X i t) j =
        realGaps (fun i => Y i 0) j - realGaps (fun i => X i 0) j +
        β / 2 * ∫ r in (0 : ℝ)..(t : ℝ),
          finiteGapDrift J (fun i => Y i r.toNNReal) j -
            finiteGapDrift (Finset.Icc l u) (fun i => X i r.toNNReal) j) :
    ∀ t : Time, ∀ j ∈ Finset.Ico l u,
      realGaps (fun i => Y i t) j ≤ realGaps (fun i => X i t) j := by
  intro T j hj
  have hi0 (i : Finset.Ico l u) : (i : ℤ) ∈ Finset.Icc l u := by
    have h := i.property
    simp only [Finset.mem_Ico] at h
    simp only [Finset.mem_Icc]
    omega
  have hi1 (i : Finset.Ico l u) : (i : ℤ) + 1 ∈ Finset.Icc l u := by
    have h := i.property
    simp only [Finset.mem_Ico] at h
    simp only [Finset.mem_Icc]
    omega
  obtain ⟨ε, hε, hεX⟩ := exists_uniform_positive_lower_bound
    (fun i : Finset.Ico l u => fun t => realGaps (fun k => X k t) i)
    (fun i => (hXc (i + 1) (hi1 i)).sub (hXc i (hi0 i)))
    (fun i t => sub_pos.mpr (hXo t (Finset.mem_Icc.mp (hi0 i))
      (Finset.mem_Icc.mp (hi1 i)) (by omega))) T
  let L := 2 * ((Finset.Icc l u).card : ℝ) / ε ^ 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  apply finite_gap_comparison_of_uniform_lipschitz J hsub β hβ X Y hXc hYc hXo hYo T ε L hε hL
    (fun q r _ _ hq hr i hi => finiteGapDrift_lipschitz_gap_l1 q r ε hε hq hr hi)
    (fun t ht i hi => hεX ⟨i, hi⟩ t ht) hzero heq T le_rfl j hj

/-- Assiotis–Li, Lemma 8.14(ii), finite larger interval case: supplied
noncolliding finite Dyson rows driven by the same particle noises preserve
the reversed gap order on the smaller interval. This proves the cited finite
external-compression comparison directly, for every β ≥ 0. -/
theorem FiniteDysonSolution.gap_comparison
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F G : Filtration Time m} {B X Y : Particles Ω} {β : ℝ} {l u : ℤ} {J : Finset ℤ}
    {a b : ℤ → ℝ} (hβ : 0 ≤ β) (hsub : Finset.Icc l u ⊆ J)
    (hstart : ∀ j ∈ Finset.Ico l u, realGaps b j ≤ realGaps a j)
    (hX : FiniteDysonSolution P F B β (Finset.Icc l u) a X)
    (hY : FiniteDysonSolution P G B β J b Y) :
    ∀ᵐ ω ∂P, ∀ t : Time, ∀ j ∈ Finset.Ico l u,
      realGaps (fun i => Y i t ω) j ≤ realGaps (fun i => X i t ω) j := by
  filter_upwards [hX.2, hY.2, hX.ae_adjacent_gap_equation, hY.ae_adjacent_gap_equation]
    with ω hx hy hxe hye
  have hi0 {j : ℤ} (hj : j ∈ Finset.Ico l u) : j ∈ Finset.Icc l u := by
    simp only [Finset.mem_Ico] at hj
    simp only [Finset.mem_Icc]
    omega
  have hi1 {j : ℤ} (hj : j ∈ Finset.Ico l u) : j + 1 ∈ Finset.Icc l u := by
    simp only [Finset.mem_Ico] at hj
    simp only [Finset.mem_Icc]
    omega
  have hzero (j : ℤ) (hj : j ∈ Finset.Ico l u) :
      realGaps (fun i => Y i 0 ω) j - realGaps (fun i => X i 0 ω) j = realGaps b j - realGaps a j := by
    have heX := (hxe j (hi0 hj) (hi1 hj) 0).2
    have heY := (hye j (hsub (hi0 hj)) (hsub (hi1 hj)) 0).2
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, add_zero] at heX heY
    linarith
  apply finite_gap_paths_comparison J hsub β hβ (fun i t => X i t ω) (fun i t => Y i t ω) hx.1 hy.1
    (fun t i hi j hj hij => hx.2.1 t i j (Finset.mem_Icc.mpr hi) (Finset.mem_Icc.mpr hj) hij)
    (fun t i hi j hj hij => hy.2.1 t i j hi hj hij)
  · intro j hj
    have h := hzero j hj
    linarith [hstart j hj]
  · intro j hj t
    have heX := hxe j (hi0 hj) (hi1 hj) t
    have heY := hye j (hsub (hi0 hj)) (hsub (hi1 hj)) t
    rw [intervalIntegral.integral_sub heY.1 heX.1, hzero j hj, heY.2, heX.2]
    ring

end
end InfiniteDyson
