module

public import InfiniteDyson.DysonExitEstimates
public import InfiniteDyson.DysonLyapunovAlgebra
public import MatrixBougerol.GeneralVectorDynkin
public import LaguerreEvolution.Internal.ContinuousVectorItoFormula
public import LaguerreEvolution.Internal.JacobiLogVandermondeBounds
public import LaguerreEvolution.Internal.JacobiGapSensor

/-! Smooth logarithmic collision barriers for the finite Dyson equation.
The scalar cutoff and its actual C² source jets are imported from the pinned
Laguerre identities; the generator cancellation is the checked Dyson one.
This is the logarithmic localization step in the external finite existence
input (1.1), AGZ [2], used by Assiotis–Li §8.3. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousPredictableL2
open MatrixBougerol.GeneralContinuousVectorIto

namespace InfiniteDyson

noncomputable section

/-- The literal C² pair-log cutoff has a globally bounded first derivative.
Only the inner compact interval needs a compactness argument; outside it the
checked derivative is exactly the reciprocal. -/
theorem jacobiSmoothLogGap_deriv_bounded (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ r, ‖deriv (jacobiSmoothLogGap δ) r‖ ≤ (C : ℝ) := by
  have hc : Continuous (deriv (jacobiSmoothLogGap δ)) :=
    (jacobiSmoothLogGap_contDiff δ hδ).continuous_deriv (by norm_num)
  obtain ⟨A, hA⟩ := (isCompact_Icc : IsCompact (Icc (-δ) δ)).exists_bound_of_continuousOn hc.continuousOn
  let C := max (max A (1 / δ)) 0
  refine ⟨Real.toNNReal C, fun r => ?_⟩
  rw [Real.coe_toNNReal C (le_max_right _ _)]
  by_cases hr : |r| ≤ δ
  · exact (hA r (abs_le.mp hr)).trans ((le_max_left A (1 / δ)).trans (le_max_left _ _))
  · have hg := (jacobiSmoothLogGap_log_jets δ hδ r (le_of_not_ge hr)).2.1
    rw [hg, Real.norm_eq_abs, abs_div, abs_one]
    exact (div_le_div_of_nonneg_left (by norm_num) hδ (le_of_not_ge hr)).trans
      ((le_max_right A (1 / δ)).trans (le_max_left _ _))

/-- Every coordinate of the actual smooth log-Vandermonde gradient is
globally bounded. This closes the true-martingale energy input without any
moment assumption on the particle positions. -/
theorem jacobiSmoothLogVandermonde_gradient_bounded (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ (z : Fin n → ℝ) i,
      ‖vectorPartial (jacobiSmoothLogVandermonde n δ) i z‖ ≤ (C : ℝ) := by
  obtain ⟨C, hC⟩ := jacobiSmoothLogGap_deriv_bounded δ hδ
  refine ⟨(n : ℝ≥0) ^ 2 * C, fun z k => ?_⟩
  rw [jacobiSmoothLogVandermonde_vectorPartial_formula n δ hδ z k, norm_mul]
  have hsingle (i : Fin n) : ‖(Pi.single k (1 : ℝ) : Fin n → ℝ) i‖ ≤ 1 := by
    by_cases hi : i = k <;> simp [hi]
  have hterm (i j : Fin n) :
      ‖deriv (jacobiSmoothLogGap δ) (z i - z j) *
        ((Pi.single k (1 : ℝ) : Fin n → ℝ) i - (Pi.single k (1 : ℝ) : Fin n → ℝ) j)‖ ≤ 2 * C := by
    rw [norm_mul]
    calc
      _ ≤ C * (‖(Pi.single k (1 : ℝ) : Fin n → ℝ) i‖ +
          ‖(Pi.single k (1 : ℝ) : Fin n → ℝ) j‖) :=
        mul_le_mul (hC _) (norm_sub_le _ _) (norm_nonneg _) C.coe_nonneg
      _ ≤ C * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add (hsingle i) (hsingle j)) C.coe_nonneg
      _ = _ := by ring
  have hsum : ‖∑ i, ∑ j ∈ Finset.univ.erase i,
      deriv (jacobiSmoothLogGap δ) (z i - z j) *
        ((Pi.single k (1 : ℝ) : Fin n → ℝ) i - (Pi.single k (1 : ℝ) : Fin n → ℝ) j)‖ ≤
      (n : ℝ) ^ 2 * (2 * C) := by
    calc
      _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, ‖deriv (jacobiSmoothLogGap δ) (z i - z j) *
          ((Pi.single k (1 : ℝ) : Fin n → ℝ) i - (Pi.single k (1 : ℝ) : Fin n → ℝ) j)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i : Fin n, ∑ _j : Fin n, (2 * (C : ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        exact (Finset.sum_le_sum fun j _ => hterm i j).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity))
      _ = _ := by simp; ring
  have h := mul_le_mul_of_nonneg_left hsum (norm_nonneg (1 / 2 : ℝ))
  norm_num only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), NNReal.coe_mul,
    NNReal.coe_pow, NNReal.coe_natCast] at h ⊢
  nlinarith

/-- At separated configurations the smooth barrier has a radius-only
upper bound. The coarse coefficient `n²` is convenient for exit estimates. -/
theorem dysonLogBarrier_upper (n : ℕ) (δ R : ℝ) (hδ : 0 < δ) (hR : 1 ≤ R)
    (z : Fin n → ℝ) (hz : ‖z‖ ≤ R)
    (hgap : ∀ i j, i ≠ j → δ ≤ |z i - z j|) :
    jacobiSmoothLogVandermonde n δ z ≤ (n : ℝ) ^ 2 * Real.log (2 * R) := by
  have hR0 : 0 < 2 * R := by linarith
  have hlog : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have hb (i j : Fin n) : |z i - z j| ≤ 2 * R := by
    have hi : |z i| ≤ R := (norm_le_pi_norm z i).trans hz
    have hj : |z j| ≤ R := (norm_le_pi_norm z j).trans hz
    exact (abs_sub _ _).trans (by linarith)
  have hterm (i j : Fin n) (hij : i ≠ j) :
      jacobiSmoothLogGap δ (z i - z j) ≤ Real.log (2 * R) := by
    rw [(jacobiSmoothLogGap_log_jets δ hδ _ (hgap i j hij)).1]
    exact Real.log_le_log (hδ.trans_le (hgap i j hij)) (hb i j)
  have hs : (∑ i, ∑ j ∈ Finset.univ.erase i, jacobiSmoothLogGap δ (z i - z j)) ≤
      (n : ℝ) ^ 2 * Real.log (2 * R) := by
    calc
      _ ≤ ∑ i : Fin n, ∑ _j : Fin n, Real.log (2 * R) := by
        apply Finset.sum_le_sum
        intro i _
        exact (Finset.sum_le_sum fun j hj => hterm i j (Finset.ne_of_mem_erase hj).symm).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => hlog))
      _ = _ := by simp; ring
  dsimp only [jacobiSmoothLogVandermonde]
  have hn : 0 ≤ (n : ℝ) ^ 2 * Real.log (2 * R) := mul_nonneg (sq_nonneg _) hlog
  linarith

/-- The second scalar derivative of the literal smooth pair-log cutoff is
also globally bounded. -/
theorem jacobiSmoothLogGap_second_bounded (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ r, ‖iteratedDeriv 2 (jacobiSmoothLogGap δ) r‖ ≤ (C : ℝ) := by
  have hc : Continuous (iteratedDeriv 2 (jacobiSmoothLogGap δ)) :=
    (jacobiSmoothLogGap_contDiff δ hδ).continuous_iteratedDeriv 2 le_rfl
  obtain ⟨A, hA⟩ := (isCompact_Icc : IsCompact (Icc (-δ) δ)).exists_bound_of_continuousOn hc.continuousOn
  let C := max (max A (1 / δ ^ 2)) 0
  refine ⟨Real.toNNReal C, fun r => ?_⟩
  rw [Real.coe_toNNReal C (le_max_right _ _)]
  by_cases hr : |r| ≤ δ
  · exact (hA r (abs_le.mp hr)).trans ((le_max_left A (1 / δ ^ 2)).trans (le_max_left _ _))
  · have hg := (jacobiSmoothLogGap_log_jets δ hδ r (le_of_not_ge hr)).2.2
    have hr2 : δ ^ 2 ≤ r ^ 2 := by nlinarith [sq_abs r, sq_le_sq₀ hδ.le (abs_nonneg r) |>.mpr (le_of_not_ge hr)]
    rw [hg, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / r ^ 2)]
    exact (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hδ) hr2).trans
      ((le_max_right A (1 / δ ^ 2)).trans (le_max_left _ _))

/-- Mixed-coordinate Hessian formula obtained from the actual pinned
Fréchet differential, rather than postulated derivative data. -/
theorem jacobiSmoothLogVandermonde_vectorSecondPartial_formula
    (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (z : Fin n → ℝ) (k l : Fin n) :
    vectorSecondPartial (jacobiSmoothLogVandermonde n δ) k l z =
      (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
        iteratedDeriv 2 (jacobiSmoothLogGap δ) (z i - z j) *
          ((Pi.single k (1 : ℝ) : Fin n → ℝ) i - (Pi.single k (1 : ℝ) : Fin n → ℝ) j) *
          ((Pi.single l (1 : ℝ) : Fin n → ℝ) i - (Pi.single l (1 : ℝ) : Fin n → ℝ) j) := by
  unfold vectorSecondPartial
  rw [(jacobiSmoothLogVandermonde_fderiv_hasFDerivAt n δ hδ z).fderiv]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply, sub_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- All mixed second coordinate derivatives of the smooth log barrier are
globally bounded, closing every bounded-vector-Itô test hypothesis. -/
theorem jacobiSmoothLogVandermonde_hessian_bounded (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ (z : Fin n → ℝ) k l,
      ‖vectorSecondPartial (jacobiSmoothLogVandermonde n δ) k l z‖ ≤ (C : ℝ) := by
  obtain ⟨C, hC⟩ := jacobiSmoothLogGap_second_bounded δ hδ
  refine ⟨2 * (n : ℝ≥0) ^ 2 * C, fun z k l => ?_⟩
  have hsingle (a i : Fin n) : ‖(Pi.single a (1 : ℝ) : Fin n → ℝ) i‖ ≤ 1 := by
    by_cases hi : i = a <;> simp [hi]
  have hdiff (a i j : Fin n) :
      ‖(Pi.single a (1 : ℝ) : Fin n → ℝ) i - (Pi.single a (1 : ℝ) : Fin n → ℝ) j‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [hsingle a i, hsingle a j])
  have hterm (i j : Fin n) :
      ‖iteratedDeriv 2 (jacobiSmoothLogGap δ) (z i - z j) *
        ((Pi.single k (1 : ℝ) : Fin n → ℝ) i - (Pi.single k (1 : ℝ) : Fin n → ℝ) j) *
        ((Pi.single l (1 : ℝ) : Fin n → ℝ) i - (Pi.single l (1 : ℝ) : Fin n → ℝ) j)‖ ≤ 4 * C := by
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ((C : ℝ) * 2) * 2 := mul_le_mul (mul_le_mul (hC _) (hdiff k i j) (norm_nonneg _) C.coe_nonneg)
        (hdiff l i j) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [jacobiSmoothLogVandermonde_vectorSecondPartial_formula n δ hδ z k l, norm_mul]
  have hsum : ‖∑ i, ∑ j ∈ Finset.univ.erase i,
      iteratedDeriv 2 (jacobiSmoothLogGap δ) (z i - z j) *
        ((Pi.single k (1 : ℝ) : Fin n → ℝ) i - (Pi.single k (1 : ℝ) : Fin n → ℝ) j) *
        ((Pi.single l (1 : ℝ) : Fin n → ℝ) i - (Pi.single l (1 : ℝ) : Fin n → ℝ) j)‖ ≤
      (n : ℝ) ^ 2 * (4 * C) := by
    calc
      _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i,
          ‖iteratedDeriv 2 (jacobiSmoothLogGap δ) (z i - z j) *
            ((Pi.single k (1 : ℝ) : Fin n → ℝ) i - (Pi.single k (1 : ℝ) : Fin n → ℝ) j) *
            ((Pi.single l (1 : ℝ) : Fin n → ℝ) i - (Pi.single l (1 : ℝ) : Fin n → ℝ) j)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i : Fin n, ∑ _j : Fin n, (4 * (C : ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        exact (Finset.sum_le_sum fun j _ => hterm i j).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity))
      _ = _ := by simp; ring
  have h := mul_le_mul_of_nonneg_left hsum (norm_nonneg (1 / 2 : ℝ))
  norm_num only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), NNReal.coe_mul,
    NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat] at h ⊢
  nlinarith

/-- The literal smooth log barrier is globally bounded below. -/
theorem dysonLogBarrier_lower (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (z : Fin n → ℝ) :
    (1 / 2 : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * Real.log (δ / 2) ≤
      jacobiSmoothLogVandermonde n δ z := by
  have hs : (∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, Real.log (δ / 2)) ≤
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, jacobiSmoothLogGap δ (z i - z j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => jacobiSmoothLogGap_lower_bound δ hδ _
  have hh := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simpa only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, jacobiSmoothLogVandermonde, mul_assoc] using hh

/-- A contacting pair supplies the logarithmic collision penalty while
the radius bounds all remaining pair-log terms. -/
theorem dysonLogBarrier_collision_upper (n : ℕ) (δ R : ℝ) (hδ : 0 < δ) (hR : 1 ≤ R)
    (z : Fin n → ℝ) (hz : ‖z‖ ≤ R)
    (hgap : ∀ i j, i ≠ j → δ ≤ |z i - z j|)
    (i j : Fin n) (hij : i ≠ j) (hcontact : |z i - z j| ≤ δ) :
    jacobiSmoothLogVandermonde n δ z ≤ Real.log δ + (n : ℝ) ^ 2 * Real.log (2 * R) := by
  let L := Real.log (2 * R)
  let q := fun i j : Fin n => jacobiSmoothLogGap δ (z i - z j) - L
  let S := fun i : Fin n => ∑ j ∈ Finset.univ.erase i, q i j
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hq (i j : Fin n) (hij : i ≠ j) : q i j ≤ 0 := by
    have hb : |z i - z j| ≤ 2 * R := by
      have hi : |z i| ≤ R := (norm_le_pi_norm z i).trans hz
      have hj : |z j| ≤ R := (norm_le_pi_norm z j).trans hz
      exact (abs_sub _ _).trans (by linarith)
    dsimp only [q]
    rw [(jacobiSmoothLogGap_log_jets δ hδ _ (hgap i j hij)).1]
    exact sub_nonpos.mpr (Real.log_le_log (hδ.trans_le (hgap i j hij)) hb)
  have hS (i : Fin n) : S i ≤ 0 := Finset.sum_nonpos fun j hj => hq i j (Finset.ne_of_mem_erase hj).symm
  have hrow (i j : Fin n) (hij : i ≠ j) : S i ≤ q i j := by
    have hsub : ({j} : Finset (Fin n)) ⊆ Finset.univ.erase i := by simp [hij.symm]
    have hh := Finset.sum_le_sum_of_subset_of_nonpos hsub
      (fun k hk _ => hq i k (Finset.ne_of_mem_erase hk).symm)
    simpa only [Finset.sum_singleton] using hh
  have hs := Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ ({i, j} : Finset (Fin n)))
    (fun k _ _ => hS k)
  rw [Finset.sum_pair hij] at hs
  have hp := hs.trans (add_le_add (hrow i j hij) (hrow j i hij.symm))
  have hrev : q j i = q i j := by
    dsimp [q]
    rw [← neg_sub (z i) (z j), jacobiSmoothLogGap_even]
  rw [hrev] at hp
  have hsum : (1 / 2 : ℝ) * ∑ k, S k = jacobiSmoothLogVandermonde n δ z -
      (1 / 2 : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * L := by
    dsimp [S, q, jacobiSmoothLogVandermonde]
    simp only [Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hcontact' : q i j = Real.log δ - L := by
    dsimp [q]
    rw [(jacobiSmoothLogGap_log_jets δ hδ _ (hgap i j hij)).1,
      le_antisymm hcontact (hgap i j hij)]
  have hn : (((n - 1 : ℕ) : ℝ)) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hN : (1 / 2 : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (n - 1),
      mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) n)]
  have hm := mul_le_mul_of_nonneg_right hN hL
  rw [hcontact'] at hp
  nlinarith [hsum]

/-- The actual generator of the literal smooth log test for the identity
Dyson cutoff diffusion. -/
def dysonLogGenerator (n : ℕ) (β δ : ℝ) (z : Fin n → ℝ) : ℝ :=
  (∑ i, vectorPartial (jacobiSmoothLogVandermonde n δ) i z * dysonCutoffDrift β δ z i) +
    (1 / 2 : ℝ) * ∑ i, vectorSecondPartial (jacobiSmoothLogVandermonde n δ) i i z

/-- Above the cutoff threshold the actual smooth generator is nonnegative
for every β≥1, including the critical case. -/
theorem dysonLogGenerator_nonneg (n : ℕ) (β δ : ℝ) (hβ : 1 ≤ β) (hδ : 0 < δ)
    (z : Fin n → ℝ) (hgap : ∀ i j, i ≠ j → δ ≤ |z i - z j|) :
    0 ≤ dysonLogGenerator n β δ z := by
  have he (i : Fin n) : dysonCutoffDrift β δ z i =
      β / 2 * ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ := by
    rw [dysonCutoffDrift_eq_reciprocal_sum β δ hδ z hgap]
    rw [Finset.sum_erase _ (a := i) (f := fun j => (z i - z j)⁻¹) (by simp)]
  simpa only [dysonLogGenerator, he] using smooth_log_vandermonde_dyson_generator_nonneg n δ β hδ hβ z hgap

/-- A true continuous log-Vandermonde martingale is obtained from the
actual pinned bounded-vector C² Itô theorem. All first and second derivative
caps and the unit-integral terminal identification are proved here; no
Dynkin or local-supermartingale premise is assumed. -/
theorem exists_dysonCutoff_log_martingale
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β δ : ℝ) (hδ : 0 < δ)
    (X : Time → Ω → Fin I.card → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (x : Fin I.card → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal ω) i) :
    ∃ M : Time → Ω → ℝ, Martingale M F P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ (∀ t, MemLp (M t) 2 P) ∧
      (M 0 =ᵐ[P] 0) ∧
      ∀ᵐ ω ∂P, ∀ T,
        jacobiSmoothLogVandermonde I.card δ (X T ω) -
          jacobiSmoothLogVandermonde I.card δ (X 0 ω) = M T ω +
            ∫ r in (0 : ℝ)..(T : ℝ), dysonLogGenerator I.card β δ (X r.toNNReal ω) := by
  classical
  let e := I.equivFin
  let a := fun t ω i => dysonCutoffDrift β δ (X t ω) i
  let K := fun (_t : Time) (_ω : Ω) (_i : Fin I.card) => (1 : ℝ)
  let f := jacobiSmoothLogVandermonde I.card δ
  have hf : ContDiff ℝ 2 f := jacobiSmoothLogVandermonde_contDiff I.card δ hδ
  have ha (i : Fin I.card) : ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r => a r.toNNReal ω i) volume s t := by
    filter_upwards [hXc] with ω hc
    intro s t
    exact (((dysonCutoffDrift_coordinate_lipschitz β δ hδ i).continuous.comp hc).comp
      continuous_real_toNNReal).intervalIntegrable s t
  have hKa (i : Fin I.card) : StronglyAdapted F (fun t ω => K t ω i) :=
    fun _ => stronglyMeasurable_const
  have hKc (i : Fin I.card) : ∀ᵐ ω ∂P, Continuous (fun t => K t ω i) :=
    Eventually.of_forall fun _ => continuous_const
  have hKb (i : Fin I.card) : ∀ᵐ ω ∂P, ∀ t, ‖K t ω i‖ ≤ ((1 : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun _ _ => by norm_num [K]
  have hXI (i : Fin I.card) (S : Time) : ∃ H : predictableL2Closure F P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) S ∧
      (fun ω => X S ω i - X 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) =ᵐ[P]
        itoTerminalIsometry (hB.1 (e.symm i)).1.toIsPreBrownianReal F
          (hB.stronglyAdapted (e.symm i)) (hB.increment_indep_past (e.symm i)) H := by
    obtain ⟨H, hH, hI⟩ := exists_brownian_terminal_one (hB.1 (e.symm i)).1.toIsPreBrownianReal F
      (hB.stronglyAdapted (e.symm i)) (hB.increment_indep_past (e.symm i)) S
    refine ⟨H, hH, ?_⟩
    filter_upwards [hXe, hI] with ω he hi
    rw [← hi, ← intervalIntegral.integral_of_le S.coe_nonneg, he S i, he 0 i]
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero]
    dsimp only [a, e]
    ring
  obtain ⟨C₁, hC₁⟩ := jacobiSmoothLogVandermonde_gradient_bounded I.card δ hδ
  obtain ⟨C₂, hC₂⟩ := jacobiSmoothLogVandermonde_hessian_bounded I.card δ hδ
  obtain ⟨J, hJ, hpath⟩ := vector_ito_C2_bounded_continuous
    (fun i => B (e.symm i)) (fun i => (hB.1 (e.symm i)).1) F
    (fun i => hB.stronglyAdapted (e.symm i)) (fun i => hB.increment_indep_past (e.symm i))
    (fun i j hij s t _ => hB.increments_indep
      (fun he => hij (e.symm.injective (Subtype.ext he))) s t)
    (fun i j _ s t hst => hB.pair_increment_indep_past (e.symm i) (e.symm j) s t hst)
    X a K hXa hXc ha hKa hKc (fun _ => 1) hKb hXI f hf C₁ C₂
    (Eventually.of_forall fun _ t i => hC₁ (X t _) i)
    (Eventually.of_forall fun _ t i j => hC₂ (X t _) i j)
  let M := fun t ω => ∑ i, J i t ω
  have hMm : Martingale M F P := martingale_finset_sum F J Finset.univ (fun i _ => (hJ i).2.1)
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := by
    filter_upwards [ae_all_iff.mpr fun i => (hJ i).2.2.1] with ω hc
    exact continuous_finsetSum _ fun i _ => hc i
  have hM2 (t : Time) : MemLp (M t) 2 P :=
    memLp_finsetSum _ fun i _ => (hJ i).2.2.2.1 t
  have hM0 : M 0 =ᵐ[P] 0 := by
    filter_upwards [hpath] with ω hp
    have hh := hp 0
    change (∑ i, J i 0 ω) = 0
    simpa only [sub_self, NNReal.coe_zero, Ioc_self, Measure.restrict_empty,
      integral_zero_measure, Finset.sum_const_zero, mul_zero, add_zero] using hh.symm
  refine ⟨M, hMm, hMc, hM2, hM0, ?_⟩
  filter_upwards [hpath, hXc] with ω hp hc
  intro T
  let D := fun i (r : ℝ) => vectorPartial f i (X r.toNNReal ω) * a r.toNNReal ω i
  let Q := fun i (r : ℝ) => vectorSecondPartial f i i (X r.toNNReal ω)
  have hD (i : Fin I.card) : IntegrableOn (D i) (Ioc (0 : ℝ) (T : ℝ)) := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((((vectorPartial_continuous f hf i).comp hc).mul
        ((dysonCutoffDrift_coordinate_lipschitz β δ hδ i).continuous.comp hc)).comp
          continuous_real_toNNReal).intervalIntegrable 0 T)
  have hQ (i : Fin I.card) : IntegrableOn (Q i) (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((((vectorSecondPartial_continuous f hf i i).comp hc).comp continuous_real_toNNReal).intervalIntegrable 0 T)
  have hDs : IntegrableOn (fun r => ∑ i, D i r) (Ioc (0 : ℝ) (T : ℝ)) :=
    integrable_finsetSum _ fun i _ => hD i
  have hQs : IntegrableOn (fun r => ∑ i, Q i r) (Ioc (0 : ℝ) (T : ℝ)) :=
    integrable_finsetSum _ fun i _ => hQ i
  have hreg : (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), D i r) +
      (1 / 2 : ℝ) * (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), Q i r) =
      ∫ r in (0 : ℝ)..(T : ℝ), dysonLogGenerator I.card β δ (X r.toNNReal ω) := by
    rw [intervalIntegral.integral_of_le T.coe_nonneg]
    change _ = ∫ r in Ioc (0 : ℝ) (T : ℝ), (∑ i, D i r) + (1 / 2 : ℝ) * ∑ i, Q i r
    rw [integral_add hDs (hQs.const_mul _), integral_const_mul,
      integral_finsetSum _ (fun i _ => hD i), integral_finsetSum _ (fun i _ => hQ i)]
  have hh := hp T
  simp only [K, one_pow, mul_one] at hh
  change f (X T ω) - f (X 0 ω) = M T ω + _ + _ at hh
  change f (X T ω) - f (X 0 ω) = M T ω + _
  linarith only [hh, hreg]

/-- Quantitative collision control from the named local stopped-Dynkin
lower bound. All deterministic barrier bounds, integrability and the Markov
step are proved; the sole stochastic premise is displayed as `hDynkin`. -/
theorem dysonLogBarrier_collision_probability_of_stopped_Dynkin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (δ R : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 1 ≤ R)
    (Z : Ω → Fin n → ℝ) (hZm : AEStronglyMeasurable Z P)
    (hZ : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ R ∧ ∀ i j, i ≠ j → δ ≤ |Z ω i - Z ω j|)
    (c₀ : ℝ)
    (hDynkin : c₀ ≤ ∫ ω, jacobiSmoothLogVandermonde n δ (Z ω) ∂P) :
    P.real {ω | ∃ i j, i ≠ j ∧ |Z ω i - Z ω j| ≤ δ} ≤
      ((n : ℝ) ^ 2 * Real.log (2 * R) - c₀) / (-Real.log δ) := by
  let U := (n : ℝ) ^ 2 * Real.log (2 * R)
  let L := (1 / 2 : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * Real.log (δ / 2)
  let F := fun ω => jacobiSmoothLogVandermonde n δ (Z ω)
  have hFi : Integrable F P := by
    apply (integrable_const (|L| + |U|)).mono'
      ((jacobiSmoothLogVandermonde_contDiff n δ hδ).continuous.comp_aestronglyMeasurable hZm)
    filter_upwards [hZ] with ω hz
    have hl : L ≤ F ω := dysonLogBarrier_lower n δ hδ (Z ω)
    have hu : F ω ≤ U := dysonLogBarrier_upper n δ R hδ hR (Z ω) hz.1 hz.2
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [le_abs_self (-L), abs_neg L, abs_nonneg U],
      by linarith [le_abs_self U, abs_nonneg L]⟩
  let W := fun ω => U - F ω
  have hWi : Integrable W P := (integrable_const U).sub hFi
  have hW0 : ∀ᵐ ω ∂P, 0 ≤ W ω := by
    filter_upwards [hZ] with ω hz
    exact sub_nonneg.mpr (dysonLogBarrier_upper n δ R hδ hR (Z ω) hz.1 hz.2)
  have hWA : (∫ ω, W ω ∂P) ≤ U - c₀ := by
    have he : (∫ ω, W ω ∂P) = U - ∫ ω, F ω ∂P := by
      dsimp only [W]
      rw [integral_sub (integrable_const U) hFi]
      simp
    rw [he]
    exact sub_le_sub_left hDynkin U
  have hE : ∀ᵐ ω ∂P, (∃ i j, i ≠ j ∧ |Z ω i - Z ω j| ≤ δ) → -Real.log δ ≤ W ω := by
    filter_upwards [hZ] with ω hz
    rintro ⟨i, j, hij, hg⟩
    have hu := dysonLogBarrier_collision_upper n δ R hδ hR (Z ω) hz.1 hz.2 i j hij hg
    change -Real.log δ ≤ U - F ω
    linarith
  have hb := stopped_barrier_event_probability_bound W hWi hW0 (U - c₀) (-Real.log δ)
    (neg_pos.mpr (Real.log_neg hδ hδ1)).le hWA _ hE
  apply (le_div_iff₀ (neg_pos.mpr (Real.log_neg hδ hδ1))).mpr
  change P.real {ω | ∃ i j, i ≠ j ∧ |Z ω i - Z ω j| ≤ δ} * (-Real.log δ) ≤ U - c₀
  rw [mul_comm]
  exact hb

/-- The smooth barrier is integrable at every measurable random
configuration in a bounded separated region. -/
theorem dysonLogBarrier_integrable_of_region
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (δ R : ℝ) (hδ : 0 < δ) (hR : 1 ≤ R)
    (Z : Ω → Fin n → ℝ) (hZm : AEStronglyMeasurable Z P)
    (hZ : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ R ∧ ∀ i j, i ≠ j → δ ≤ |Z ω i - Z ω j|) :
    Integrable (fun ω => jacobiSmoothLogVandermonde n δ (Z ω)) P := by
  let U := (n : ℝ) ^ 2 * Real.log (2 * R)
  let L := (1 / 2 : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * Real.log (δ / 2)
  apply (integrable_const (|L| + |U|)).mono'
    ((jacobiSmoothLogVandermonde_contDiff n δ hδ).continuous.comp_aestronglyMeasurable hZm)
  filter_upwards [hZ] with ω hz
  have hl : L ≤ jacobiSmoothLogVandermonde n δ (Z ω) := dysonLogBarrier_lower n δ hδ (Z ω)
  have hu : jacobiSmoothLogVandermonde n δ (Z ω) ≤ U := dysonLogBarrier_upper n δ R hδ hR (Z ω) hz.1 hz.2
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [le_abs_self (-L), abs_neg L, abs_nonneg U],
    by linarith [le_abs_self U, abs_nonneg L]⟩

/-- Actual stopped log-Dynkin lower bound. The geometric premise says
only that the path remains separated up to the genuine bounded stopping
time. The martingale, optional sampling and nonnegative generator are proved. -/
theorem dysonCutoff_stopped_log_lower
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β δ R : ℝ) (hβ : 1 ≤ β) (hδ : 0 < δ) (hR : 1 ≤ R)
    (X : Time → Ω → Fin I.card → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hXp : IsStronglyProgressive F X)
    (x : Fin I.card → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal ω) i)
    (τ : Ω → WithTop Time) (hτ : IsStoppingTime F τ) (T : Time)
    (hτT : ∀ ω, τ ω ≤ (T : WithTop Time))
    (hregion : ∀ᵐ ω ∂P, ‖X (τ ω).untopA ω‖ ≤ R ∧
      ∀ s ≤ (τ ω).untopA, ∀ i j, i ≠ j → δ ≤ |X s ω i - X s ω j|) :
    jacobiSmoothLogVandermonde I.card δ x ≤
      ∫ ω, jacobiSmoothLogVandermonde I.card δ (X (τ ω).untopA ω) ∂P := by
  classical
  let f := jacobiSmoothLogVandermonde I.card δ
  obtain ⟨M, hM, hMc, _hM2, hM0, he⟩ := exists_dysonCutoff_log_martingale hB I β δ hδ X hXa hXc x hXe
  obtain ⟨hMi, hMs⟩ := continuous_martingale_bounded_stopped_setIntegral F M hM hMc τ hτ T hτT
  have hMmean : (∫ ω, stoppedValue M τ ω ∂P) = 0 := by
    have hm := hMs univ MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    exact hm.trans (martingale_integral_eq_zero_of_initial hM hM0 (T + 1))
  have hX0 : X 0 =ᵐ[P] (fun _ => x) := by
    filter_upwards [hXe, ae_all_iff.mpr (fun i : Fin I.card =>
      (hB.1 (I.equivFin.symm i)).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)] with ω he hz
    ext i
    rw [he 0 i, hz i]
    simp
  have hZm : AEStronglyMeasurable (fun ω => X (τ ω).untopA ω) P :=
    ((stronglyMeasurable_stoppedValue_of_le hXp hτ hτT).mono (F.le T)).aestronglyMeasurable
  have hZi := dysonLogBarrier_integrable_of_region I.card δ R hδ hR _ hZm
    (hregion.mono fun ω hr => ⟨hr.1, hr.2 _ le_rfl⟩)
  have hlower : ∀ᵐ ω ∂P, f x + stoppedValue M τ ω ≤ f (X (τ ω).untopA ω) := by
    filter_upwards [he, hregion, hX0] with ω he hr hx0
    let t := (τ ω).untopA
    have hg : 0 ≤ ∫ r in (0 : ℝ)..(t : ℝ), dysonLogGenerator I.card β δ (X r.toNNReal ω) := by
      apply intervalIntegral.integral_nonneg t.coe_nonneg
      intro r hrt
      have hs : r.toNNReal ≤ t := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hrt.1]
        exact hrt.2
      exact dysonLogGenerator_nonneg I.card β δ hβ hδ _ (hr.2 _ hs)
    have hh := he t
    rw [hx0] at hh
    change f x + M t ω ≤ f (X t ω)
    linarith
  have hi := integral_mono_ae ((integrable_const (f x)).add hMi) hZi hlower
  have hi' : (∫ ω, f x + stoppedValue M τ ω ∂P) ≤
      ∫ ω, f (X (τ ω).untopA ω) ∂P := by convert! hi using 1
  have hh : (∫ ω, f x + stoppedValue M τ ω ∂P) = f x := by
    rw [integral_add (integrable_const _) hMi, hMmean]
    simp
  rw [hh] at hi'
  exact hi'

/-- Quantitative collision probability at an actual separated bounded
stopping time, with no assumed local-supermartingale or stopped-Dynkin input. -/
theorem dysonCutoff_stopped_collision_probability
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β δ R : ℝ) (hβ : 1 ≤ β) (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 1 ≤ R)
    (X : Time → Ω → Fin I.card → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hXp : IsStronglyProgressive F X)
    (x : Fin I.card → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal ω) i)
    (τ : Ω → WithTop Time) (hτ : IsStoppingTime F τ) (T : Time)
    (hτT : ∀ ω, τ ω ≤ (T : WithTop Time))
    (hregion : ∀ᵐ ω ∂P, ‖X (τ ω).untopA ω‖ ≤ R ∧
      ∀ s ≤ (τ ω).untopA, ∀ i j, i ≠ j → δ ≤ |X s ω i - X s ω j|) :
    P.real {ω | ∃ i j, i ≠ j ∧ |X (τ ω).untopA ω i - X (τ ω).untopA ω j| ≤ δ} ≤
      ((I.card : ℝ) ^ 2 * Real.log (2 * R) - jacobiSmoothLogVandermonde I.card δ x) / (-Real.log δ) := by
  apply dysonLogBarrier_collision_probability_of_stopped_Dynkin I.card δ R hδ hδ1 hR
    (fun ω => X (τ ω).untopA ω)
    (((stronglyMeasurable_stoppedValue_of_le hXp hτ hτT).mono (F.le T)).aestronglyMeasurable)
    (hregion.mono fun ω hr => ⟨hr.1, hr.2 _ le_rfl⟩)
  exact dysonCutoff_stopped_log_lower hB I β δ R hβ hδ hR X hXa hXc hXp x hXe τ hτ T hτT hregion

/-- Closed nonnegative form of the pinned minimum-pair-gap sensor. -/
theorem jacobiGapSensor_nonneg_iff (n : ℕ) (δ : ℝ) (z : Fin n → ℝ) :
    0 ≤ jacobiGapSensor n δ z ↔ ∀ i j, i ≠ j → δ ≤ |z i - z j| := by
  rw [jacobiGapSensor, Finset.le_inf'_iff]
  constructor
  · intro h i j hij
    have hh := h (some (i, j)) (Finset.mem_univ _)
    simpa only [ite_eq_right hij, sub_nonneg] using hh
  · intro h p _
    rcases p with _ | ⟨i, j⟩
    · norm_num
    · by_cases hij : i = j
      · simp only [ite_eq_left hij]; norm_num
      · simpa only [ite_eq_right hij, sub_nonneg] using h i j hij

/-- One continuous scalar monitor for the finite radius and pair-distance
localization region. The positive dummy in the gap sensor includes empty rows. -/
def dysonLogExitMonitor (n : ℕ) (δ R : ℝ) (z : Fin n → ℝ) : ℝ :=
  max (‖z‖ - R) (-jacobiGapSensor n δ z)

theorem dysonLogExitMonitor_continuous (n : ℕ) (δ R : ℝ) :
    Continuous (dysonLogExitMonitor n δ R) :=
  (continuous_norm.sub continuous_const).max ((jacobiGapSensor_continuous n δ).neg)

/-- A nonpositive monitor is exactly the closed safe region. -/
theorem dysonLogExitMonitor_nonpos_iff (n : ℕ) (δ R : ℝ) (z : Fin n → ℝ) :
    dysonLogExitMonitor n δ R z ≤ 0 ↔ ‖z‖ ≤ R ∧ ∀ i j, i ≠ j → δ ≤ |z i - z j| := by
  simp only [dysonLogExitMonitor, max_le_iff, sub_nonpos, neg_nonpos,
    jacobiGapSensor_nonneg_iff]

/-- A strictly negative monitor is exactly the open safe region. -/
theorem dysonLogExitMonitor_neg_iff (n : ℕ) (δ R : ℝ) (z : Fin n → ℝ) :
    dysonLogExitMonitor n δ R z < 0 ↔ ‖z‖ < R ∧ ∀ i j, i ≠ j → δ < |z i - z j| := by
  simp only [dysonLogExitMonitor, max_lt_iff, sub_neg, neg_neg_iff_pos,
    jacobiGapSensor_pos_iff]

/-- The monitor's upper threshold is precisely the compact-domain boundary. -/
theorem dysonLogExitMonitor_nonneg_iff (n : ℕ) (δ R : ℝ) (z : Fin n → ℝ) :
    0 ≤ dysonLogExitMonitor n δ R z ↔ dysonCutoffUnsafe δ R z := by
  rw [← not_lt, dysonLogExitMonitor_neg_iff]
  simp only [not_and_or, not_lt, not_forall, exists_prop, dysonCutoffUnsafe]

/-- A continuous monitor started below its threshold remains below or at
that threshold up to and including its first hitting time. -/
theorem upperThresholdTime_monitor_le_of_le {Ω : Type*}
    (Y : Time → Ω → ℝ) (a : ℝ) (ω : Ω) (hc : Continuous (fun t => Y t ω))
    (hzero : Y 0 ω ≤ a) (s : Time)
    (hs : (s : WithTop Time) ≤ upperThresholdTime Y a ω) : Y s ω ≤ a := by
  by_cases hlt : (s : WithTop Time) < upperThresholdTime Y a ω
  · apply (lt_of_not_ge ?_).le
    intro hbad
    exact not_le_of_gt hlt ((upperThresholdTime_le_iff hc).mpr ⟨s, le_rfl, hbad⟩)
  · exact (upperThresholdTime_value_eq hc hzero (le_antisymm (le_of_not_gt hlt) hs)).le

/-- The genuine bounded monitor stopping time automatically supplies all
geometric prefix bounds required by the stopped log-Dynkin estimate. -/
theorem dysonLogExitMonitor_stopped_region {Ω : Type*}
    (n : ℕ) (δ R : ℝ) (X : Time → Ω → Fin n → ℝ)
    (hXc : ∀ ω, Continuous (fun t => X t ω)) (ω : Ω)
    (hzero : ‖X 0 ω‖ ≤ R ∧ ∀ i j, i ≠ j → δ ≤ |X 0 ω i - X 0 ω j|)
    (T : Time) :
    let ρ := min (T : WithTop Time)
      (upperThresholdTime (fun t ω => dysonLogExitMonitor n δ R (X t ω)) 0 ω)
    ‖X ρ.untopA ω‖ ≤ R ∧
      ∀ s ≤ ρ.untopA, ∀ i j, i ≠ j → δ ≤ |X s ω i - X s ω j| := by
  dsimp only
  let Y := fun t ω => dysonLogExitMonitor n δ R (X t ω)
  let τ := upperThresholdTime Y 0 ω
  let ρ := min (T : WithTop Time) τ
  have hρT : ρ ≤ (T : WithTop Time) := min_le_left _ _
  have hρne : ρ ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hρT
  have hρcoe : ((ρ.untopA : Time) : WithTop Time) = ρ := by
    rw [WithTop.untopA_eq_untop hρne]
    exact WithTop.coe_untop _ _
  have hprefix (s : Time) (hs : s ≤ ρ.untopA) :
      ‖X s ω‖ ≤ R ∧ ∀ i j, i ≠ j → δ ≤ |X s ω i - X s ω j| := by
    apply (dysonLogExitMonitor_nonpos_iff n δ R (X s ω)).mp
    apply upperThresholdTime_monitor_le_of_le Y 0 ω
      ((dysonLogExitMonitor_continuous n δ R).comp (hXc ω))
      ((dysonLogExitMonitor_nonpos_iff n δ R (X 0 ω)).mpr hzero) s
    calc
      (s : WithTop Time) ≤ ((ρ.untopA : Time) : WithTop Time) := by exact_mod_cast hs
      _ = ρ := hρcoe
      _ ≤ τ := min_le_right _ _
  exact ⟨(hprefix _ le_rfl).1, fun s hs => (hprefix s hs).2⟩

/-- The finite-horizon first radius-or-gap exit clock. -/
def dysonLogBoundedExit {Ω : Type*} (n : ℕ) (δ R : ℝ)
    (X : Time → Ω → Fin n → ℝ) (T : Time) (ω : Ω) : WithTop Time :=
  min (T : WithTop Time)
    (upperThresholdTime (fun t ω => dysonLogExitMonitor n δ R (X t ω)) 0 ω)

theorem dysonLogBoundedExit_le {Ω : Type*} (n : ℕ) (δ R : ℝ)
    (X : Time → Ω → Fin n → ℝ) (T : Time) (ω : Ω) :
    dysonLogBoundedExit n δ R X T ω ≤ (T : WithTop Time) := min_le_left _ _

/-- The bounded compact-domain exit is an actual stopping time whenever
the supplied adapted paths are everywhere continuous. -/
theorem dysonLogBoundedExit_isStoppingTime {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration Time m) (n : ℕ) (δ R : ℝ) (X : Time → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted F X) (hXc : ∀ ω, Continuous (fun t => X t ω)) (T : Time) :
    IsStoppingTime F (dysonLogBoundedExit n δ R X T) :=
  (isStoppingTime_const F T).min (upperThresholdTime_isStoppingTime
    (fun t => ((dysonLogExitMonitor_continuous n δ R).comp_stronglyMeasurable (hXa t)).measurable)
    (fun ω => (dysonLogExitMonitor_continuous n δ R).comp (hXc ω)) 0)

/-- The actual first compact-domain exit supplies the quantitative
collision estimate with no geometric stopping or Dynkin premise left. -/
theorem dysonCutoff_first_exit_collision_probability
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β δ R : ℝ) (hβ : 1 ≤ β) (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 1 ≤ R)
    (X : Time → Ω → Fin I.card → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous (fun t => X t ω)) (x : Fin I.card → ℝ)
    (hx : ‖x‖ ≤ R ∧ ∀ i j, i ≠ j → δ ≤ |x i - x j|)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal ω) i) (T : Time) :
    P.real {ω | ∃ i j, i ≠ j ∧
      |X (dysonLogBoundedExit I.card δ R X T ω).untopA ω i -
        X (dysonLogBoundedExit I.card δ R X T ω).untopA ω j| ≤ δ} ≤
      ((I.card : ℝ) ^ 2 * Real.log (2 * R) - jacobiSmoothLogVandermonde I.card δ x) / (-Real.log δ) := by
  have hX0 : X 0 =ᵐ[P] (fun _ => x) := by
    filter_upwards [hXe, ae_all_iff.mpr (fun i : Fin I.card =>
      (hB.1 (I.equivFin.symm i)).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)] with ω he hz
    ext i
    rw [he 0 i, hz i]
    simp
  apply dysonCutoff_stopped_collision_probability hB I β δ R hβ hδ hδ1 hR X hXa
    (Eventually.of_forall hXc) (hXa.isStronglyProgressive_of_continuous hXc) x hXe
    (dysonLogBoundedExit I.card δ R X T) (dysonLogBoundedExit_isStoppingTime F I.card δ R X hXa hXc T)
    T (dysonLogBoundedExit_le I.card δ R X T)
  filter_upwards [hX0] with ω hzero
  exact dysonLogExitMonitor_stopped_region I.card δ R X hXc ω (by rw [hzero]; exact hx) T

/-- The finite-horizon compact-domain exit depends only on the supplied
sample path, so simultaneous path equality transports its stopped values. -/
theorem dysonLogBoundedExit_congr {Ω : Type*} (n : ℕ) (δ R : ℝ)
    (X Y : Time → Ω → Fin n → ℝ) (T : Time) (ω : Ω)
    (he : ∀ t, X t ω = Y t ω) :
    dysonLogBoundedExit n δ R X T ω = dysonLogBoundedExit n δ R Y T ω := by
  have hs : {s : Time | 0 ≤ dysonLogExitMonitor n δ R (X s ω)} =
      {s : Time | 0 ≤ dysonLogExitMonitor n δ R (Y s ω)} := by
    ext s
    change (0 ≤ dysonLogExitMonitor n δ R (X s ω)) ↔
      (0 ≤ dysonLogExitMonitor n δ R (Y s ω))
    rw [he s]
  unfold dysonLogBoundedExit upperThresholdTime
  rw [hs]

/-- The genuine first-exit collision bound applies to the actual original
cutoff paths with only a.e. continuity. The relative filtration is internal
and no usual-condition assumption is added to the statement. -/
theorem dysonCutoff_first_exit_collision_probability_of_ae_continuous
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β δ R : ℝ) (hβ : 1 ≤ β) (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 1 ≤ R)
    (X : Time → Ω → Fin I.card → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (x : Fin I.card → ℝ)
    (hx : ‖x‖ ≤ R ∧ ∀ i j, i ≠ j → δ ≤ |x i - x j|)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal ω) i) (T : Time) :
    P.real {ω | ∃ i j, i ≠ j ∧
      |X (dysonLogBoundedExit I.card δ R X T ω).untopA ω i -
        X (dysonLogBoundedExit I.card δ R X T ω).untopA ω j| ≤ δ} ≤
      ((I.card : ℝ) ^ 2 * Real.log (2 * R) - jacobiSmoothLogVandermonde I.card δ x) / (-Real.log δ) := by
  obtain ⟨V, hVa, hVc, hVX⟩ := exists_everywhere_continuous_relative_version hXa hXc
  have hVe : ∀ᵐ ω ∂P, ∀ T i, V T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (V r.toNNReal ω) i := by
    filter_upwards [hXe, hVX] with ω he hv
    intro T i
    simp_rw [hv]
    exact he T i
  have hb := dysonCutoff_first_exit_collision_probability hB.on_relativeFiltration I β δ R hβ hδ hδ1 hR
    V hVa hVc x hx hVe T
  have hset : {ω | ∃ i j, i ≠ j ∧
      |X (dysonLogBoundedExit I.card δ R X T ω).untopA ω i -
        X (dysonLogBoundedExit I.card δ R X T ω).untopA ω j| ≤ δ} =ᵐ[P]
      {ω | ∃ i j, i ≠ j ∧
      |V (dysonLogBoundedExit I.card δ R V T ω).untopA ω i -
        V (dysonLogBoundedExit I.card δ R V T ω).untopA ω j| ≤ δ} := by
    filter_upwards [hVX] with ω hv
    rw [dysonLogBoundedExit_congr I.card δ R V X T ω hv]
    simp only [hv]
  have hm := congrArg ENNReal.toReal (measure_congr hset)
  change P.real _ = P.real _ at hm
  rwa [hm]

/-- Uniform initial separation replaces the cutoff-dependent initial
smooth barrier by a fixed constant in the collision probability estimate. -/
theorem dysonCutoff_first_exit_collision_probability_initial_gap
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β δ R κ : ℝ) (hβ : 1 ≤ β) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hR : 1 ≤ R) (hκ : 0 < κ) (hδκ : δ ≤ κ)
    (X : Time → Ω → Fin I.card → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (x : Fin I.card → ℝ)
    (hx : ‖x‖ ≤ R ∧ ∀ i j, i ≠ j → κ ≤ |x i - x j|)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal ω) i) (T : Time) :
    P.real {ω | ∃ i j, i ≠ j ∧
      |X (dysonLogBoundedExit I.card δ R X T ω).untopA ω i -
        X (dysonLogBoundedExit I.card δ R X T ω).untopA ω j| ≤ δ} ≤
      ((I.card : ℝ) ^ 2 * Real.log (2 * R) -
        (1 / 2 : ℝ) * (I.card : ℝ) * ((I.card - 1 : ℕ) : ℝ) * Real.log κ) / (-Real.log δ) := by
  have hb := dysonCutoff_first_exit_collision_probability_of_ae_continuous hB I β δ R hβ hδ hδ1 hR
    X hXa hXc x ⟨hx.1, fun i j hij => hδκ.trans (hx.2 i j hij)⟩ hXe T
  apply hb.trans
  apply div_le_div_of_nonneg_right _ (neg_pos.mpr (Real.log_neg hδ hδ1)).le
  exact sub_le_sub_left (jacobiSmoothLogVandermonde_initial_lower I.card δ κ hδ hκ hδκ x hx.2) _

/-- The finite sup-norm square is bounded by the Euclidean square radius. -/
theorem norm_sq_le_dysonRadius {ι : Type*} [Fintype ι] (z : ι → ℝ) : ‖z‖ ^ 2 ≤ dysonRadius z := by
  have hR : 0 ≤ dysonRadius z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : ‖z‖ ≤ Real.sqrt (dysonRadius z) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    have hi : z i ^ 2 ≤ dysonRadius z := Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
    have hs := Real.sq_sqrt hR
    rw [Real.norm_eq_abs]
    have hi0 := abs_nonneg (z i)
    nlinarith [sq_abs (z i), Real.sqrt_nonneg (dysonRadius z)]
  have hh := pow_le_pow_left₀ (norm_nonneg z) hn 2
  rwa [Real.sq_sqrt hR] at hh

/-- Relabelling the actual radial maximal estimate to the `Fin I.card`
coordinates used by the imported smooth log-Vandermonde test. -/
theorem dysonCutoff_fin_radius_hit_probability
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 < δ)
    (X : Time → Ω → Fin I.card → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C)
    (x : Fin I.card → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal ω) i)
    (r : ℝ) (hr : 0 ≤ r) (T : Time) :
    r * P.real {ω | ∃ s ≤ T, r ≤ dysonRadius (X s ω)} ≤ dysonRadius x +
      ((I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)) * (T : ℝ) := by
  classical
  let e := I.equivFin
  let Y := fun t ω (i : I) => X t ω (e i)
  have hnorm (z : Fin I.card → ℝ) : ‖fun i : I => z (e i)‖ = ‖z‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => norm_le_pi_norm z (e i)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro k
      simpa only [Equiv.apply_symm_apply] using norm_le_pi_norm (fun i : I => z (e i)) (e.symm k)
  have hrad (z : Fin I.card → ℝ) : dysonRadius (fun i : I => z (e i)) = dysonRadius z :=
    e.sum_comp (fun k => z k ^ 2)
  have hYa : StronglyAdapted F Y := fun t =>
    (continuous_pi fun i : I => continuous_apply (e i)).comp_stronglyMeasurable (hXa t)
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := hXc.mono fun _ hc =>
    continuous_pi fun i => (continuous_apply (e i)).comp hc
  have hY2 (t : Time) : MemLp (Y t) 2 P := MemLp.of_eval fun i => (hX2 t).eval (e i)
  have hYcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖Y t ω‖ ^ 2 ∂P) ≤ C := by
    intro T
    obtain ⟨C, hC, hb⟩ := hcap T
    refine ⟨C, hC, fun t ht => ?_⟩
    simpa only [Y, hnorm] using hb t ht
  have hYe : ∀ᵐ ω ∂P, ∀ T (i : I), Y T ω i = x (e i) + B i T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (Y r.toNNReal ω) i := by
    filter_upwards [hXe] with ω he
    intro T i
    dsimp only [Y]
    simp_rw [dysonCutoffDrift_equiv]
    have hh := he T (e i)
    simp only [e, Equiv.symm_apply_apply] at hh
    convert! hh using 1
  have hb := dysonCutoff_radius_hit_probability_bound_of_ae_continuous hB I β δ hβ hδ Y hYa hYc
    hY2 hYcap (fun i => x (e i)) hYe r hr T
  simpa only [Y, hrad] using hb

/-- The scalar monitor threshold is exactly the deterministic compact-domain
exit already used in cutoff coherence and gluing. -/
theorem dysonLogExitMonitor_threshold_eq_cutoffExit {Ω : Type*}
    (n : ℕ) (δ R : ℝ) (X : Time → Ω → Fin n → ℝ) (ω : Ω) :
    upperThresholdTime (fun t ω => dysonLogExitMonitor n δ R (X t ω)) 0 ω =
      dysonCutoffExit δ R (fun t => X t ω) := by
  classical
  have hs : {t : Time | 0 ≤ dysonLogExitMonitor n δ R (X t ω)} =
      {t : Time | dysonCutoffUnsafe δ R (X t ω)} := by
    ext t
    exact dysonLogExitMonitor_nonneg_iff n δ R (X t ω)
  unfold upperThresholdTime
  rw [hs]
  by_cases hn : {t : Time | dysonCutoffUnsafe δ R (X t ω)}.Nonempty
  · rw [ite_eq_left hn]
    exact WithTop.coe_sInf' hn (OrderBot.bddBelow _)
  · rw [ite_eq_right hn]
    dsimp only [dysonCutoffExit]
    rw [Set.not_nonempty_iff_eq_empty.mp hn, image_empty, sInf_empty]

/-- Actual quantitative compact-domain exit estimate: the radius exit is
controlled by the radial martingale and the gap exit by the logarithmic one.
Both estimates are uniform in the reciprocal cutoff except for the explicit
`1/(-log δ)` factor. -/
theorem dysonCutoff_exit_probability_bound
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β δ R κ : ℝ) (hβ : 1 ≤ β) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hR : 1 ≤ R) (hκ : 0 < κ) (hδκ : δ ≤ κ)
    (X : Time → Ω → Fin I.card → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C)
    (x : Fin I.card → ℝ) (hx : ‖x‖ ≤ R ∧ ∀ i j, i ≠ j → κ ≤ |x i - x j|)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), dysonCutoffDrift β δ (X r.toNNReal ω) i) (T : Time) :
    P.real {ω | dysonCutoffExit δ R (fun t => X t ω) ≤ (T : WithTop Time)} ≤
      (dysonRadius x + ((I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)) * (T : ℝ)) / R ^ 2 +
      ((I.card : ℝ) ^ 2 * Real.log (2 * R) -
        (1 / 2 : ℝ) * (I.card : ℝ) * ((I.card - 1 : ℕ) : ℝ) * Real.log κ) / (-Real.log δ) := by
  classical
  let A := {ω | dysonCutoffExit δ R (fun t => X t ω) ≤ (T : WithTop Time)}
  let E := {ω | ∃ s ≤ T, R ^ 2 ≤ dysonRadius (X s ω)}
  let C := {ω | ∃ i j, i ≠ j ∧
    |X (dysonLogBoundedExit I.card δ R X T ω).untopA ω i -
      X (dysonLogBoundedExit I.card δ R X T ω).untopA ω j| ≤ δ}
  have hsub : ∀ᵐ ω ∂P, ω ∈ A → ω ∈ E ∪ C := by
    filter_upwards [hXc] with ω hc
    intro hhit
    have ht : upperThresholdTime (fun t ω => dysonLogExitMonitor I.card δ R (X t ω)) 0 ω ≤
        (T : WithTop Time) := by
      rw [dysonLogExitMonitor_threshold_eq_cutoffExit]
      exact hhit
    let ρ := dysonLogBoundedExit I.card δ R X T ω
    have hρT : ρ ≤ (T : WithTop Time) := dysonLogBoundedExit_le I.card δ R X T ω
    have hρne : ρ ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hρT
    have hτeq : upperThresholdTime (fun t ω => dysonLogExitMonitor I.card δ R (X t ω)) 0 ω =
        (((ρ.untopA : Time)) : WithTop Time) := by
      have hρeq : ρ = upperThresholdTime (fun t ω => dysonLogExitMonitor I.card δ R (X t ω)) 0 ω :=
        min_eq_right ht
      rw [← hρeq, WithTop.untopA_eq_untop hρne]
      exact (WithTop.coe_untop _ _).symm
    have hmon := upperThresholdTime_value_ge (fun t ω => dysonLogExitMonitor I.card δ R (X t ω))
      0 ω ((dysonLogExitMonitor_continuous I.card δ R).comp hc) ρ.untopA hτeq
    rcases (dysonLogExitMonitor_nonneg_iff I.card δ R _).mp hmon with hr | ⟨i, j, hij, hg⟩
    · left
      refine ⟨ρ.untopA, WithTop.untopA_le hρT, ?_⟩
      exact (pow_le_pow_left₀ (by linarith : 0 ≤ R) hr 2).trans (norm_sq_le_dysonRadius _)
    · right
      exact ⟨i, j, hij, hg⟩
  have hA : P.real A ≤ P.real E + P.real C :=
    (ENNReal.toReal_mono (by finiteness) (measure_mono_ae hsub)).trans (measureReal_union_le E C)
  have hrad := dysonCutoff_fin_radius_hit_probability hB I β δ (by linarith) hδ X hXa hXc
    hX2 hcap x hXe (R ^ 2) (sq_nonneg R) T
  have hE : P.real E ≤ (dysonRadius x +
      ((I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)) * (T : ℝ)) / R ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < R))).mpr
    rw [mul_comm]
    exact hrad
  have hC := dysonCutoff_first_exit_collision_probability_initial_gap hB I β δ R κ hβ hδ hδ1 hR hκ hδκ
    X hXa hXc x hx hXe T
  exact hA.trans (add_le_add hE hC)

end
end InfiniteDyson
