module

public import InfiniteDyson.RegularReciprocal
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Principal drifts and common translations, Assiotis–Li, §8.1. -/
@[expose] public section
open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology
namespace InfiniteDyson
noncomputable section

/-- Common spatial translations preserve all the gaps. -/
@[simp] theorem realGaps_add_const (x : ℤ → ℝ) (c : ℝ) :
    realGaps (fun i => x i + c) = realGaps x := by
  funext i
  simp only [realGaps]
  ring

/-- Regular particles escape to the right. -/
theorem RegularGaps.tendsto_atTop {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) :
    Tendsto x atTop atTop := by
  apply h.strictMono.monotone.tendsto_atTop_atTop_iff.mpr
  intro b
  obtain ⟨K, _, _, hK⟩ := h.exists_bounding_labels hκ hρ b
  exact ⟨(K : ℤ), hK.le⟩

/-- Regular particles escape to the left. -/
theorem RegularGaps.tendsto_atBot {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) :
    Tendsto x atBot atBot := by
  apply h.strictMono.monotone.tendsto_atBot_atBot_iff.mpr
  intro b
  obtain ⟨K, _, hK, _⟩ := h.exists_bounding_labels hκ hρ (-b)
  exact ⟨-(K : ℤ), by simpa only [neg_neg] using hK.le⟩

/-- Moving both endpoints of an integer interval by one changes just two summands. -/
theorem sum_Icc_shift_one (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc (a + 1) (b + 1), f j =
      (∑ j ∈ Finset.Icc a b, f j) + f (b + 1) - f a := by
  rw [← Finset.sum_Ico_add_eq_sum_Icc (by omega : a + 1 ≤ b + 1),
    Finset.Ico_add_one_add_one_eq_Ioc,
    ← Finset.add_sum_Ioc_eq_sum_Icc hab]
  ring

/-- A symmetric principal sum has the same limit after any fixed shift of its label centre. -/
theorem tendsto_centered_sums_of_tendsto_zero {f : ℤ → ℝ} {r : ℝ}
    (hp : Tendsto f atTop (𝓝 0)) (hm : Tendsto f atBot (𝓝 0))
    (hs : Tendsto (fun K : ℕ => ∑ j ∈ labelBlock K, f j) atTop (𝓝 r)) (i : ℤ) :
    Tendsto (fun K : ℕ => ∑ j ∈ Finset.Icc (i - (K : ℤ)) (i + (K : ℤ)), f j)
      atTop (𝓝 r) := by
  have hn : Tendsto (fun K : ℕ => (K : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnn := tendsto_neg_atTop_atBot.comp hn
  have hright (j : ℤ) : Tendsto (fun K : ℕ => f (j + (K : ℤ))) atTop (𝓝 0) :=
    hp.comp (tendsto_atTop_add_const_left atTop j hn)
  have hleft (j : ℤ) : Tendsto (fun K : ℕ => f (j - (K : ℤ))) atTop (𝓝 0) := by
    simpa only [sub_eq_add_neg, Function.comp_def, Pi.neg_apply] using hm.comp (tendsto_atBot_add_const_left atTop j hnn)
  refine Int.inductionOn' i 0 ?_ ?_ ?_
  · simpa only [zero_sub, zero_add, labelBlock] using hs
  · intro j hj ih
    have ht := (ih.add (hright (j + 1))).sub (hleft j)
    simp only [add_zero, sub_zero] at ht
    apply ht.congr'
    apply Eventually.of_forall
    intro K
    have heq := sum_Icc_shift_one f (show j - (K : ℤ) ≤ j + (K : ℤ) by omega)
    have hi₁ : j + 1 - (K : ℤ) = (j - (K : ℤ)) + 1 := by ring
    have hi₂ : j + 1 + (K : ℤ) = (j + (K : ℤ)) + 1 := by ring
    dsimp only
    rw [hi₁, hi₂]
    exact heq.symm
  · intro j hj ih
    have ht := (ih.sub (hright j)).add (hleft (j - 1))
    simp only [sub_zero, add_zero] at ht
    apply ht.congr'
    apply Eventually.of_forall
    intro K
    have heq := sum_Icc_shift_one f
      (show j - 1 - (K : ℤ) ≤ j - 1 + (K : ℤ) by omega)
    have hi₁ : j - 1 - (K : ℤ) + 1 = j - (K : ℤ) := by ring
    have hi₂ : j - 1 + (K : ℤ) + 1 = j + (K : ℤ) := by ring
    rw [hi₁, hi₂] at heq
    dsimp only
    linarith

/-- A zero cutoff leaves every reciprocal unchanged, including Lean's reciprocal at zero. -/
theorem zero_cutoff_reciprocal (y : ℝ) : (if (0 : ℝ) < |y| then y⁻¹ else 0) = y⁻¹ := by
  by_cases hy : y = 0
  · simp [hy]
  · simp only [ite_eq_left (abs_pos.mpr hy)]

/-- The principal drift partial sum includes its zero diagonal harmlessly. -/
theorem principalDriftPartial_eq_sum (x : ℤ → ℝ) (i : ℤ) (K : ℕ) :
    principalDriftPartial x i K =
      ∑ j ∈ Finset.Icc (i - (K : ℤ)) (i + (K : ℤ)), (x i - x j)⁻¹ := by
  rw [principalDriftPartial, Finset.sum_erase_eq_sub (by simp : i ∈ Finset.Icc (i - (K : ℤ)) (i + (K : ℤ)))]
  simp

/-- The principal drift exists for each label of a regular initial configuration. -/
theorem RegularGaps.exists_principalDriftPartial_limit {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) (i : ℤ) :
    ∃ r : ℝ, Tendsto (principalDriftPartial x i) atTop (𝓝 r) := by
  have hshift : RegularGaps κ ρ p (realGaps (fun j => x j + (-x i))) := by
    simpa only [realGaps_add_const] using h
  obtain ⟨r, hr⟩ := hshift.exists_labelReciprocal_limit hκ hρ 0
  have hs : Tendsto (fun K : ℕ => ∑ j ∈ labelBlock K, (x i - x j)⁻¹) atTop (𝓝 (-r)) := by
    convert hr.neg using 1
    funext K
    simp only [labelReciprocal, zero_cutoff_reciprocal, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show x i - x j = -(x j + -x i) by ring, inv_neg]
  have hp : Tendsto (fun j => (x i - x j)⁻¹) atTop (𝓝 0) := by
    have ht := tendsto_neg_atTop_atBot.comp (h.tendsto_atTop hκ hρ)
    have ht' := tendsto_atBot_add_const_left atTop (x i) ht
    apply ht'.inv_tendsto_atBot.congr'
    exact Eventually.of_forall fun j => by
      change (x i + -(x j))⁻¹ = (x i - x j)⁻¹
      rw [sub_eq_add_neg]
  have hm : Tendsto (fun j => (x i - x j)⁻¹) atBot (𝓝 0) := by
    have ht := tendsto_neg_atBot_atTop.comp (h.tendsto_atBot hκ hρ)
    have ht' := tendsto_atTop_add_const_left atBot (x i) ht
    apply ht'.inv_tendsto_atTop.congr'
    exact Eventually.of_forall fun j => by
      change (x i + -(x j))⁻¹ = (x i - x j)⁻¹
      rw [sub_eq_add_neg]
  refine ⟨-r, ?_⟩
  have heq : principalDriftPartial x i =
      (fun K : ℕ => ∑ j ∈ Finset.Icc (i - (K : ℤ)) (i + (K : ℤ)), (x i - x j)⁻¹) :=
    funext (principalDriftPartial_eq_sum x i)
  rw [heq]
  exact tendsto_centered_sums_of_tendsto_zero hp hm hs i

/-- The `principalDrift` is the actual limit of its partial sums. -/
theorem RegularGaps.principalDriftPartial_tendsto {κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularGaps κ ρ p (realGaps x)) (hκ : 0 < κ) (hρ : 0 < ρ) (i : ℤ) :
    Tendsto (principalDriftPartial x i) atTop (𝓝 (principalDrift x i)) := by
  obtain ⟨r, hr⟩ := h.exists_principalDriftPartial_limit hκ hρ i
  have heq : principalDrift x i = r := by
    exact hr.limUnder_eq
  rwa [heq]

/-- Common spatial translations leave every partial interaction unchanged. -/
@[simp] theorem principalDriftPartial_add_const (x : ℤ → ℝ) (c : ℝ) (i : ℤ) :
    principalDriftPartial (fun j => x j + c) i = principalDriftPartial x i := by
  funext K
  simp only [principalDriftPartial, add_sub_add_right_eq_sub]

/-- Common spatial translations leave the principal interaction unchanged. -/
@[simp] theorem principalDrift_add_const (x : ℤ → ℝ) (c : ℝ) (i : ℤ) :
    principalDrift (fun j => x j + c) i = principalDrift x i := by
  simp only [principalDrift, principalDriftPartial_add_const]

/-- Translation of every particle at the same deterministic velocity. -/
def linearTranslateParticles {Ω : Type*} (v : ℝ) (X : Particles Ω) : Particles Ω :=
  fun i t ω => X i t ω + v * (t : ℝ)

@[simp] theorem linearTranslateParticles_zero {Ω : Type*} (X : Particles Ω) :
    linearTranslateParticles 0 X = X := by
  funext i t ω
  simp only [linearTranslateParticles, zero_mul, add_zero]

@[simp] theorem linearTranslateParticles_add {Ω : Type*} (v w : ℝ) (X : Particles Ω) :
    linearTranslateParticles v (linearTranslateParticles w X) =
      linearTranslateParticles (v + w) X := by
  funext i t ω
  simp only [linearTranslateParticles]
  ring

/-- Deterministic common translations preserve the strong measurability predicate. -/
theorem StrongFor.linearTranslate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B X : Particles Ω} (h : StrongFor P B X) (v : ℝ) :
    StrongFor P B (linearTranslateParticles v X) := by
  intro i t
  exact (h i t).add_const _

/-- Adding velocity `β δ / 2` changes the discrepancy parameter from `γ` to `γ - δ`. -/
theorem RegularDysonSolution.linearTranslate {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration Time m} {B X : Particles Ω}
    {β κ ρ p γ : ℝ} {x : ℤ → ℝ}
    (h : RegularDysonSolution P F B β κ ρ p γ x X) (δ : ℝ) :
    RegularDysonSolution P F B β κ ρ p (γ - δ) x
      (linearTranslateParticles (β / 2 * δ) X) := by
  obtain ⟨hadapt, hAE⟩ := h
  refine ⟨?_, ?_⟩
  · intro i t
    exact (hadapt i t).add measurable_const
  · filter_upwards [hAE] with ω hω
    obtain ⟨hcont, hreg, hpv, heq⟩ := hω
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      exact (hcont i).add (continuous_const.mul NNReal.continuous_coe)
    · simpa only [linearTranslateParticles, RegularGapPath, realGaps_add_const] using hreg
    · intro t i
      simpa only [linearTranslateParticles, principalDriftPartial_add_const,
        principalDrift_add_const] using hpv t i
    · intro i t
      obtain ⟨hint, hsol⟩ := heq i t
      have hfun :
          (fun s : ℝ => principalDrift
            (fun j => linearTranslateParticles (β / 2 * δ) X j (Real.toNNReal s) ω) i - (γ - δ)) =
          (fun s : ℝ => (principalDrift (fun j => X j (Real.toNNReal s) ω) i - γ) + δ) := by
        funext s
        simp only [linearTranslateParticles, principalDrift_add_const]
        ring
      refine ⟨?_, ?_⟩
      · rw [hfun]
        exact hint.add intervalIntegrable_const
      · change X i t ω + (β / 2 * δ) * (t : ℝ) = _
        rw [hfun, intervalIntegral.integral_add hint intervalIntegrable_const,
          intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul]
        rw [hsol]
        ring

/-- Removing the deterministic translation turns a discrepancy solution into an unshifted one. -/
theorem RegularDysonSolution.to_unshifted {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration Time m} {B X : Particles Ω}
    {β κ ρ p γ : ℝ} {x : ℤ → ℝ}
    (h : RegularDysonSolution P F B β κ ρ p γ x X) :
    RegularDysonSolution P F B β κ ρ p 0 x
      (linearTranslateParticles (β / 2 * γ) X) := by
  simpa only [sub_self] using h.linearTranslate γ

/-- Unshifted solutions give discrepancy solutions by the translation in Theorem B. -/
theorem RegularDysonSolution.from_unshifted {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration Time m} {B Y : Particles Ω}
    {β κ ρ p : ℝ} {x : ℤ → ℝ}
    (h : RegularDysonSolution P F B β κ ρ p 0 x Y) (γ : ℝ) :
    RegularDysonSolution P F B β κ ρ p γ x
      (linearTranslateParticles (-(β / 2 * γ)) Y) := by
  simpa only [zero_sub, neg_neg, mul_neg] using h.linearTranslate (-γ)

/-- Pathwise uniqueness transfers from the unshifted equation to every discrepancy parameter. -/
theorem regularDyson_shifted_unique_of_unshifted_unique {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration Time m} {B : Particles Ω}
    {β κ ρ p : ℝ} {x : ℤ → ℝ}
    (hu : ∀ Y Z : Particles Ω,
      RegularDysonSolution P F B β κ ρ p 0 x Y →
      RegularDysonSolution P F B β κ ρ p 0 x Z →
      ∀ᵐ ω ∂P, ∀ i t, Y i t ω = Z i t ω)
    (γ : ℝ) {X Y : Particles Ω}
    (hX : RegularDysonSolution P F B β κ ρ p γ x X)
    (hY : RegularDysonSolution P F B β κ ρ p γ x Y) :
    ∀ᵐ ω ∂P, ∀ i t, X i t ω = Y i t ω := by
  filter_upwards [hu _ _ hX.to_unshifted hY.to_unshifted] with ω hω
  intro i t
  have heq := hω i t
  exact add_right_cancel heq

/-- Gap control bounds the error of an increment between any two labels. -/
theorem GapControls.increment_deviation {κ ρ p D M : ℝ} {x : ℤ → ℝ}
    (hc : GapControls κ ρ p (realGaps x) D M) (hx : ∀ i, 0 < realGaps x i)
    (hD : 0 ≤ D) (i j : ℤ) :
    |x j - x i - ρ * ((j : ℝ) - (i : ℝ))| ≤
      D * (|(j : ℝ)| ^ (1 - κ) + |(i : ℝ)| ^ (1 - κ)) := by
  have herr (k : ℤ) : |x k - x 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ) := by
    by_cases hk : k = 0
    · subst k
      simp only [Int.cast_zero, mul_zero, sub_self, abs_zero]
      positivity
    · exact hc.particle_deviation hx hk
  calc
    _ = |(x j - x 0 - ρ * (j : ℝ)) - (x i - x 0 - ρ * (i : ℝ))| := by congr 1; ring
    _ ≤ |x j - x 0 - ρ * (j : ℝ)| + |x i - x 0 - ρ * (i : ℝ)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (x j - x 0 - ρ * (j : ℝ)) (-(x i - x 0 - ρ * (i : ℝ)))
    _ ≤ _ := by linarith [herr i, herr j]

/-- The principal partial sum pairs the two labels at every positive distance from its centre. -/
theorem principalDriftPartial_eq_sum_pairs (x : ℤ → ℝ) (i : ℤ) (K : ℕ) :
    principalDriftPartial x i K = ∑ n ∈ Finset.range K,
      ((x i - x (i + ((n + 1 : ℕ) : ℤ)))⁻¹ +
       (x i - x (i - ((n + 1 : ℕ) : ℤ)))⁻¹) := by
  have heq : principalDriftPartial x i K =
      labelReciprocal 0 (fun j => x i - x (i + j)) K := by
    rw [principalDriftPartial_eq_sum]
    simp only [labelReciprocal, zero_cutoff_reciprocal]
    symm
    apply Finset.sum_bij (fun j _ => i + j)
    · intro j hj
      simp only [labelBlock, Finset.mem_Icc] at hj
      simp only [Finset.mem_Icc]
      omega
    · intro j hj k hk heq
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨j - i, ?_, by ring⟩
      simp only [labelBlock, Finset.mem_Icc]
      omega
    · intro j hj
      rfl
  rw [heq, labelReciprocal_eq_sum_pairs]
  simp only [add_zero, sub_self, zero_cutoff_reciprocal, inv_zero, ite_self, zero_add, sub_eq_add_neg]

/-- A summable majorant for the quantitative paired-tail estimates. -/
theorem summable_paired_majorant {κ : ℝ} (hκ : 0 < κ) (A C ρ : ℝ) :
    Summable (fun n : ℕ => 8 * (A + C * (n : ℝ) ^ (1 - κ)) / (ρ * (n : ℝ)) ^ 2) := by
  by_cases hρ : ρ = 0
  · simp [hρ]
  have hs₁ : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hs₂ : Summable (fun n : ℕ => (n : ℝ) ^ (-1 - κ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hs := ((hs₁.mul_left A).add (hs₂.mul_left C)).mul_left (8 / ρ ^ 2)
  apply hs.congr_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr₁ : (n : ℝ) ^ (1 - κ) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-1 - κ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_sub hn']
    congr 1
    norm_num
    ring
  have hr₂ : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hn'.le, Real.rpow_ofNat]
  rw [hr₂, ← hr₁]
  field_simp

/-- Uniform gap controls give a single summable bound for all centred principal pairs. -/
theorem eventually_uniform_principal_pair_bound {α : Type*} {s : Set α}
    {x : α → ℤ → ℝ} {κ ρ p D M : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hx : ∀ t ∈ s, ∀ i, 0 < realGaps (x t) i)
    (hc : ∀ t ∈ s, GapControls κ ρ p (realGaps (x t)) D M) (i : ℤ) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ s,
      |(x t i - x t (i + (n : ℤ)))⁻¹ + (x t i - x t (i - (n : ℤ)))⁻¹| ≤
        8 * (D * |(i : ℝ)| ^ (1 - κ) +
          (D * (2 : ℝ) ^ (1 - κ)) * (n : ℝ) ^ (1 - κ)) / (ρ * (n : ℝ)) ^ 2 := by
  let A := D * |(i : ℝ)| ^ (1 - κ)
  let C := D * (2 : ℝ) ^ (1 - κ)
  have ht := (particle_error_div_tendsto_zero hκ A C).eventually_le_const (half_pos hρ)
  have hnabs := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |(i : ℝ)|
  filter_upwards [ht, hnabs, eventually_gt_atTop (0 : ℕ)] with n hn hi hn0 t ht
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have habsplus : |((i + (n : ℤ) : ℤ) : ℝ)| ≤ 2 * (n : ℝ) := by
    push_cast
    calc
      _ ≤ |(i : ℝ)| + |(n : ℝ)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_pos hn']; linarith
  have habsminus : |((i - (n : ℤ) : ℤ) : ℝ)| ≤ 2 * (n : ℝ) := by
    push_cast
    calc
      _ ≤ |(i : ℝ)| + |(n : ℝ)| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (i : ℝ) (-(n : ℝ))
      _ ≤ _ := by rw [abs_of_pos hn']; linarith
  have herr (j : ℤ) (hj : |(j : ℝ)| ≤ 2 * (n : ℝ)) :
      |x t j - x t i - ρ * ((j : ℝ) - (i : ℝ))| ≤ A + C * (n : ℝ) ^ (1 - κ) := by
    have hpow : |(j : ℝ)| ^ (1 - κ) ≤
        (2 : ℝ) ^ (1 - κ) * (n : ℝ) ^ (1 - κ) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn'.le]
      exact Real.rpow_le_rpow (abs_nonneg _) hj (sub_nonneg.mpr hκ₁.le)
    calc
      _ ≤ D * (|(j : ℝ)| ^ (1 - κ) + |(i : ℝ)| ^ (1 - κ)) :=
        (hc t ht).increment_deviation (hx t ht) hD i j
      _ ≤ D * ((2 : ℝ) ^ (1 - κ) * (n : ℝ) ^ (1 - κ) + |(i : ℝ)| ^ (1 - κ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hD
      _ = _ := by dsimp only [A, C]; ring
  have hu : |(x t (i + (n : ℤ)) - x t i) - ρ * (n : ℝ)| ≤ A + C * (n : ℝ) ^ (1 - κ) := by
    simpa only [Int.cast_add, Int.cast_natCast, add_sub_cancel_left] using
      herr (i + (n : ℤ)) habsplus
  have hv : |(x t (i - (n : ℤ)) - x t i) + ρ * (n : ℝ)| ≤ A + C * (n : ℝ) ^ (1 - κ) := by
    have hv' := herr (i - (n : ℤ)) habsminus
    simp only [Int.cast_sub, Int.cast_natCast] at hv'
    convert hv' using 1
    congr 1
    ring
  have he : A + C * (n : ℝ) ^ (1 - κ) ≤ (ρ * (n : ℝ)) / 2 := by
    have := (div_le_iff₀ hn').mp hn
    linarith
  have hp := abs_paired_reciprocal_le (mul_pos hρ hn') hu hv he
  have hid : (x t i - x t (i + (n : ℤ)))⁻¹ + (x t i - x t (i - (n : ℤ)))⁻¹ =
      -((x t (i + (n : ℤ)) - x t i)⁻¹ + (x t (i - (n : ℤ)) - x t i)⁻¹) := by
    rw [show x t i - x t (i + (n : ℤ)) = -(x t (i + (n : ℤ)) - x t i) by ring,
      show x t i - x t (i - (n : ℤ)) = -(x t (i - (n : ℤ)) - x t i) by ring,
      inv_neg, inv_neg]
    ring
  rw [hid, abs_neg]
  exact hp

/-- Principal drift convergence is uniform for any family with shared gap controls. -/
theorem principalDriftPartial_tendstoUniformlyOn_of_gapControls {α : Type*} {s : Set α}
    {x : α → ℤ → ℝ} {κ ρ p D M : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hx : ∀ t ∈ s, ∀ i, 0 < realGaps (x t) i)
    (hc : ∀ t ∈ s, GapControls κ ρ p (realGaps (x t)) D M) (i : ℤ) :
    TendstoUniformlyOn (fun K t => principalDriftPartial (x t) i K)
      (fun t => principalDrift (x t) i) atTop s := by
  let f : ℕ → α → ℝ := fun n t =>
    (x t i - x t (i + ((n + 1 : ℕ) : ℤ)))⁻¹ +
    (x t i - x t (i - ((n + 1 : ℕ) : ℤ)))⁻¹
  let A := D * |(i : ℝ)| ^ (1 - κ)
  let C := D * (2 : ℝ) ^ (1 - κ)
  let u : ℕ → ℝ := fun n =>
    8 * (A + C * ((n + 1 : ℕ) : ℝ) ^ (1 - κ)) / (ρ * ((n + 1 : ℕ) : ℝ)) ^ 2
  have hu : Summable u := (summable_nat_add_iff 1).mpr (summable_paired_majorant hκ A C ρ)
  have hb := eventually_uniform_principal_pair_bound hκ hκ₁ hρ hD hx hc i
  have hfu : ∀ᶠ n in atTop, ∀ t ∈ s, ‖f n t‖ ≤ u n := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hb] with n hn t ht
    simpa only [Real.norm_eq_abs] using hn t ht
  have ht := tendstoUniformlyOn_tsum_nat_eventually hu hfu
  have ht' : TendstoUniformlyOn (fun K t => principalDriftPartial (x t) i K)
      (fun t => ∑' n, f n t) atTop s := by
    apply ht.congr
    apply Eventually.of_forall
    intro K t ht
    exact (principalDriftPartial_eq_sum_pairs (x t) i K).symm
  apply ht'.congr_right
  intro t ht
  have hreg : RegularGaps κ ρ p (realGaps (x t)) := ⟨hx t ht, D, M, hc t ht⟩
  exact tendsto_nhds_unique (ht'.tendsto_at ht) (hreg.principalDriftPartial_tendsto hκ hρ i)

/-- Uniform-on-compact-time principal convergence for the regular-gap paths. -/
theorem RegularGapPath.principalDriftPartial_tendstoUniformlyOn_Iic
    {κ ρ p : ℝ} {x : Time → ℤ → ℝ} (h : RegularGapPath κ ρ p x)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ) (T : Time) (i : ℤ) :
    TendstoUniformlyOn (fun K t => principalDriftPartial (x t) i K)
      (fun t => principalDrift (x t) i) atTop (Set.Iic T) := by
  obtain ⟨D, M, hc⟩ := h.2.2 T
  have hD : 0 ≤ D := by
    have h₁ := (hc 0 (by positivity) 1 (by norm_num)).1
    exact le_trans (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)) h₁
  exact principalDriftPartial_tendstoUniformlyOn_of_gapControls hκ hκ₁ hρ hD
    (fun t ht i => h.1 t i) hc i

/-- The principal drift is the locally uniform limit along every regular gap path. -/
theorem RegularGapPath.principalDriftPartial_tendstoLocallyUniformly
    {κ ρ p : ℝ} {x : Time → ℤ → ℝ} (h : RegularGapPath κ ρ p x)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ) (i : ℤ) :
    TendstoLocallyUniformly (fun K t => principalDriftPartial (x t) i K)
      (fun t => principalDrift (x t) i) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨T, hT⟩ := hK.bddAbove
  exact (h.principalDriftPartial_tendstoUniformlyOn_Iic hκ hκ₁ hρ T i).mono hT

/-- Exact equivalence between the discrepancy equation and its deterministically translated
unshifted equation. -/
theorem regularDysonSolution_iff_unshifted {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration Time m} {B X : Particles Ω}
    {β κ ρ p γ : ℝ} {x : ℤ → ℝ} :
    RegularDysonSolution P F B β κ ρ p γ x X ↔
      RegularDysonSolution P F B β κ ρ p 0 x
        (linearTranslateParticles (β / 2 * γ) X) := by
  constructor
  · exact RegularDysonSolution.to_unshifted
  · intro h
    simpa only [linearTranslateParticles_add, neg_add_cancel, linearTranslateParticles_zero] using
      h.from_unshifted γ

end
end InfiniteDyson
