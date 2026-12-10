module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Conditional increment identities for the intrinsic bracket formulation.
The finite-grid identities use square integrability and the compensated
product martingale, with no Brownian driver as an input. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory

namespace ExactSolIPS

variable {Ω ι : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ι mΩ}
  {M N A : ι → Ω → ℝ} {s t : ι}

omit [IsFiniteMeasure μ] in
/-- A martingale increment has zero conditional mean at its left endpoint. -/
theorem martingaleIncrement_condExp_zero (hM : Martingale M F μ) (hst : s ≤ t) :
    μ[M t - M s | F s] =ᵐ[μ] 0 := by
  refine (condExp_sub (hM.integrable t) (hM.integrable s) _).trans ?_
  filter_upwards [hM.condExp_ae_eq hst, hM.condExp_ae_eq (le_refl s)] with ω ht hs
  simp only [Pi.sub_apply, ht, hs, sub_self, Pi.zero_apply]

omit [IsFiniteMeasure μ] in
/-- A compensated product martingale gives the conditional covariance of
the increments, measured against the increment of its compensator. -/
theorem martingaleIncrement_product_condExp_of_compensated
    (hM : Martingale M F μ) (hN : Martingale N F μ)
    (hM₂ : ∀ u, MemLp (M u) 2 μ) (hN₂ : ∀ u, MemLp (N u) 2 μ)
    (hA : Martingale (fun u => M u * N u - A u) F μ) (hst : s ≤ t) :
    μ[(M t - M s) * (N t - N s) | F s] =ᵐ[μ] μ[A t - A s | F s] := by
  let D := M t - M s
  let E := N t - N s
  let B := fun u => M u * N u - A u
  have hD₂ : MemLp D 2 μ := (hM₂ t).sub (hM₂ s)
  have hE₂ : MemLp E 2 μ := (hN₂ t).sub (hN₂ s)
  have hDE : Integrable (D * E) μ := hD₂.integrable_mul hE₂
  have hME : Integrable (M s * E) μ := (hM₂ s).integrable_mul hE₂
  have hND : Integrable (N s * D) μ := (hN₂ s).integrable_mul hD₂
  have hClock (u : ι) : Integrable (A u) μ := by
    have he : A u = M u * N u - B u := by
      funext ω
      change A u ω = M u ω * N u ω - (M u ω * N u ω - A u ω)
      ring
    rw [he]
    exact ((hM₂ u).integrable_mul (hN₂ u)).sub (hA.integrable u)
  have hAinc : Integrable (A t - A s) μ := (hClock t).sub (hClock s)
  have he : D * E = ((A t - A s) + (B t - B s)) - M s * E - N s * D := by
    funext ω
    change (M t ω-M s ω)*(N t ω-N s ω) =
      (A t ω-A s ω + ((M t ω*N t ω-A t ω)-(M s ω*N s ω-A s ω))) -
        M s ω*(N t ω-N s ω) - N s ω*(M t ω-M s ω)
    ring
  have hbInt : Integrable (B t - B s) μ := (hA.integrable t).sub (hA.integrable s)
  have hp₁ := condExp_sub ((hAinc.add hbInt).sub hME) hND (F s)
  have hp₂ := condExp_sub (hAinc.add hbInt) hME (F s)
  have hp₃ := condExp_add hAinc hbInt (F s)
  have hZeroME : μ[M s * E | F s] =ᵐ[μ] 0 :=
    (condExp_mul_of_stronglyMeasurable_left (hM.stronglyMeasurable s) hME
      ((hN.integrable t).sub (hN.integrable s))).trans (by
        filter_upwards [martingaleIncrement_condExp_zero hN hst] with ω hω
        simp only [Pi.mul_apply, show (μ[E | F s]) ω = 0 from hω, mul_zero, Pi.zero_apply])
  have hZeroND : μ[N s * D | F s] =ᵐ[μ] 0 :=
    (condExp_mul_of_stronglyMeasurable_left (hN.stronglyMeasurable s) hND
      ((hM.integrable t).sub (hM.integrable s))).trans (by
        filter_upwards [martingaleIncrement_condExp_zero hM hst] with ω hω
        simp only [Pi.mul_apply, show (μ[D | F s]) ω = 0 from hω, mul_zero, Pi.zero_apply])
  change μ[D * E | F s] =ᵐ[μ] _
  rw [he]
  filter_upwards [hp₁, hp₂, hp₃, hZeroME, hZeroND, martingaleIncrement_condExp_zero hA hst] with
    ω h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, h₁, h₂, h₃, h₄, h₅,
    show (μ[B t - B s | F s]) ω = 0 from h₆, add_zero, sub_zero]


/-- Earlier square-integrable observations are orthogonal to square-integrable
increments with zero conditional mean. -/
theorem integral_mul_eq_zero_of_condExp_zero
    {Z D : Ω → ℝ}
    (hZ : StronglyMeasurable[F s] Z) (hZ₂ : MemLp Z 2 μ) (hD₂ : MemLp D 2 μ)
    (hD : μ[D | F s] =ᵐ[μ] 0) :
    ∫ ω, Z ω * D ω ∂μ = 0 := by
  have hZD : Integrable (Z * D) μ := hZ₂.integrable_mul hD₂
  have hDi : Integrable D μ := hD₂.integrable (by norm_num)
  have hPull := condExp_mul_of_stronglyMeasurable_left hZ hZD hDi
  calc
    (∫ ω, Z ω * D ω ∂μ) = ∫ ω, μ[Z * D | F s] ω ∂μ :=
      (integral_condExp (F.le s)).symm
    _ = ∫ ω, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hPull, hD] with ω hω hΔ
      simp only [hω, Pi.mul_apply, Pi.zero_apply] at hΔ ⊢
      rw [hΔ, mul_zero]
    _ = 0 := integral_zero _ _

omit [IsFiniteMeasure μ] in
/-- Multiplication by a bounded earlier observation preserves the zero
conditional mean of an increment. -/
theorem bounded_predictable_mul_condExp_zero {Z D : Ω → ℝ} {K : ℝ}
    (hZ : StronglyMeasurable[F s] Z) (hBound : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ K)
    (hDi : Integrable D μ) (hD : μ[D | F s] =ᵐ[μ] 0) :
    μ[Z * D | F s] =ᵐ[μ] 0 := by
  have hZD : Integrable (Z * D) μ :=
    hDi.bdd_mul (hZ.mono (F.le s)).aestronglyMeasurable hBound
  refine (condExp_mul_of_stronglyMeasurable_left hZ hZD hDi).trans ?_
  filter_upwards [hD] with ω hω
  simp only [Pi.mul_apply, hω, Pi.zero_apply, mul_zero]

/-- Weighted conditional covariance can be integrated with any bounded earlier
observation without replacing the compensator by a deterministic clock. -/
theorem integral_weighted_martingaleIncrement_covariance
    (hM : Martingale M F μ) (hN : Martingale N F μ)
    (hM₂ : ∀ u, MemLp (M u) 2 μ) (hN₂ : ∀ u, MemLp (N u) 2 μ)
    (hA : Martingale (fun u => M u * N u - A u) F μ) (hst : s ≤ t)
    {Z : Ω → ℝ} {K : ℝ} (hZ : StronglyMeasurable[F s] Z)
    (hBound : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ K) :
    (∫ ω, Z ω * ((M t ω - M s ω) * (N t ω - N s ω)) ∂μ) =
      ∫ ω, Z ω * (A t ω - A s ω) ∂μ := by
  let D := (M t - M s) * (N t - N s)
  let E := A t - A s
  have hDi : Integrable D μ :=
    ((hM₂ t).sub (hM₂ s)).integrable_mul ((hN₂ t).sub (hN₂ s))
  have hClock (u : ι) : Integrable (A u) μ := by
    convert ((hM₂ u).integrable_mul (hN₂ u)).sub (hA.integrable u) using 1
    funext ω
    simp
  have hEi : Integrable E μ := (hClock t).sub (hClock s)
  have hZm : AEStronglyMeasurable Z μ := (hZ.mono (F.le s)).aestronglyMeasurable
  have hZD : Integrable (Z * D) μ := hDi.bdd_mul hZm hBound
  have hZE : Integrable (Z * E) μ := hEi.bdd_mul hZm hBound
  have hc := martingaleIncrement_product_condExp_of_compensated hM hN hM₂ hN₂ hA hst
  change (∫ ω, (Z * D) ω ∂μ) = ∫ ω, (Z * E) ω ∂μ
  rw [← integral_condExp (F.le s) (f := Z * D), ← integral_condExp (F.le s) (f := Z * E)]
  apply integral_congr_ae
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hZ hZD hDi,
    condExp_mul_of_stronglyMeasurable_left hZ hZE hEi, hc] with ω h₁ h₂ h₃
  simp only [h₁, h₂, Pi.mul_apply]
  exact congrArg (Z ω * ·) h₃

/-- Orthogonality makes the square integral of a finite martingale-difference
sum exactly the sum of the individual square integrals. -/
theorem integral_sq_sum_martingaleDifferences
    {G : Filtration ℕ mΩ} (D : ℕ → Ω → ℝ)
    (hAdapt : ∀ j, StronglyMeasurable[G (j+1)] (D j))
    (h₂ : ∀ j, MemLp (D j) 2 μ) (hZero : ∀ j, μ[D j | G j] =ᵐ[μ] 0)
    (n : ℕ) :
    (∫ ω, (∑ j ∈ Finset.range n, D j ω)^2 ∂μ) =
      ∑ j ∈ Finset.range n, ∫ ω, (D j ω)^2 ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let S := fun ω => ∑ j ∈ Finset.range n, D j ω
    have hS : StronglyMeasurable[G n] S := by
      have hm : StronglyMeasurable[G n] (∑ j ∈ Finset.range n, D j) :=
        Finset.stronglyMeasurable_sum _ (fun j hj => (hAdapt j).mono
          (G.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))))
      convert hm using 1
      funext ω
      simp only [S, Finset.sum_apply]
    have hS₂ : MemLp S 2 μ := memLp_finsetSum _ (fun j _ => h₂ j)
    have hCross := integral_mul_eq_zero_of_condExp_zero hS hS₂ (h₂ n) (hZero n)
    have hSS : Integrable (fun ω => (S ω)^2) μ := by
      have hi : Integrable (fun ω => S ω * S ω) μ := hS₂.integrable_mul hS₂
      simpa only [pow_two] using hi
    have hDD : Integrable (fun ω => (D n ω)^2) μ := by
      have hi : Integrable (fun ω => D n ω * D n ω) μ := (h₂ n).integrable_mul (h₂ n)
      simpa only [pow_two] using hi
    have hSD : Integrable (fun ω => 2 * (S ω * D n ω)) μ :=
      (hS₂.integrable_mul (h₂ n)).const_mul 2
    simp only [Finset.sum_range_succ]
    change (∫ ω, (S ω + D n ω)^2 ∂μ) = _
    have he : (fun ω => (S ω + D n ω)^2) =
        fun ω => (S ω)^2 + 2 * (S ω * D n ω) + (D n ω)^2 := by
      funext ω
      ring
    rw [he]
    have hSplit : (∫ ω, (S ω)^2 + 2 * (S ω * D n ω) + (D n ω)^2 ∂μ) =
        (∫ ω, (S ω)^2 + 2 * (S ω * D n ω) ∂μ) + (∫ ω, (D n ω)^2 ∂μ) :=
      integral_add (hSS.add hSD) hDD
    have hSplit' : (∫ ω, (S ω)^2 + 2 * (S ω * D n ω) ∂μ) =
        (∫ ω, (S ω)^2 ∂μ) + (∫ ω, 2 * (S ω * D n ω) ∂μ) :=
      integral_add hSS hSD
    rw [hSplit, hSplit', integral_const_mul, hCross, mul_zero, add_zero]
    exact congrArg (· + _) ih


/-- The filtration seen on a chronological grid. -/
def intrinsicGridFiltration (F : Filtration ι mΩ) (time : ℕ → ι) (ht : Monotone time) :
    Filtration ℕ mΩ := ⟨fun j => F (time j), fun _ _ hij => F.mono (ht hij), fun j => F.le (time j)⟩

omit [IsFiniteMeasure μ] in
theorem memLp_two_mul_of_bound
    {W D : Ω → ℝ} (hW : AEStronglyMeasurable W μ) (hD : MemLp D 2 μ)
    (K : ℝ) (hBound : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ K) : MemLp (W * D) 2 μ := by
  apply (hD.const_mul K).of_le (hW.mul hD.aestronglyMeasurable)
  filter_upwards [hBound] with ω hω
  simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hω.trans (le_abs_self K)) (abs_nonneg _)

/-- The scalar intrinsic Itô isometry on a finite deterministic grid, for
bounded predictable weights and the actual compensated square martingale. -/
theorem integral_sq_predictable_martingale_grid
    (hM : Martingale M F μ) (hM₂ : ∀ u, MemLp (M u) 2 μ)
    (hA : Martingale (fun u => M u * M u - A u) F μ)
    (time : ℕ → ι) (ht : Monotone time)
    (W : ℕ → Ω → ℝ) (hW : ∀ j, StronglyMeasurable[F (time j)] (W j))
    (K : ℝ) (hBound : ∀ j, ∀ᵐ ω ∂μ, ‖W j ω‖ ≤ K) (n : ℕ) :
    (∫ ω, (∑ j ∈ Finset.range n, W j ω * (M (time (j+1)) ω - M (time j) ω))^2 ∂μ) =
      ∑ j ∈ Finset.range n, ∫ ω, (W j ω)^2 * (A (time (j+1)) ω - A (time j) ω) ∂μ := by
  let G := intrinsicGridFiltration F time ht
  let D (j : ℕ) := M (time (j+1)) - M (time j)
  let B (j : ℕ) := W j * D j
  have hD₂ (j : ℕ) : MemLp (D j) 2 μ := (hM₂ _).sub (hM₂ _)
  have hB₂ (j : ℕ) : MemLp (B j) 2 μ :=
    memLp_two_mul_of_bound ((hW j).mono (F.le (time j))).aestronglyMeasurable (hD₂ j) K (hBound j)
  have hBa (j : ℕ) : StronglyMeasurable[G (j+1)] (B j) :=
    ((hW j).mono (F.mono (ht (Nat.le_succ _)))).mul
      ((hM.stronglyMeasurable _).sub (hM.stronglyMeasurable (time j) |>.mono (F.mono (ht (Nat.le_succ _)))))
  have hZero (j : ℕ) : μ[B j | G j] =ᵐ[μ] 0 :=
    bounded_predictable_mul_condExp_zero (hW j) (hBound j)
      ((hM.integrable _).sub (hM.integrable _))
      (martingaleIncrement_condExp_zero hM (ht (Nat.le_succ _)))
  change (∫ ω, (∑ j ∈ Finset.range n, B j ω)^2 ∂μ) = _
  rw [integral_sq_sum_martingaleDifferences B hBa hB₂ hZero]
  apply Finset.sum_congr rfl
  intro j _
  have hb : ∀ᵐ ω ∂μ, ‖W j ω * W j ω‖ ≤ K*K := by
    filter_upwards [hBound j] with ω hω
    rw [norm_mul]
    exact mul_le_mul hω hω (norm_nonneg _) ((norm_nonneg _).trans hω)
  have he := integral_weighted_martingaleIncrement_covariance hM hM hM₂ hM₂ hA
    (ht (Nat.le_succ j)) ((hW j).mul (hW j)) hb
  have hPoint (ω : Ω) : (B j ω)^2 =
      ((W j * W j) ω) * ((M (time (j+1)) ω-M (time j) ω)*(M (time (j+1)) ω-M (time j) ω)) := by
    change (W j ω * (M (time (j+1)) ω-M (time j) ω))^2 = _
    simp only [Pi.mul_apply]
    ring
  simp_rw [hPoint, he, Pi.mul_apply, pow_two]

#print axioms integral_sq_predictable_martingale_grid
#print axioms martingaleIncrement_product_condExp_of_compensated
#print axioms integral_weighted_martingaleIncrement_covariance
#print axioms integral_sq_sum_martingaleDifferences

end ExactSolIPS
