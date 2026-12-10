module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! The joint density of a finite scalar Euler trajectory is the product
of the Gaussian step densities evaluated at its successive states. -/

@[expose] public section
noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The states after each step, starting at `x` and using additive
increments `e`. The initial state is specified separately. -/
def eulerGaussianSkeleton (β : ℝ → ℝ) :
    (n : ℕ) → ℝ → (Fin n → ℝ≥0) → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, _, _, _ => 0
  | n + 1, x, v, e =>
    let y := e 0 + (x + β x * (v 0 : ℝ))
    Fin.cons y (eulerGaussianSkeleton β n y (v ∘ Fin.succ) (e ∘ Fin.succ))

/-- Reading the initial state and then the skeleton states gives the Euler
increment equation at every sampled step. -/
theorem eulerGaussianSkeleton_step (β : ℝ → ℝ) (N : ℕ) (x : ℝ)
    (v : Fin N → ℝ≥0) (e : Fin N → ℝ) (i : Fin N) :
    let q : Fin (N + 1) → ℝ := Fin.cons x (eulerGaussianSkeleton β N x v e)
    q i.succ - q i.castSucc = e i + (v i : ℝ) * β (q i.castSucc) := by
  induction N generalizing x with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, eulerGaussianSkeleton]
      ring
    · have h := ih (e 0 + (x + β x * (v 0 : ℝ))) (v ∘ Fin.succ) (e ∘ Fin.succ) j
      simpa only [eulerGaussianSkeleton, Fin.cons_succ, Fin.castSucc_succ, Function.comp_def] using h

/-- The literal product of the transition densities along a proposed
trajectory with initial state `x`. -/
def eulerGaussianSkeletonDensity (β : ℝ → ℝ) :
    (n : ℕ) → ℝ → (Fin n → ℝ≥0) → (Fin n → ℝ) → ℝ≥0∞
  | 0, _, _, _ => 1
  | n + 1, x, v, y =>
    gaussianPDF (x + β x * (v 0 : ℝ)) (v 0) (y 0) *
      eulerGaussianSkeletonDensity β n (y 0) (v ∘ Fin.succ) (y ∘ Fin.succ)

/-- Reading a trajectory from a natural-indexed sequence gives the usual
product over the finite set of step indices. -/
theorem eulerGaussianSkeletonDensity_eq_prod_range (β : ℝ → ℝ) (q : ℕ → ℝ)
    (v : ℕ → ℝ≥0) (N : ℕ) :
    eulerGaussianSkeletonDensity β N (q 0) (fun i => v i.val) (fun i => q (i.val + 1)) =
      ∏ i ∈ Finset.range N, gaussianPDF (q i + β (q i) * (v i : ℝ)) (v i) (q (i + 1)) := by
  induction N generalizing q v with
  | zero => simp [eulerGaussianSkeletonDensity]
  | succ N ih =>
    simp only [eulerGaussianSkeletonDensity, Fin.val_zero, zero_add, comp_def, Fin.val_succ]
    rw [ih (fun i => q (i + 1)) (fun i => v (i + 1)), Finset.prod_range_succ']
    ac_rfl

/-- Adding the first coordinate to a finite sequence is jointly measurable. -/
theorem measurable_fin_cons {A E : Type*} [MeasurableSpace A] [MeasurableSpace E] {n : ℕ}
    {f : A → E} {g : A → Fin n → E} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => (Fin.cons (f a) (g a) : Fin (n + 1) → E)) := by
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using hf
  · simpa only [Fin.cons_succ, Function.comp_def] using (measurable_pi_apply j).comp hg

theorem measurable_eulerGaussianSkeleton {β : ℝ → ℝ} (hβ : Measurable β) (n : ℕ)
    (v : Fin n → ℝ≥0) : Measurable (fun p : ℝ × (Fin n → ℝ) => eulerGaussianSkeleton β n p.1 v p.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hFirst : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) => p.2 0 + (p.1 + β p.1 * (v 0 : ℝ))) :=
      ((measurable_pi_apply 0).comp measurable_snd).add
        (measurable_fst.add ((hβ.comp measurable_fst).mul measurable_const))
    have hTail : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) => p.2 ∘ Fin.succ) :=
      Measurable.of_eval fun j => (measurable_pi_apply j.succ).comp measurable_snd
    exact measurable_fin_cons hFirst ((ih _).comp (hFirst.prodMk hTail))

theorem measurable_eulerGaussianSkeletonDensity {β : ℝ → ℝ} (hβ : Measurable β) (n : ℕ)
    (v : Fin n → ℝ≥0) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => eulerGaussianSkeletonDensity β n p.1 v p.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hMean : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) => p.1 + β p.1 * (v 0 : ℝ)) :=
      measurable_fst.add ((hβ.comp measurable_fst).mul measurable_const)
    have hFirst : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) => p.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have hTail : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) => p.2 ∘ Fin.succ) :=
      Measurable.of_eval fun j => (measurable_pi_apply j.succ).comp measurable_snd
    exact (measurable_uncurry_gaussianPDF.comp (hMean.prodMk (measurable_const.prodMk hFirst))).mul
      ((ih _).comp (hFirst.prodMk hTail))

/-- Split the finite product integral into its first coordinate and tail. -/
theorem lintegral_fin_cons {A : Type*} [MeasurableSpace A] {n : ℕ} (μ : Fin (n + 1) → Measure A)
    [∀ i, SigmaFinite (μ i)] {G : (Fin (n + 1) → A) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G y ∂Measure.pi μ =
      ∫⁻ a, ∫⁻ z, G (Fin.cons a z) ∂Measure.pi (fun j : Fin n => μ j.succ) ∂μ 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => A) 0
  have hPres := MeasurePreserving.symm e (measurePreserving_piFinSuccAbove μ 0)
  have he (a : A) (z : Fin n → A) : e.symm (a, z) = Fin.cons a z := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hF : Measurable (fun p : A × (Fin n → A) => G (e.symm p)) := hG.comp e.symm.measurable
  have hProd := hPres.lintegral_comp hG
  rw [lintegral_prod _ hF.aemeasurable] at hProd
  simpa only [he, Fin.zero_succAbove] using hProd.symm

/-- Independent Gaussian Euler increments yield the actual finite joint
trajectory density. The identity holds for every nonnegative measurable
test on the successive states. -/
theorem lintegral_eulerGaussianSkeleton_eq_density {β : ℝ → ℝ} (hβ : Measurable β)
    (n : ℕ) (x : ℝ) (v : Fin n → ℝ≥0) (hv : ∀ i, v i ≠ 0)
    (G : (Fin n → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ e, G (eulerGaussianSkeleton β n x v e) ∂Measure.pi (fun i => gaussianReal 0 (v i)) =
      ∫⁻ y, eulerGaussianSkeletonDensity β n x v y * G y ∂Measure.pi (fun _ : Fin n => volume) := by
  induction n generalizing x with
  | zero =>
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
    simp only [eulerGaussianSkeletonDensity, one_mul]
    have hZ : Measurable (fun e => G (eulerGaussianSkeleton β 0 x v e)) := by
      simp only [eulerGaussianSkeleton]
      exact measurable_const
    rw [lintegral_dirac' _ hZ, lintegral_dirac' _ hG]
    exact congrArg G (Subsingleton.elim _ _)
  | succ n ih =>
    let u := v ∘ Fin.succ
    let d (p : ℝ × (Fin n → ℝ)) := eulerGaussianSkeletonDensity β n p.1 u p.2 * G (Fin.cons p.1 p.2)
    let K (a : ℝ) := ∫⁻ z, d (a, z) ∂Measure.pi (fun _ : Fin n => volume)
    let m := x + β x * (v 0 : ℝ)
    have hD : Measurable d := (measurable_eulerGaussianSkeletonDensity hβ n u).mul
      (hG.comp (measurable_fin_cons measurable_fst measurable_snd))
    have hK : Measurable K := hD.lintegral_prod_right'
    have hLeft : Measurable (fun e => G (eulerGaussianSkeleton β (n + 1) x v e)) :=
      hG.comp ((measurable_eulerGaussianSkeleton hβ _ v).comp (measurable_const.prodMk measurable_id))
    have hRight : Measurable (fun y => eulerGaussianSkeletonDensity β (n + 1) x v y * G y) :=
      ((measurable_eulerGaussianSkeletonDensity hβ _ v).comp (measurable_const.prodMk measurable_id)).mul hG
    rw [lintegral_fin_cons (fun i => gaussianReal 0 (v i)) hLeft,
      lintegral_fin_cons (fun _ => volume) hRight]
    have hFirst (a : ℝ) :
        (∫⁻ z, G (eulerGaussianSkeleton β (n + 1) x v (Fin.cons a z))
          ∂Measure.pi (fun j : Fin n => gaussianReal 0 (v j.succ))) = K (a + m) := by
      have hr := ih (a + m) u (fun j => hv j.succ) (fun z => G (Fin.cons (a + m) z))
        (hG.comp (measurable_fin_cons measurable_const measurable_id))
      simpa [K, d, u, m, eulerGaussianSkeleton, Function.comp_def] using hr
    have hSecond (a : ℝ) :
        (∫⁻ z, eulerGaussianSkeletonDensity β (n + 1) x v (Fin.cons a z) * G (Fin.cons a z)
          ∂Measure.pi (fun _ : Fin n => volume)) = gaussianPDF m (v 0) a * K a := by
      have hSlice : Measurable (fun z => d (a, z)) := hD.comp (measurable_const.prodMk measurable_id)
      change _ = gaussianPDF m (v 0) a * ∫⁻ z, d (a, z) ∂Measure.pi (fun _ : Fin n => volume)
      rw [← lintegral_const_mul _ hSlice]
      simp [d, u, m, eulerGaussianSkeletonDensity, Function.comp_def, mul_assoc]
    rw [lintegral_congr (fun a => hFirst a), lintegral_congr (fun a => hSecond a)]
    calc
      _ = ∫⁻ a, K a ∂Measure.map (fun z : ℝ => z + m) (gaussianReal 0 (v 0)) :=
        (lintegral_map hK (measurable_id.add_const m)).symm
      _ = ∫⁻ a, gaussianPDF m (v 0) a * K a := by
        rw [gaussianReal_map_add_const m, zero_add, gaussianReal_of_var_ne_zero m (hv 0),
          lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF _ _) hK]
        rfl

end InterlacingDiffusions.Stochastic.ScalarStartLaw
