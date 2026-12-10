module

public import InterlacingDiffusions.Analysis.SpectralGroundStateL2
import Mathlib.Tactic

/-! The actual killed chamber kernel on real L². A positive ground
eigenfunction makes its operator norm exactly the corresponding
semigroup eigenvalue. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal

namespace InterlacingDiffusions

private theorem norm_sq_Lp_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (F : Lp ℝ 2 μ) :
    ‖F‖^2 = ∫ x, (F x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [RCLike.inner_apply,conj_trivial,pow_two]

variable {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ] {q : ℝ → ℝ → ℝ}

local notation "ν" => orderedSpectralMeasure μ n
local notation "K" => spectralKMKernel μ q
local notation "L²" => Lp ℝ 2 ν

/-- A squared-integral bound on a representative gives the L² norm bound. -/
theorem norm_Lp_two_le_of_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F G : Lp ℝ 2 μ) {f : α → ℝ} (hG : G =ᵐ[μ] f) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : (∫ x, (f x)^2 ∂μ) ≤ ρ^2 * (∫ x, (F x)^2 ∂μ)) :
    ‖G‖ ≤ ρ * ‖F‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _))).mp
  have he : (fun x => (G x)^2) =ᵐ[μ] fun x => (f x)^2 :=
    hG.mono fun _ h => congrArg (fun z : ℝ => z^2) h
  rw [mul_pow,norm_sq_Lp_two G,norm_sq_Lp_two F,integral_congr_ae he]
  exact hF

set_option maxHeartbeats 900000 in
/-- The bounded operator of the actual chamber kernel acts on L² classes.
The positive ground function is an eigenvector attaining the norm whenever
it belongs to L² and is nonzero. -/
theorem exists_spectralKMKernelL2Operator
    (hqm : Measurable (uncurry q))
    (hSym : ∀ᵐ z ∂(ν).prod ν, determinantKernel q z.1 z.2 = determinantKernel q z.2 z.1)
    {H : (Fin n → ℝ) → ℝ} (hHm : AEStronglyMeasurable H ν) (hH : ∀ᵐ x ∂ν, 0 < H x)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hEig : ∀ᵐ x ∂ν, Integrable H (K x) ∧ (∫ y, H y ∂K x) = ρ * H x) :
    ∃ A : L² →L[ℝ] L², (∀ F : L², A F =ᵐ[ν] fun x => ∫ y, F y ∂K x) ∧ ‖A‖ ≤ ρ ∧
      ∀ hL2 : MemLp H 2 ν, ¬ H =ᵐ[ν] 0 → A (hL2.toLp H) = ρ • hL2.toLp H ∧ ‖A‖ = ρ := by
  let v (F : L²) (x : Fin n → ℝ) := ∫ y, F y ∂K x
  have h (F : L²) := spectralKMKernel_memLp_and_integral_sq_le μ hqm hSym hHm hH hEig (Lp.memLp F)
  let V (F : L²) : L² := (h F).2.1.toLp (v F)
  have hV (F : L²) : V F =ᵐ[ν] v F := MemLp.coeFn_toLp _
  have hAC (x : Fin n → ℝ) : K x ≪ ν := by
    rw [spectralKMKernel_apply μ hqm]
    exact withDensity_absolutelyContinuous _ _
  have hAdd (F G : L²) : V (F+G) = V F+V G := by
    apply Lp.ext
    filter_upwards [(h F).1,(h G).1,hV (F+G),hV F,hV G,Lp.coeFn_add (V F) (V G)]
      with x hFi hGi hVsum hVF hVG hsum
    have hFG := (Lp.coeFn_add F G).filter_mono (hAC x).ae_le
    change V (F+G) x = (V F+V G : L²) x
    rw [hVsum,hsum,Pi.add_apply,hVF,hVG]
    change (∫ y, (F+G : L²) y ∂K x) = (∫ y, F y ∂K x) + ∫ y, G y ∂K x
    rw [integral_congr_ae hFG]
    exact integral_add hFi hGi
  have hSmul (c : ℝ) (F : L²) : V (c • F) = c • V F := by
    apply Lp.ext
    filter_upwards [hV (c • F),hV F,Lp.coeFn_smul c (V F)] with x hVcF hVF hVFsmul
    have hcF := (Lp.coeFn_smul c F).filter_mono (hAC x).ae_le
    change V (c • F) x = (c • V F : L²) x
    rw [hVcF,hVFsmul,Pi.smul_apply,hVF]
    change (∫ y, (c • F : L²) y ∂K x) = c • ∫ y, F y ∂K x
    rw [integral_congr_ae hcF]
    exact integral_smul c _
  let T : L² →ₗ[ℝ] L² := ⟨⟨V,hAdd⟩,hSmul⟩
  have hBound (F : L²) : ‖T F‖ ≤ ρ*‖F‖ :=
    norm_Lp_two_le_of_integral_sq F (V F) (hV F) hρ (h F).2.2
  let A := T.mkContinuous ρ hBound
  have hn : ‖A‖ ≤ ρ := LinearMap.mkContinuous_norm_le T hρ hBound
  refine ⟨A,hV,hn,?_⟩
  intro hL2 hNe
  let F := hL2.toLp H
  have hRep := hL2.coeFn_toLp
  have hEigen : A F = ρ • F := by
    apply Lp.ext
    filter_upwards [hV F,Lp.coeFn_smul ρ F,hRep,hEig] with x hAF hS hF hE
    have hFrow := hRep.filter_mono (hAC x).ae_le
    change V F x = (ρ • F : L²) x
    rw [hAF,hS,Pi.smul_apply]
    change (∫ y, F y ∂K x) = ρ * F x
    rw [integral_congr_ae hFrow,hF]
    exact hE.2
  refine ⟨hEigen,le_antisymm hn ?_⟩
  have hF₀ : F ≠ 0 := by
    intro h
    apply hNe
    have hRep := hL2.coeFn_toLp
    change F =ᵐ[ν] H at hRep
    rw [h] at hRep
    exact hRep.symm.trans (Lp.coeFn_zero ℝ 2 ν)
  have hNorm := A.le_opNorm F
  rw [hEigen,norm_smul,Real.norm_of_nonneg hρ] at hNorm
  exact (mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr hF₀)).mp hNorm

end InterlacingDiffusions
