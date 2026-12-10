module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EulerGaussianSkeletonComparison
public import Mathlib.Probability.BrownianMotion.Basic

/-! The finite Euler likelihood comparison with the actual increments of
Brownian drivers sampled on the chosen deterministic mesh. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The ordered increments on a deterministic mesh. -/
def brownianMeshIncrements {N : ℕ} (B : ℝ≥0 → Ω → ℝ) (t : Fin (N + 1) → ℝ≥0)
    (ω : Ω) (i : Fin N) : ℝ := B (t i.succ) ω - B (t i.castSucc) ω

theorem brownianMeshIncrements_hasLaw {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {N : ℕ} (t : Fin (N + 1) → ℝ≥0) (ht : Monotone t) :
    HasLaw (brownianMeshIncrements B t)
      (Measure.pi (fun i : Fin N => gaussianReal 0 (t i.succ - t i.castSucc))) P := by
  apply (hB.hasIndepIncrements N t ht).hasLaw_pi
  intro i
  have hle : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_lt_succ).le
  have hleR : (t i.castSucc : ℝ) ≤ (t i.succ : ℝ) := NNReal.coe_le_coe.mpr hle
  have hDist : nndist (t i.succ : ℝ) (t i.castSucc : ℝ) = t i.succ - t i.castSucc := by
    apply NNReal.coe_injective
    rw [coe_nndist, Real.dist_eq, NNReal.coe_sub hle, abs_of_nonneg (sub_nonneg.mpr hleR)]
  change HasLaw (B (t i.succ) - B (t i.castSucc)) (gaussianReal 0 (t i.succ - t i.castSucc)) P
  rw [← hDist]
  exact hB.hasLaw_sub (t i.succ) (t i.castSucc)

/-- Whole-path independence between drivers gives the exact product of the
mesh increment laws for all ranks. -/
theorem brownianMeshIncrements_rank_hasLaw {r N : ℕ} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hInd : iIndepFun (fun (j : Fin r) ω s => B j s ω) P)
    (t : Fin (N + 1) → ℝ≥0) (ht : Monotone t) :
    HasLaw (fun ω j => brownianMeshIncrements (B j) t ω)
      (Measure.pi (fun _ : Fin r => Measure.pi (fun i : Fin N => gaussianReal 0 (t i.succ - t i.castSucc)))) P := by
  let takeIncrements (w : ℝ≥0 → ℝ) (i : Fin N) : ℝ := w (t i.succ) - w (t i.castSucc)
  have hMeas : Measurable takeIncrements :=
    Measurable.of_eval fun i => (measurable_pi_apply _).sub (measurable_pi_apply _)
  exact (hInd.comp (fun _ => takeIncrements) (fun _ => hMeas)).hasLaw_pi
    (fun j => brownianMeshIncrements_hasLaw (hB j) t ht)

/-- On the actual Brownian sample space, the two Euler trajectories use the
same sampled increments and the same observation test. -/
theorem lintegral_brownianMesh_euler_likelihood_comparison
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    {N : ℕ} (x : ℝ) (t : Fin (N + 1) → ℝ≥0) (ht : StrictMono t)
    (G : (Fin N → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    let v (i : Fin N) := t i.succ - t i.castSucc
    let e := brownianMeshIncrements B t
    let Y := eulerGaussianSkeleton β N x v
    let Z := eulerGaussianSkeleton (fun _ => 0) N x v
    (∫⁻ ω, eulerGaussianSkeletonLikelihoodLower L M x v (Z (e ω)) * G (Z (e ω)) ∂P) ≤
      ∫⁻ ω, G (Y (e ω)) ∂P := by
  dsimp only
  let v (i : Fin N) := t i.succ - t i.castSucc
  let S (b : ℝ → ℝ) := eulerGaussianSkeleton b N x v
  have hS {b : ℝ → ℝ} (hb : Measurable b) : Measurable (S b) :=
    (measurable_eulerGaussianSkeleton hb N v).comp
      (show Measurable (fun w : Fin N → ℝ => (x, w)) from measurable_const.prodMk measurable_id)
  let F (w : Fin N → ℝ) := eulerGaussianSkeletonLikelihoodLower L M x v (S (fun _ => 0) w) *
    G (S (fun _ => 0) w)
  have hF : Measurable F := ((measurable_eulerGaussianSkeletonLikelihoodLower L M x v).mul hG).comp
    (hS measurable_const)
  have hG' : Measurable (fun w => G (S β w)) := hG.comp (hS hβ.continuous.measurable)
  have hLaw := brownianMeshIncrements_hasLaw hB t ht.monotone
  change (∫⁻ ω, F (brownianMeshIncrements B t ω) ∂P) ≤
    ∫⁻ ω, G (S β (brownianMeshIncrements B t ω)) ∂P
  rw [hLaw.lintegral_comp hF.aemeasurable, hLaw.lintegral_comp hG'.aemeasurable]
  exact lintegral_eulerGaussianSkeleton_likelihood_comparison hβ hM N x v
    (fun i => tsub_pos_of_lt (ht Fin.castSucc_lt_succ)) G hG

end InterlacingDiffusions.Stochastic.ScalarStartLaw
