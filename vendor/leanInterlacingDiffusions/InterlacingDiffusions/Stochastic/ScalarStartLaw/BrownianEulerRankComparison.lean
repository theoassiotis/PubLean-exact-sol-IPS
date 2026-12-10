module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianEulerSkeleton

/-! Independent scalar Euler comparisons give an actual weighted comparison
for an arbitrary joint test of every rank, including the order tests. -/

@[expose] public section
noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem apply_fin_cons {A E : Type*} {n : ℕ} (g : Fin (n + 1) → A → E)
    (a : A) (e : Fin n → A) :
    (fun i => g i ((Fin.cons a e : Fin (n + 1) → A) i)) =
      (Fin.cons (g 0 a) (fun j => g j.succ (e j)) : Fin (n + 1) → E) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ]

/-- Tensorize a weighted scalar integral comparison along independent
coordinates. The joint test may couple all the coordinates. -/
theorem lintegral_pi_weighted_comparison {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (μ : Measure A) [SigmaFinite μ] (r : ℕ) (f g : Fin r → A → E) (w : Fin r → A → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) (hw : ∀ i, Measurable (w i))
    (hComp : ∀ i (H : E → ℝ≥0∞), Measurable H → (∫⁻ a, w i a * H (g i a) ∂μ) ≤ ∫⁻ a, H (f i a) ∂μ)
    (G : (Fin r → E) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ e, (∏ i, w i (e i)) * G (fun i => g i (e i)) ∂Measure.pi (fun _ : Fin r => μ)) ≤
    ∫⁻ e, G (fun i => f i (e i)) ∂Measure.pi (fun _ : Fin r => μ) := by
  induction r with
  | zero =>
    apply le_of_eq
    apply lintegral_congr
    intro e
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact congrArg G (Subsingleton.elim _ _)
  | succ r ih =>
    let ν := Measure.pi (fun _ : Fin r => μ)
    let K (a : E) := ∫⁻ e, G (Fin.cons a (fun j => f j.succ (e j))) ∂ν
    have hFtail : Measurable (fun e : Fin r → A => fun j => f j.succ (e j)) :=
      Measurable.of_eval fun j => (hf j.succ).comp (measurable_pi_apply j)
    have hK : Measurable K := (hG.comp (measurable_fin_cons measurable_fst (hFtail.comp measurable_snd))).lintegral_prod_right'
    have hL : Measurable (fun e : Fin (r + 1) → A => (∏ i, w i (e i)) * G (fun i => g i (e i))) :=
      (Finset.univ.measurable_prod fun i _ => (hw i).comp (measurable_pi_apply i)).mul
        (hG.comp (Measurable.of_eval fun i => (hg i).comp (measurable_pi_apply i)))
    have hR : Measurable (fun e : Fin (r + 1) → A => G (fun i => f i (e i))) :=
      hG.comp (Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i))
    rw [lintegral_fin_cons (fun _ => μ) hL, lintegral_fin_cons (fun _ => μ) hR]
    calc
      _ ≤ ∫⁻ a, w 0 a * K (g 0 a) ∂μ := by
        apply lintegral_mono
        intro a
        let H (z : Fin r → E) := G (Fin.cons (g 0 a) z)
        have hH : Measurable H := hG.comp (measurable_fin_cons measurable_const measurable_id)
        have hM : Measurable (fun e : Fin r → A =>
            (∏ j, w j.succ (e j)) * H (fun j => g j.succ (e j))) :=
          (Finset.univ.measurable_prod fun j _ => (hw j.succ).comp (measurable_pi_apply j)).mul
            (hH.comp (Measurable.of_eval fun j => (hg j.succ).comp (measurable_pi_apply j)))
        simp only [Fin.prod_univ_succ, apply_fin_cons, Fin.cons_zero, Fin.cons_succ, mul_assoc]
        change (∫⁻ e, w 0 a * ((∏ j, w j.succ (e j)) * H (fun j => g j.succ (e j))) ∂ν) ≤ w 0 a * K (g 0 a)
        rw [lintegral_const_mul _ hM]
        apply mul_le_mul' le_rfl
        exact ih _ _ _ (fun j => hf j.succ) (fun j => hg j.succ) (fun j => hw j.succ)
          (fun j => hComp j.succ) H hH
      _ ≤ ∫⁻ a, K (f 0 a) ∂μ := hComp 0 K hK
      _ = _ := by
        apply lintegral_congr
        intro a
        simp only [K, ν, apply_fin_cons]

/-- Whole-driver independence permits arbitrary joint path tests after
the rank-wise Brownian Euler likelihood comparison. -/
theorem lintegral_brownianMesh_euler_rank_comparison {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r N : ℕ} {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hInd : iIndepFun (fun (j : Fin r) ω s => B j s ω) P)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (x : Fin r → ℝ) (t : Fin (N + 1) → ℝ≥0) (ht : StrictMono t)
    (G : (Fin r → Fin N → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    let v (i : Fin N) := t i.succ - t i.castSucc
    let e (ω : Ω) (j : Fin r) := brownianMeshIncrements (B j) t ω
    let Y (ω : Ω) (j : Fin r) := eulerGaussianSkeleton β N (x j) v (e ω j)
    let Z (ω : Ω) (j : Fin r) := eulerGaussianSkeleton (fun _ => 0) N (x j) v (e ω j)
    (∫⁻ ω, (∏ j, eulerGaussianSkeletonLikelihoodLower L M (x j) v (Z ω j)) * G (Z ω) ∂P) ≤
      ∫⁻ ω, G (Y ω) ∂P := by
  dsimp only
  let v (i : Fin N) := t i.succ - t i.castSucc
  let S (b : ℝ → ℝ) (j : Fin r) := eulerGaussianSkeleton b N (x j) v
  let w (j : Fin r) (e : Fin N → ℝ) := eulerGaussianSkeletonLikelihoodLower L M (x j) v (S (fun _ => 0) j e)
  have hS {b : ℝ → ℝ} (hb : Measurable b) (j : Fin r) : Measurable (S b j) :=
    (measurable_eulerGaussianSkeleton hb N v).comp
      (show Measurable (fun e : Fin N → ℝ => (x j, e)) from measurable_const.prodMk measurable_id)
  have hw (j : Fin r) : Measurable (w j) := (measurable_eulerGaussianSkeletonLikelihoodLower L M (x j) v).comp
    (hS measurable_const j)
  let F (e : Fin r → Fin N → ℝ) := (∏ j, w j (e j)) * G (fun j => S (fun _ => 0) j (e j))
  let H (e : Fin r → Fin N → ℝ) := G (fun j => S β j (e j))
  have hF : Measurable F := (Finset.univ.measurable_prod fun j _ => (hw j).comp (measurable_pi_apply j)).mul
    (hG.comp (Measurable.of_eval fun j => (hS measurable_const j).comp (measurable_pi_apply j)))
  have hH : Measurable H := hG.comp
    (Measurable.of_eval fun j => (hS hβ.continuous.measurable j).comp (measurable_pi_apply j))
  have hLaw := brownianMeshIncrements_rank_hasLaw hB hInd t ht.monotone
  change (∫⁻ ω, F (fun j => brownianMeshIncrements (B j) t ω) ∂P) ≤
    ∫⁻ ω, H (fun j => brownianMeshIncrements (B j) t ω) ∂P
  rw [hLaw.lintegral_comp hF.aemeasurable, hLaw.lintegral_comp hH.aemeasurable]
  exact lintegral_pi_weighted_comparison _ r (S β) (S (fun _ => 0)) w
    (hS hβ.continuous.measurable) (hS measurable_const) hw
    (fun j Q hQ => lintegral_eulerGaussianSkeleton_likelihood_comparison hβ hM N (x j) v
      (fun i => tsub_pos_of_lt (ht Fin.castSucc_lt_succ)) Q hQ) G hG

end InterlacingDiffusions.Stochastic.ScalarStartLaw
