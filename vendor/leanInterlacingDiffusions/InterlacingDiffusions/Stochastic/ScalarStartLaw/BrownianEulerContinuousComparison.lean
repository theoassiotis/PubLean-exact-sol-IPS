module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianEulerRankComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EulerUniformState
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Pass the finite-rank Brownian Euler likelihood comparison through the
actual Brownian quadratic-variation limit for bounded observations. -/

@[expose] public section
noncomputable section

open Function Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open scoped NNReal ENNReal BigOperators Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem exists_common_subsequence_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} (F : Fin r → ℕ → Ω → ℝ) (f : Fin r → Ω → ℝ)
    (h : ∀ i, TendstoInMeasure P (F i) atTop (f i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => F i (φ n) ω) atTop (𝓝 (f i ω)) := by
  induction r with
  | zero => exact ⟨id, strictMono_id, ae_of_all _ fun _ i => Fin.elim0 i⟩
  | succ r ih =>
    obtain ⟨φ, hφ, h0⟩ := (h 0).exists_seq_tendsto_ae
    obtain ⟨ψ, hψ, hTail⟩ := ih (fun i n => F i.succ (φ n)) (fun i => f i.succ)
      (fun i => (h i.succ).comp hφ.tendsto_atTop)
    refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
    filter_upwards [h0, hTail] with ω hω hω'
    intro i
    exact Fin.cases (hω.comp hψ.tendsto_atTop) hω' i

/-- Successive states of a sampled Brownian-driven Euler path, omitting
the prescribed start, on the actual uniform mesh. -/
def uniformBrownianEulerTail {Ω : Type*} (β : ℝ → ℝ) (B : ℝ≥0 → Ω → ℝ)
    (x : ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : Fin (n + 1) → ℝ :=
  let t := uniformEulerTimes T n
  eulerGaussianSkeleton β (n + 1) x (fun i => t i.succ - t i.castSucc) (brownianMeshIncrements B t ω)

/-- The limiting likelihood bound for one reference Brownian path. -/
def brownianReferenceLikelihood {Ω : Type*} (L M T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(M : ℝ) * |B T ω - B 0 ω| - (L : ℝ) * (T : ℝ) - (M : ℝ) ^ 2 / 2 * (T : ℝ)))

/-- Bounded joint observations that converge almost surely on both
Euler paths inherit the finite comparison. The variance in the limit is
the actual Brownian quadratic variation at the observation time. -/
theorem lintegral_uniformEuler_rank_likelihood_limit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hInd : iIndepFun (fun (j : Fin r) ω s => B j s ω) P)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (x : Fin r → ℝ) {T : ℝ≥0} (hT : 0 < T)
    (G : (n : ℕ) → (Fin r → Fin (n + 1) → ℝ) → ℝ≥0∞) (hG : ∀ n, Measurable (G n))
    (C : ℝ≥0) (hGC : ∀ n z, G n z ≤ (C : ℝ≥0∞))
    (Y Z : Ω → ℝ≥0∞)
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n => G n (fun i => uniformBrownianEulerTail β (B i) (x i) T n ω)) atTop (𝓝 (Y ω)))
    (hZ : ∀ᵐ ω ∂P, Tendsto (fun n => G n (fun i => uniformBrownianEulerTail (fun _ => 0) (B i) (x i) T n ω)) atTop (𝓝 (Z ω))) :
    (∫⁻ ω, (∏ i, brownianReferenceLikelihood L M T (B i) ω) * Z ω ∂P) ≤ ∫⁻ ω, Y ω ∂P := by
  let t := uniformEulerTimes T
  let v (n : ℕ) (i : Fin (n + 1)) := t n i.succ - t n i.castSucc
  let Yₙ (n : ℕ) (ω : Ω) (i : Fin r) := uniformBrownianEulerTail β (B i) (x i) T n ω
  let Zₙ (n : ℕ) (ω : Ω) (i : Fin r) := uniformBrownianEulerTail (fun _ => 0) (B i) (x i) T n ω
  let W (n : ℕ) (i : Fin r) (ω : Ω) := eulerGaussianSkeletonLikelihoodLower L M (x i) (v n) (Zₙ n ω i)
  let QV (i : Fin r) (n : ℕ) := brownianQuadraticSum (B i) (uniformItoTime T n) (n + 1)
  have hQV (i : Fin r) : TendstoInMeasure P (QV i) atTop (fun _ => (T : ℝ)) :=
    brownian_uniform_quadratic_tendstoInMeasure (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) T
  obtain ⟨φ, hφ, hQVa⟩ := exists_common_subsequence_ae QV _ hQV
  have hEul {b : ℝ → ℝ} (hb : Measurable b) (n : ℕ) (i : Fin r) :
      Measurable (uniformBrownianEulerTail b (B i) (x i) T n) := by
    have hInc : Measurable (brownianMeshIncrements (B i) (t n)) := Measurable.of_eval fun j =>
      ((hBa i (t n j.succ)).mono (ℱ.le _)).measurable.sub
        (((hBa i (t n j.castSucc)).mono (ℱ.le _)).measurable)
    exact (measurable_eulerGaussianSkeleton hb (n + 1) (v n)).comp (measurable_const.prodMk hInc)
  have hYm (n : ℕ) : Measurable (fun ω => G n (Yₙ n ω)) :=
    (hG n).comp (Measurable.of_eval fun i => hEul hβ.continuous.measurable n i)
  have hZm (n : ℕ) : Measurable (fun ω => G n (Zₙ n ω)) :=
    (hG n).comp (Measurable.of_eval fun i => hEul measurable_const n i)
  have hWm (n : ℕ) (i : Fin r) : Measurable (W n i) :=
    (measurable_eulerGaussianSkeletonLikelihoodLower L M (x i) (v n)).comp (hEul measurable_const n i)
  have hW (n : ℕ) (i : Fin r) (ω : Ω) : W n i ω = ENNReal.ofReal (Real.exp
      (-(M : ℝ) * |B i T ω - B i 0 ω| - (L : ℝ) * QV i n ω - (M : ℝ)^2/2 * (T : ℝ))) :=
    uniformEulerLikelihood_reference_eq (B i) T n L M (x i) ω
  have hWBound (n : ℕ) (i : Fin r) (ω : Ω) : W n i ω ≤ 1 := by
    have hPos : 0 ≤ QV i n ω := by dsimp [QV, brownianQuadraticSum]; positivity
    rw [hW, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
    have h1 : 0 ≤ (M : ℝ) * |B i T ω - B i 0 ω| := by positivity
    have h2 : 0 ≤ (L : ℝ) * QV i n ω := mul_nonneg L.coe_nonneg hPos
    have h3 : 0 ≤ (M : ℝ)^2 / 2 * (T : ℝ) := by positivity
    linarith only [h1,h2,h3]
  have hWL (n : ℕ) (ω : Ω) : (∏ i, W n i ω) * G n (Zₙ n ω) ≤ (C : ℝ≥0∞) :=
    (mul_le_mul' (Finset.prod_le_one fun i _ => hWBound n i ω) (hGC n (Zₙ n ω))).trans_eq (one_mul _)
  have hFin : (∫⁻ _ : Ω, (C : ℝ≥0∞) ∂P) ≠ ∞ := by simp
  have hYL := tendsto_lintegral_of_dominated_convergence (fun _ : Ω => (C : ℝ≥0∞))
    (fun n => hYm (φ n)) (fun n => ae_of_all _ fun ω => hGC (φ n) (Yₙ (φ n) ω)) hFin
    (hY.mono fun _ h => h.comp hφ.tendsto_atTop)
  have hZL := tendsto_lintegral_of_dominated_convergence (fun _ : Ω => (C : ℝ≥0∞))
    (fun n => (Finset.univ.measurable_prod (fun i _ => hWm (φ n) i)).mul (hZm (φ n)))
    (fun n => ae_of_all _ fun ω => hWL (φ n) ω) hFin (f := fun ω =>
      (∏ i, brownianReferenceLikelihood L M T (B i) ω) * Z ω) (by
        filter_upwards [hZ,hQVa] with ω hz hq
        have hProd : Tendsto (fun n => ∏ i, W (φ n) i ω) atTop
            (𝓝 (∏ i, brownianReferenceLikelihood L M T (B i) ω)) := by
          apply ENNReal.tendsto_finsetProd_of_ne_top _ (fun i _ => ?_) (fun i _ => ENNReal.ofReal_ne_top)
          have he' : Continuous (fun z : ℝ =>
              -(M : ℝ)*|B i T ω-B i 0 ω| - (L : ℝ)*z - (M : ℝ)^2/2*(T : ℝ)) := by fun_prop
          have he := ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp he')
          simpa only [hW, brownianReferenceLikelihood, Function.comp_def] using he.continuousAt.tendsto.comp (hq i)
        have hzFin : Z ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top
          (le_of_tendsto hz (Eventually.of_forall fun n => hGC n (Zₙ n ω)))
        exact ENNReal.Tendsto.mul hProd (Or.inr hzFin) (hz.comp hφ.tendsto_atTop)
          (Or.inr (ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top)))
  apply le_of_tendsto_of_tendsto hZL hYL
  exact Eventually.of_forall fun n => lintegral_brownianMesh_euler_rank_comparison
    (fun i => (hB i).toIsPreBrownianReal) hInd hβ hM x (t (φ n))
    (uniformEulerTimes_strictMono hT (φ n)) (G (φ n)) (hG (φ n))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
