module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EulerAdditiveConvergence
public import LaguerreEvolution.Internal.PredictableStepApproximation
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! On the true Brownian integral mesh, the additive Euler paths converge
at every sample node. Continuous observations of their sampled minima can
therefore recover the path-wide strict-survival cutoffs. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory LaguerreGeneral.Internal
open scoped NNReal Topology Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem uniformItoTime_width_tendsto (T : ℝ≥0) :
    Tendsto (fun n : ℕ => (T : ℝ) / (n + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

private theorem uniformItoTime_real_mem {T : ℝ≥0} {n k : ℕ} (hk : k ≤ n + 1) :
    (uniformItoTime T n k : ℝ) ∈ Icc 0 (T : ℝ) :=
  ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (uniformItoTime_le T n k hk)⟩

/-- All Euler grid states approach their exact additive-path values
uniformly as the mesh width tends to zero. -/
theorem additiveEuler_eventually_uniform_grid_close {β : ℝ → ℝ} {L : ℝ≥0} (hβ : LipschitzWith L β)
    {Y W : ℝ → ℝ} (hY : Continuous Y) (T : ℝ≥0) (q : ℕ → ℕ → ℝ)
    (hInit : ∀ n, q n 0 = Y 0)
    (hPath : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ (T : ℝ) →
      Y t - Y s = W t - W s + ∫ r in s..t, β (Y r))
    (hEuler : ∀ n i, i < n + 1 →
      let s : ℝ := uniformItoTime T n i
      let t : ℝ := uniformItoTime T n (i + 1)
      q n (i + 1) - q n i = W t - W s + (t - s) * β (q n i)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ k ≤ n + 1,
      |q n k - Y (uniformItoTime T n k)| ≤ ε := by
  intro ε hε
  let C := Real.exp ((L : ℝ) * (T : ℝ))
  let η := ε / C
  have hC : 0 < C := Real.exp_pos _
  have hη : 0 < η := div_pos hε hC
  obtain ⟨δ, hδ, hOsc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hY.continuousOn) η hη
  filter_upwards [(uniformItoTime_width_tendsto T).eventually (Iio_mem_nhds hδ)] with n hn k hk
  let t (i : ℕ) : ℝ := uniformItoTime T n i
  have hMono : Monotone t := fun _ _ h => NNReal.coe_le_coe.mpr (uniformItoTime_mono T n h)
  have h0 : t 0 = 0 := by simp [t, uniformItoTime_zero]
  have hT (i : ℕ) (hi : i ≤ n + 1) : t i ∈ Icc 0 (T : ℝ) := uniformItoTime_real_mem hi
  have hStep (i : ℕ) : t (i + 1) - t i = (T : ℝ) / (n + 1) := by
    simp only [t, uniformItoTime_next, add_sub_cancel_left]
  have hLocal (i : ℕ) (hi : i < n + 1) (r : ℝ) (hr : r ∈ Icc (t i) (t (i + 1))) :
      |Y (t i) - Y r| ≤ η := by
    have hrT : r ∈ Icc 0 (T : ℝ) := ⟨(hT i hi.le).1.trans hr.1, hr.2.trans (hT _ hi).2⟩
    have hd : dist (t i) r < δ := by
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
      exact (sub_le_sub_right hr.2 (t i)).trans_lt ((hStep i) ▸ hn)
    exact (Real.dist_eq (Y (t i)) (Y r) ▸ hOsc _ (hT i hi.le) _ hrT hd).le
  have hGrid := additiveEuler_grid_error hβ hY hMono (h0.symm ▸ hInit n)
    (fun i hi => hPath _ _ (hT i hi.le).1 (hMono i.le_succ) (hT _ hi).2) (hEuler n) hη.le hLocal k hk
  calc
    _ ≤ (Real.exp ((L : ℝ) * (t k - t 0)) - 1) * η := hGrid
    _ ≤ C * η := by
      rw [h0, sub_zero]
      have he : Real.exp ((L : ℝ) * t k) ≤ C :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hT k hk).2 L.coe_nonneg)
      exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one |>.trans he) hη.le
    _ = ε := by dsimp [η]; field_simp [hC.ne']

/-- The minimum over all mesh nodes converges to the actual minimum on
the compact observation interval when sampled values approach uniformly. -/
theorem tendsto_uniformItoTime_sampled_min {T : ℝ≥0} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 (T : ℝ))) {z : ℝ}
    (hz : z ∈ Icc 0 (T : ℝ)) (hMin : IsMinOn f (Icc 0 (T : ℝ)) z)
    (q : (n : ℕ) → Fin (n + 2) → ℝ)
    (hApprox : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ i,
      |q n i - f (uniformItoTime T n i.val)| ≤ η) :
    Tendsto (fun n => Finset.univ.inf' Finset.univ_nonempty (q n)) atTop (𝓝 (f z)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hF⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / 3) (by positivity)
  filter_upwards [hApprox (ε / 3) (by positivity),
    (uniformItoTime_width_tendsto T).eventually (Iio_mem_nhds hδ)] with n hq hn
  have hClose : ∃ i : Fin (n + 2), dist (uniformItoTime T n i.val : ℝ) z < δ := by
    by_cases hz0 : z = 0
    · refine ⟨0, ?_⟩
      simpa [hz0, uniformItoTime_zero] using hδ
    obtain ⟨k, hk, hzk⟩ := uniformItoTime_cover T n
      ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0), hz.2⟩
    refine ⟨⟨k, (Finset.mem_range.mp hk).trans (Nat.lt_succ_self _)⟩, ?_⟩
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hzk.1.le)]
    have hi := sub_le_sub_right hzk.2 (uniformItoTime T n k : ℝ)
    rw [uniformItoTime_next, add_sub_cancel_left] at hi
    exact hi.trans_lt hn
  have hLower : f z - ε / 3 ≤ Finset.univ.inf' Finset.univ_nonempty (q n) := by
    apply Finset.le_inf'
    intro i _
    have hFmin := (isMinOn_iff.mp hMin) _ (uniformItoTime_real_mem (Nat.le_of_lt_succ i.isLt))
    have hi := (abs_le.mp (hq i)).1
    linarith only [hFmin,hi]
  obtain ⟨i, hi⟩ := hClose
  have hUp0 : Finset.univ.inf' Finset.univ_nonempty (q n) ≤ q n i := Finset.inf'_le _ (Finset.mem_univ i)
  have hNear := hF _ (uniformItoTime_real_mem (Nat.le_of_lt_succ i.isLt)) _ hz hi
  rw [Real.dist_eq, abs_lt] at hNear
  have hErr := (abs_le.mp (hq i)).2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hLower,hUp0,hNear.2,hErr,hε]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
