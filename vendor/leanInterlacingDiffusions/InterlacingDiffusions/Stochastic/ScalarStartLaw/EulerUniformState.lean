module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianEulerSkeleton
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EulerUniformConvergence
public import LaguerreEvolution.Internal.BrownianTaylorRemainderLimit

/-! Read the finite Gaussian skeleton on the Brownian uniform mesh, and
identify its grid limit and reference likelihood. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open scoped NNReal ENNReal BigOperators Topology Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The observation times on the existing Brownian integral mesh. -/
def uniformEulerTimes (T : ℝ≥0) (n : ℕ) (i : Fin (n + 2)) : ℝ≥0 := uniformItoTime T n i.val

theorem uniformEulerTimes_strictMono {T : ℝ≥0} (hT : 0 < T) (n : ℕ) :
    StrictMono (uniformEulerTimes T n) := by
  have hs : StrictMono (uniformItoTime T n) := strictMono_nat_of_lt_succ fun i => by
    apply NNReal.coe_lt_coe.mp
    rw [uniformItoTime_next]
    exact lt_add_of_pos_right _ (div_pos (NNReal.coe_pos.mpr hT) (by positivity))
  exact fun _ _ h => hs h

/-- The complete trajectory of the uniform Euler approximation, including
its prescribed initial state. -/
def uniformEulerState (β : ℝ → ℝ) (x : ℝ) (W : ℝ≥0 → ℝ) (T : ℝ≥0) (n : ℕ) : Fin (n + 2) → ℝ :=
  let t := uniformEulerTimes T n
  Fin.cons x (eulerGaussianSkeleton β (n + 1) x (fun i => t i.succ - t i.castSucc)
    (fun i => W (t i.succ) - W (t i.castSucc)))

theorem uniformEulerState_step (β : ℝ → ℝ) (x : ℝ) (W : ℝ≥0 → ℝ) (T : ℝ≥0)
    (n : ℕ) (i : Fin (n + 1)) :
    let t := uniformEulerTimes T n
    let q := uniformEulerState β x W T n
    q i.succ - q i.castSucc = W (t i.succ) - W (t i.castSucc) +
      ((t i.succ : ℝ) - (t i.castSucc : ℝ)) * β (q i.castSucc) := by
  let t := uniformEulerTimes T n
  have hle : t i.castSucc ≤ t i.succ := uniformItoTime_mono T n (Nat.le_succ i.val)
  have h := eulerGaussianSkeleton_step β (n + 1) x (fun j => t j.succ - t j.castSucc)
    (fun j => W (t j.succ) - W (t j.castSucc)) i
  simpa only [uniformEulerState, NNReal.coe_sub hle] using h

/-- A driftless reference skeleton equals the actual Brownian path at all
sample nodes, shifted to the prescribed initial state. -/
theorem uniformEulerState_zero (x : ℝ) (W : ℝ≥0 → ℝ) (T : ℝ≥0) (n : ℕ) (i : Fin (n + 2)) :
    uniformEulerState (fun _ => 0) x W T n i = x + W (uniformEulerTimes T n i) - W 0 := by
  refine Fin.induction ?_ (fun j hj => ?_) i
  · simp [uniformEulerState, uniformEulerTimes, uniformItoTime_zero]
  · have hStep := uniformEulerState_step (fun _ => 0) x W T n j
    dsimp only at hStep
    rw [hj] at hStep
    simp only [mul_zero, add_zero] at hStep
    linarith only [hStep]

/-- Uniform convergence of the literal Euler skeleton to an additive
equation with the same driving path. -/
theorem uniformEulerState_eventually_close {β : ℝ → ℝ} {L : ℝ≥0} (hβ : LipschitzWith L β)
    (x : ℝ) {Y W : ℝ≥0 → ℝ} (hY : Continuous Y) (hInit : Y 0 = x) (T : ℝ≥0)
    (hPath : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      Y t - Y s = W t - W s + ∫ r in (s : ℝ)..(t : ℝ), β (Y r.toNNReal)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i : Fin (n + 2),
      |uniformEulerState β x W T n i - Y (uniformEulerTimes T n i)| ≤ ε := by
  let U (r : ℝ) := Y r.toNNReal
  let C (r : ℝ) := W r.toNNReal
  let q (n k : ℕ) := if hk : k < n + 2 then uniformEulerState β x W T n ⟨k, hk⟩ else x
  have hUc : Continuous U := hY.comp continuous_real_toNNReal
  have hStart (n : ℕ) : q n 0 = U 0 := by simp [q, U, uniformEulerState, hInit]
  have hEq (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (hT : t ≤ (T : ℝ)) :
      U t - U s = C t - C s + ∫ r in s..t, β (U r) := by
    have ht := hs.trans hst
    have h := hPath s.toNNReal t.toNNReal (Real.toNNReal_le_toNNReal hst) (Real.toNNReal_le_iff_le_coe.mpr hT)
    simpa only [U, C, Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht] using h
  have hStep (n i : ℕ) (hi : i < n + 1) :
      let s : ℝ := uniformItoTime T n i
      let t : ℝ := uniformItoTime T n (i + 1)
      q n (i + 1) - q n i = C t - C s + (t - s) * β (q n i) := by
    let j : Fin (n + 1) := ⟨i, hi⟩
    have h := uniformEulerState_step β x W T n j
    simpa [q, C, uniformEulerTimes, j, Nat.lt_succ_of_lt hi, Nat.succ_lt_succ hi] using h
  intro ε hε
  filter_upwards [additiveEuler_eventually_uniform_grid_close hβ hUc T q hStart hEq hStep ε hε] with n hn i
  have h := hn i.val (Nat.le_of_lt_succ i.isLt)
  simpa [q, U, uniformEulerTimes, i.isLt] using h

/-- The likelihood on the driftless trajectory is exactly the exponential
of the Brownian endpoint displacement and sampled quadratic variation. -/
theorem uniformEulerLikelihood_reference_eq {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (L M : ℝ≥0) (x : ℝ) (ω : Ω) :
    let t := uniformEulerTimes T n
    let v (i : Fin (n + 1)) := t i.succ - t i.castSucc
    let Z := eulerGaussianSkeleton (fun _ => 0) (n + 1) x v (brownianMeshIncrements B t ω)
    eulerGaussianSkeletonLikelihoodLower L M x v Z =
      ENNReal.ofReal (Real.exp (-(M : ℝ) * |B T ω - B 0 ω| - (L : ℝ) *
        brownianQuadraticSum B (uniformItoTime T n) (n + 1) ω - (M : ℝ) ^ 2 / 2 * (T : ℝ))) := by
  let t := uniformEulerTimes T n
  let v (i : Fin (n + 1)) := t i.succ - t i.castSucc
  let Q := uniformEulerState (fun _ => 0) x (fun s => B s ω) T n
  have hQ (i : Fin (n + 2)) : Q i = x + B (t i) ω - B 0 ω :=
    uniformEulerState_zero x (fun s => B s ω) T n i
  have hLast : Q (Fin.last (n + 1)) - x = B T ω - B 0 ω := by
    rw [hQ]
    simp only [t, uniformEulerTimes, Fin.val_last, uniformItoTime_last]
    ring
  have hSquares : (∑ i : Fin (n + 1), (Q i.succ - Q i.castSucc) ^ 2) =
      brownianQuadraticSum B (uniformItoTime T n) (n + 1) ω := by
    unfold brownianQuadraticSum
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [hQ, t, uniformEulerTimes, Fin.val_succ, Fin.val_castSucc]
      ring
  have hTime : (∑ i : Fin (n + 1), (v i : ℝ)) = (T : ℝ) := by
    have hv (i : Fin (n + 1)) : (v i : ℝ) = (uniformItoTime T n (i.val + 1) : ℝ) - uniformItoTime T n i.val :=
      NNReal.coe_sub (uniformItoTime_mono T n i.val.le_succ)
    simp_rw [hv]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      (uniformItoTime T n (i + 1) : ℝ) - uniformItoTime T n i),
      Finset.sum_range_sub (fun i : ℕ => (uniformItoTime T n i : ℝ)) (n + 1),
      uniformItoTime_last, uniformItoTime_zero, NNReal.coe_zero, sub_zero]
  change ENNReal.ofReal (Real.exp (-(M : ℝ) * |Q (Fin.last (n + 1)) - x| - (L : ℝ) *
    (∑ i : Fin (n + 1), (Q i.succ - Q i.castSucc) ^ 2) - (M : ℝ) ^ 2 / 2 *
    (∑ i : Fin (n + 1), (v i : ℝ)))) = _
  rw [hLast, hSquares, hTime]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
