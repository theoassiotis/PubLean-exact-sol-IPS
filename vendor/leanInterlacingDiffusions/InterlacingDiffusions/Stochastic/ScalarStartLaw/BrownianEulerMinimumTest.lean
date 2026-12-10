module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianEulerContinuousComparison

/-! Common terminal tests multiplied by a continuous function of a
path-wide minimum are actual limits of the finite Euler observations. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open scoped NNReal ENNReal BigOperators Topology Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A vector of simultaneous states, including the supplied initial point. -/
def uniformEulerObservedState {r n : ℕ} (x : Fin r → ℝ) (z : Fin r → Fin (n + 1) → ℝ)
    (k : Fin (n + 2)) (i : Fin r) : ℝ := (Fin.cons (x i) (z i) : Fin (n + 2) → ℝ) k

/-- The minimum of the genuine path sensor from zero through `T`. -/
def uniformEulerPathMinimum {r : ℕ} (g : (Fin r → ℝ) → ℝ) (T : ℝ≥0)
    (X : ℝ≥0 → Fin r → ℝ) : ℝ := sInf ((fun s : ℝ => g (X s.toNNReal)) '' Icc 0 (T : ℝ))

/-- One joint observable of the sampled path and its terminal value. -/
def uniformEulerMinimumTest {r n : ℕ} (x : Fin r → ℝ) (g : (Fin r → ℝ) → ℝ)
    (ψ : ℝ → ℝ≥0∞) (H : (Fin r → ℝ) → ℝ≥0∞) (z : Fin r → Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  ψ (Finset.univ.inf' Finset.univ_nonempty (fun k => g (uniformEulerObservedState x z k))) *
    H (uniformEulerObservedState x z (Fin.last (n + 1)))

theorem measurable_uniformEulerMinimumTest {r n : ℕ} (x : Fin r → ℝ) {g : (Fin r → ℝ) → ℝ}
    (hg : Continuous g) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ)
    {H : (Fin r → ℝ) → ℝ≥0∞} (hH : Measurable H) : Measurable (uniformEulerMinimumTest (n := n) x g ψ H) := by
  have hState (k : Fin (n + 2)) : Continuous (fun z : Fin r → Fin (n + 1) → ℝ => uniformEulerObservedState x z k) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa only [uniformEulerObservedState, Fin.cons_zero] using
        (continuous_const : Continuous (fun _ : Fin r → Fin (n + 1) → ℝ => x i))
    · simpa only [uniformEulerObservedState, Fin.cons_succ, Function.comp_def] using
        (continuous_apply j).comp (continuous_apply i)
  have hMin : Continuous (fun z : Fin r → Fin (n + 1) → ℝ =>
      Finset.univ.inf' Finset.univ_nonempty (fun k => g (uniformEulerObservedState x z k))) :=
    Continuous.finset_inf'_apply _ (fun k _ => hg.comp (hState k))
  exact (hψ.comp hMin.measurable).mul (hH.comp (hState _).measurable)

/-- The observation tends to its path and terminal readouts whenever all
coordinate states are uniformly approximated on their time mesh. -/
theorem tendsto_uniformEulerMinimumTest {r : ℕ} (x : Fin r → ℝ) {g : (Fin r → ℝ) → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) {ψ : ℝ → ℝ≥0∞} (hψ : Continuous ψ) (hψ1 : ∀ a, ψ a ≤ 1)
    {H : (Fin r → ℝ) → ℝ≥0∞} (hH : Continuous H) {C : ℝ≥0} (hHC : ∀ a, H a ≤ (C : ℝ≥0∞))
    {T : ℝ≥0} {X : ℝ≥0 → Fin r → ℝ} (hX : Continuous X)
    (z : (n : ℕ) → Fin r → Fin (n + 1) → ℝ)
    (hClose : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ k : Fin (n + 2),
      dist (uniformEulerObservedState x (z n) k) (X (uniformEulerTimes T n k)) ≤ ε) :
    Tendsto (fun n => uniformEulerMinimumTest x g ψ H (z n)) atTop
      (𝓝 (ψ (uniformEulerPathMinimum g T X) * H (X T))) := by
  let f (s : ℝ) := g (X s.toNNReal)
  have hf : Continuous f := hg.continuous.comp (hX.comp continuous_real_toNNReal)
  obtain ⟨a, ha, hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (NNReal.coe_nonneg T)) hf.continuousOn
  have hInf : uniformEulerPathMinimum g T X = f a := IsLeast.csInf_eq
    ⟨⟨a, ha, rfl⟩, fun _ ⟨s, hs, hsa⟩ => hsa ▸ (isMinOn_iff.mp hMin) s hs⟩
  have hM := tendsto_uniformItoTime_sampled_min hf.continuousOn ha hMin
    (fun n k => g (uniformEulerObservedState x (z n) k)) (fun η hη => by
      let ε := η / ((K : ℝ) + 1)
      have hε : 0 < ε := div_pos hη (by positivity)
      have hKε : (K : ℝ) * ε ≤ η := by
        dsimp [ε]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      filter_upwards [hClose ε hε] with n hn k
      have hLip := hg.dist_le_mul (uniformEulerObservedState x (z n) k) (X (uniformEulerTimes T n k))
      rw [Real.dist_eq] at hLip
      simpa only [f, uniformEulerTimes, Real.toNNReal_coe] using
        (hLip.trans (mul_le_mul_of_nonneg_left (hn k) K.coe_nonneg)).trans hKε)
  have hTerminal : Tendsto (fun n => uniformEulerObservedState x (z n) (Fin.last (n + 1))) atTop (𝓝 (X T)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hClose (ε / 2) (by linarith)] with n hn
    have h := hn (Fin.last (n + 1))
    rw [uniformEulerTimes, Fin.val_last, uniformItoTime_last] at h
    exact h.trans_lt (by linarith)
  rw [hInf]
  exact ENNReal.Tendsto.mul (hψ.continuousAt.tendsto.comp hM)
    (Or.inr (ne_top_of_le_ne_top ENNReal.coe_ne_top (hHC _))) (hH.continuousAt.tendsto.comp hTerminal)
    (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (hψ1 _)))

/-- A continuous additive equation with Lipschitz bounded drift dominates
the weighted Brownian expectation for every bounded continuous terminal
test and every continuous cutoff of a Lipschitz minimum sensor. -/
theorem lintegral_brownianEuler_minimum_test_comparison {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hInd : iIndepFun (fun (j : Fin r) ω s => B j s ω) P)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (x : Fin r → ℝ) {T : ℝ≥0} (hT : 0 < T)
    (Y : ℝ≥0 → Ω → Fin r → ℝ) (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hEq : ∀ᵐ ω ∂P, Y 0 ω = x ∧ ∀ i s t, s ≤ t → t ≤ T →
      Y t ω i - Y s ω i = B i t ω - B i s ω + ∫ q in (s : ℝ)..(t : ℝ), β (Y q.toNNReal ω i))
    {g : (Fin r → ℝ) → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {ψ : ℝ → ℝ≥0∞} (hψ : Continuous ψ) (hψ1 : ∀ a, ψ a ≤ 1)
    {H : (Fin r → ℝ) → ℝ≥0∞} (hH : Continuous H) {C : ℝ≥0} (hHC : ∀ a, H a ≤ (C : ℝ≥0∞)) :
    let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := x i + B i t ω - B i 0 ω
    (∫⁻ ω, (∏ i, brownianReferenceLikelihood L M T (B i) ω) *
        (ψ (uniformEulerPathMinimum g T (fun t => Z t ω)) * H (Z T ω)) ∂P) ≤
      ∫⁻ ω, ψ (uniformEulerPathMinimum g T (fun t => Y t ω)) * H (Y T ω) ∂P := by
  let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := x i + B i t ω - B i 0 ω
  let G (n : ℕ) := uniformEulerMinimumTest (n := n) x g ψ H
  have hG (n : ℕ) : Measurable (G n) := measurable_uniformEulerMinimumTest x hg.continuous hψ.measurable hH.measurable
  have hBound (n : ℕ) (z : Fin r → Fin (n + 1) → ℝ) : G n z ≤ (C : ℝ≥0∞) :=
    (mul_le_mul' (hψ1 _) (hHC _)).trans_eq (one_mul _)
  apply lintegral_uniformEuler_rank_likelihood_limit hB ℱ hBa hind hInd hβ hM x hT G hG C hBound
  · filter_upwards [hY,hEq] with ω hω hω'
    apply tendsto_uniformEulerMinimumTest x hg hψ hψ1 hH hHC hω
    intro ε hε
    have hCoord (i : Fin r) := uniformEulerState_eventually_close hβ (x i)
      ((continuous_apply i).comp hω) (congrFun hω'.1 i) T (hω'.2 i) ε hε
    filter_upwards [eventually_all.mpr hCoord] with n hn k
    apply (dist_pi_le_iff hε.le).2
    intro i
    rw [show uniformEulerObservedState x (fun j => uniformBrownianEulerTail β (B j) (x j) T n ω) k i =
        uniformEulerState β (x i) (fun t => B i t ω) T n k from rfl, Real.dist_eq]
    simpa only [Function.comp_def] using hn i k
  · filter_upwards [ae_all_iff.mpr (fun i => (hB i).cont)] with ω hω
    have hc : Continuous (fun t => Z t ω) := continuous_pi (fun i =>
      (continuous_const.add (hω i)).sub continuous_const)
    apply tendsto_uniformEulerMinimumTest x hg hψ hψ1 hH hHC hc
    intro ε hε
    filter_upwards with n k
    apply (dist_pi_le_iff hε.le).2
    intro i
    have hi := uniformEulerState_zero (x i) (fun t => B i t ω) T n k
    rw [show uniformEulerObservedState x (fun i => uniformBrownianEulerTail (fun _ => 0) (B i) (x i) T n ω) k i =
        uniformEulerState (fun _ => 0) (x i) (fun t => B i t ω) T n k from rfl, hi]
    simpa only [Z, dist_self] using hε.le

end InterlacingDiffusions.Stochastic.ScalarStartLaw
