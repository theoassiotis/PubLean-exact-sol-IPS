module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianEulerMinimumTest

/-! A continuous path survives a strict sensor constraint exactly when
its minimum is positive. Bounded continuous cutoffs recover that event
in the finite-rank Brownian likelihood comparison. -/

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open scoped NNReal ENNReal BigOperators Topology Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

theorem uniformEulerPathMinimum_pos_iff {r : ℕ} {g : (Fin r → ℝ) → ℝ} (hg : Continuous g)
    {T : ℝ≥0} {X : ℝ≥0 → Fin r → ℝ} (hX : Continuous X) :
    0 < uniformEulerPathMinimum g T X ↔ ∀ t ≤ T, 0 < g (X t) := by
  let f (s : ℝ) := g (X s.toNNReal)
  have hf : Continuous f := hg.comp (hX.comp continuous_real_toNNReal)
  obtain ⟨a, ha, hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (NNReal.coe_nonneg T)) hf.continuousOn
  have hInf : uniformEulerPathMinimum g T X = f a := IsLeast.csInf_eq
    ⟨⟨a, ha, rfl⟩, fun _ ⟨s, hs, hsa⟩ => hsa ▸ (isMinOn_iff.mp hMin) s hs⟩
  rw [hInf]
  constructor
  · intro hp t ht
    have h := (isMinOn_iff.mp hMin) (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    exact hp.trans_le (by simpa only [f, Real.toNNReal_coe] using h)
  · intro hp
    exact hp a.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ha.2)

theorem aemeasurable_uniformEulerPathMinimum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} {g : (Fin r → ℝ) → ℝ} (hg : Continuous g)
    (T : ℝ≥0) (X : ℝ≥0 → Ω → Fin r → ℝ) (hXm : ∀ t, AEMeasurable (X t) P)
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    AEMeasurable (fun ω => uniformEulerPathMinimum g T (fun t => X t ω)) P := by
  let F (n : ℕ) (ω : Ω) := Finset.univ.inf' Finset.univ_nonempty
    (fun i : Fin (n + 2) => g (X (uniformEulerTimes T n i) ω))
  have hF (n : ℕ) : AEMeasurable (F n) P := by
    have h : Continuous (fun z : Fin (n + 2) → Fin r → ℝ => Finset.univ.inf' Finset.univ_nonempty
        (fun i => g (z i))) := Continuous.finset_inf'_apply _ (fun i _ => hg.comp (continuous_apply i))
    exact h.measurable.comp_aemeasurable (AEMeasurable.of_eval fun i => hXm (uniformEulerTimes T n i))
  apply aemeasurable_of_tendsto_metrizable_ae' hF
  filter_upwards [hX] with ω hω
  let f (s : ℝ) := g (X s.toNNReal ω)
  have hf : Continuous f := hg.comp (hω.comp continuous_real_toNNReal)
  obtain ⟨a, ha, hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (NNReal.coe_nonneg T)) hf.continuousOn
  have hInf : uniformEulerPathMinimum g T (fun t => X t ω) = f a := IsLeast.csInf_eq
    ⟨⟨a, ha, rfl⟩, fun _ ⟨s, hs, hsa⟩ => hsa ▸ (isMinOn_iff.mp hMin) s hs⟩
  rw [hInf]
  apply tendsto_uniformItoTime_sampled_min hf.continuousOn ha hMin
  exact fun _ h => Eventually.of_forall fun n i => by simp [f, uniformEulerTimes, h.le]

private theorem tendsto_strictSensorCutoff (s : ℝ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (min 1 ((n : ℝ) * s))) atTop
      (𝓝 (if 0 < s then (1 : ℝ≥0∞) else 0)) := by
  by_cases hs : 0 < s
  · rw [ite_eq_left hs]
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / s)
    have hNs : 1 ≤ (N : ℝ) * s := (div_le_iff₀ hs).mp hN
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hMul := mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ n by exact_mod_cast hn) hs.le
    simp only [min_eq_left (hNs.trans hMul), ENNReal.ofReal_one]
  · rw [ite_eq_right hs]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    exact (ENNReal.ofReal_eq_zero.mpr ((min_le_right _ _).trans
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt hs)))).symm

/-- The continuous-time comparison for strict survival, with the same
terminal observable on the two processes. A positive sensor minimum
enforces the state constraint throughout the whole closed time interval. -/
theorem lintegral_brownianEuler_strict_survival_comparison {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hInd : iIndepFun (fun (j : Fin r) ω s => B j s ω) P)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (x : Fin r → ℝ) {T : ℝ≥0} (hT : 0 < T)
    (Y : ℝ≥0 → Ω → Fin r → ℝ) (hYM : ∀ t, AEMeasurable (Y t) P)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hEq : ∀ᵐ ω ∂P, Y 0 ω = x ∧ ∀ i s t, s ≤ t → t ≤ T →
      Y t ω i - Y s ω i = B i t ω - B i s ω + ∫ q in (s : ℝ)..(t : ℝ), β (Y q.toNNReal ω i))
    {g : (Fin r → ℝ) → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {H : (Fin r → ℝ) → ℝ≥0∞} (hH : Continuous H) {C : ℝ≥0} (hHC : ∀ a, H a ≤ (C : ℝ≥0∞)) :
    let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := x i + B i t ω - B i 0 ω
    (∫⁻ ω, (∏ i, brownianReferenceLikelihood L M T (B i) ω) *
      (if 0 < uniformEulerPathMinimum g T (fun t => Z t ω) then H (Z T ω) else 0) ∂P) ≤
      ∫⁻ ω, (if 0 < uniformEulerPathMinimum g T (fun t => Y t ω) then H (Y T ω) else 0) ∂P := by
  let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := x i + B i t ω - B i 0 ω
  let W (ω : Ω) := ∏ i, brownianReferenceLikelihood L M T (B i) ω
  let ψ (n : ℕ) (s : ℝ) := ENNReal.ofReal (min 1 ((n : ℝ) * s))
  have hψ (n : ℕ) : Continuous (ψ n) := ENNReal.continuous_ofReal.comp
    (continuous_const.min (continuous_const.mul continuous_id))
  have hψ1 (n : ℕ) (s : ℝ) : ψ n s ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hBm (j : Fin r) (t : ℝ≥0) : Measurable (B j t) := ((hBa j t).mono (ℱ.le t)).measurable
  have hZM (t : ℝ≥0) : AEMeasurable (Z t) P :=
    (Measurable.of_eval fun j => (measurable_const.add (hBm j t)).sub (hBm j 0)).aemeasurable
  have hZ : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) :=
    (ae_all_iff.mpr (fun j => (hB j).cont)).mono fun _ h =>
      continuous_pi fun j => (continuous_const.add (h j)).sub continuous_const
  have hWm : Measurable W := by
    apply Finset.univ.measurable_prod
    intro j _
    have hAbs := continuous_abs.measurable.comp ((hBm j T).sub (hBm j 0))
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((measurable_const.mul hAbs).sub_const ((L : ℝ) * (T : ℝ))).sub_const ((M : ℝ)^2/2*(T : ℝ))))
  have hW1 (ω : Ω) : W ω ≤ 1 := by
    apply Finset.prod_le_one
    intro j _
    unfold brownianReferenceLikelihood
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
    have h1 : 0 ≤ (M : ℝ) * |B j T ω - B j 0 ω| := by positivity
    have h2 : 0 ≤ (L : ℝ) * (T : ℝ) := by positivity
    have h3 : 0 ≤ (M : ℝ)^2 / 2 * (T : ℝ) := by positivity
    linarith only [h1,h2,h3]
  have hLim (X : ℝ≥0 → Ω → Fin r → ℝ) (hXM : ∀ t, AEMeasurable (X t) P)
      (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (w : Ω → ℝ≥0∞) (hw : AEMeasurable w P)
      (hw1 : ∀ ω, w ω ≤ 1) :
      Tendsto (fun n => ∫⁻ ω, w ω * (ψ n (uniformEulerPathMinimum g T (fun t => X t ω)) * H (X T ω)) ∂P)
        atTop (𝓝 (∫⁻ ω, w ω * (if 0 < uniformEulerPathMinimum g T (fun t => X t ω) then H (X T ω) else 0) ∂P)) := by
    have hMin := aemeasurable_uniformEulerPathMinimum hg.continuous T X hXM hX
    have hXm := hH.measurable.comp_aemeasurable (hXM T)
    apply tendsto_lintegral_of_dominated_convergence' (fun _ => (C : ℝ≥0∞))
    · intro n
      exact hw.mul (((hψ n).measurable.comp_aemeasurable hMin).mul hXm)
    · intro n
      exact ae_of_all _ fun ω => (mul_le_mul' (hw1 ω)
        (mul_le_mul' (hψ1 n _) (hHC _))).trans_eq (by simp)
    · simp
    · exact ae_of_all _ fun ω => by
        have hA := ENNReal.Tendsto.mul_const
          (tendsto_strictSensorCutoff (uniformEulerPathMinimum g T (fun t => X t ω)))
          (Or.inr (ne_top_of_le_ne_top ENNReal.coe_ne_top (hHC (X T ω))))
        have hB := ENNReal.Tendsto.const_mul hA (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (hw1 ω)))
        simpa only [ψ, ite_mul, one_mul, zero_mul] using hB
  have hL := hLim Z hZM hZ W hWm.aemeasurable hW1
  have hR := hLim Y hYM hY (fun _ => 1) aemeasurable_const (fun _ => le_rfl)
  apply le_of_tendsto_of_tendsto hL (by simpa only [one_mul] using hR)
  exact Eventually.of_forall fun n => lintegral_brownianEuler_minimum_test_comparison hB ℱ hBa hind hInd
    hβ hM x hT Y hY hEq hg (hψ n) (hψ1 n) hH hHC

end InterlacingDiffusions.Stochastic.ScalarStartLaw
