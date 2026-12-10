module

public import LaguerreEvolution.Internal.BoundedLipschitzVectorGlobalSDE
public import MatrixBougerol.ContinuousPredictableL2
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntrancePushesIto

/-! The checked bounded-Lipschitz vector SDE produces the additive equation
with the literal supplied Brownian increments in every coordinate. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal MatrixBougerol.ContinuousPredictableL2
open scoped NNReal Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A bounded Lipschitz additive drift has a global solution on the given
Brownian basis, with the exact additive equation simultaneously for all
pairs of times. -/
theorem exists_bounded_brownian_additive_equation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (x : Fin r → ℝ) :
    ∃ Y : ℝ≥0 → Ω → Fin r → ℝ,
      StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
      ∀ᵐ ω ∂P, Y 0 ω = x ∧ ∀ i s t, s ≤ t →
        Y t ω i - Y s ω i = B i t ω - B i s ω + ∫ q in (s : ℝ)..(t : ℝ), β (Y q.toNNReal ω i) := by
  let b (z : Fin r → ℝ) (i : Fin r) := β (z i)
  let σ (_ : Fin r → ℝ) (_ : Fin r) : ℝ := 1
  have hLipCoord (i : Fin r) : LipschitzWith 1 (fun z : Fin r → ℝ => z i) := by
    apply LipschitzWith.of_dist_le_mul
    intro z z'
    simpa only [NNReal.coe_one, one_mul] using (dist_pi_le_iff dist_nonneg).1 le_rfl i
  have hbL (i : Fin r) : LipschitzWith L (fun z => b z i) := by
    simpa only [mul_one, Function.comp_def] using hβ.comp (hLipCoord i)
  have hσL (i : Fin r) : LipschitzWith 0 (fun z => σ z i) := LipschitzWith.const _
  have hbC (z : Fin r → ℝ) (i : Fin r) : ‖b z i‖ ≤ (M : ℝ) := by simpa only [Real.norm_eq_abs] using hM (z i)
  have hσC (z : Fin r → ℝ) (i : Fin r) : ‖σ z i‖ ≤ ((1 : ℝ≥0) : ℝ) := by simp [σ]
  obtain ⟨Y,J,hYa,hYc,_,hY0,_,hJc,hJC,hRec,_,_⟩ := exists_bounded_lipschitz_vector_global_sde
    r B hB ℱ hBa hind b σ L 0 hbL hσL M 1 hbC hσC (fun _ => x) stronglyMeasurable_const
    (fun i => memLp_const (x i))
  have hJ (i : Fin r) (T : ℝ≥0) : (fun ω => J T ω i) =ᵐ[P] (fun ω => B i T ω - B i 0 ω) := by
    let U : ℝ≥0 → Ω → ℝ := fun _ _ => 1
    let hUa : StronglyAdapted ℱ U := fun _ => stronglyMeasurable_const
    let hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) := Eventually.of_forall fun _ => continuous_const
    obtain ⟨G,hG,hJG⟩ := (hJC i).2.2.1 T
    have hGU : (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand U T := hG
    have hp : MemLp (horizonIntegrand U T) 2 (volume.prod P) := (Lp.memLp G.val).ae_eq hGU
    let H := continuousPredictableL2Input ℱ U hUa hUc T hp
    have hGH : G = H := Subtype.ext (Lp.ext (hGU.trans (continuousPredictableL2Input_coeFn ℱ U hUa hUc T hp).symm))
    rw [hGH] at hJG
    exact hJG.trans ((continuousLocalIto_terminal_of_memLp (hB i) ℱ (hBa i) (hind i) U hUa hUc T hp).symm.trans
      (continuousLocalIto_one_eq_increment (hB i) (hBa i) (hind i) T))
  have hJA (i : Fin r) : ∀ᵐ ω ∂P, ∀ t, J t ω i = B i t ω - B i 0 ω :=
    continuous_process_indistinguishable (fun t ω => J t ω i) (fun t ω => B i t ω - B i 0 ω)
      (hJc.mono fun _ h => (continuous_apply i).comp h) ((hB i).cont.mono fun _ h => h.sub continuous_const)
      (fun t => hJ i t)
  refine ⟨Y,hYa,hYc,?_⟩
  filter_upwards [hYc,hY0,hRec,ae_all_iff.mpr hJA] with ω hc h0 hω hJω
  refine ⟨h0,?_⟩
  intro i s t hst
  have hCont : Continuous (fun q : ℝ => β (Y q.toNNReal ω i)) :=
    hβ.continuous.comp ((continuous_apply i).comp (hc.comp continuous_real_toNNReal))
  rw [← intervalIntegral.integral_interval_sub_left (hCont.intervalIntegrable 0 (t : ℝ))
    (hCont.intervalIntegrable 0 (s : ℝ)), intervalIntegral.integral_of_le s.coe_nonneg,
    intervalIntegral.integral_of_le t.coe_nonneg]
  have hs := hω s i
  have ht := hω t i
  rw [hJω i s] at hs
  rw [hJω i t] at ht
  dsimp only [b] at hs ht
  linarith only [hs,ht]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
