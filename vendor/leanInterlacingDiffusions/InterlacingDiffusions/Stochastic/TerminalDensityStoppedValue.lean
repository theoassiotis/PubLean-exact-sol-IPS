module

public import InterlacingDiffusions.Stochastic.FiniteHorizonBayesMartingale
public import LaguerreEvolution.Internal.CountableStoppingApproximation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Transfer a bounded continuous adapted endpoint observation at an
actual bounded stopping time to the terminal martingale density. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- For bounded continuous weight and observation, the true random
endpoint can be integrated using the weight at that same stopping time.
The proof uses the original filtration and capped countable upper grids. -/
theorem integral_stoppedValue_terminalDensity_eq_integral_weighted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} (W f : ℝ≥0 → Ω → ℝ) (hW : Martingale W ℱ P)
    (hf : IsStronglyProgressive ℱ f)
    (hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω))
    (hfc : ∀ᵐ ω ∂P, Continuous (fun t => f t ω))
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) (hWT : 0 ≤ᵐ[P] W T)
    (M C : ℝ≥0)
    (hM : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖W t ω‖ ≤ (M : ℝ))
    (hC : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖f t ω‖ ≤ (C : ℝ)) :
    (∫ ω, f (ρ ω) ω ∂P.withDensity (fun ω => ENNReal.ofReal (W T ω))) =
      ∫ ω, W (ρ ω) ω*f (ρ ω) ω ∂P := by
  let Q := P.withDensity (fun ω => ENNReal.ofReal (W T ω))
  have hQabs : Q ≪ P := withDensity_absolutelyContinuous _ _
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal (hW.integrable T) hWT]
    exact ENNReal.ofReal_ne_top)
  let r (n : ℕ) (ω : Ω) := min (upwardTimeGrid n (ρ ω)) T
  let τ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := r n ω
  have hτ (n : ℕ) : IsStoppingTime ℱ (τ n) := by
    have h := (upwardTimeGrid_isStoppingTime ℱ ρ hρ n).min_const T
    simpa only [τ,r,WithTop.coe_min] using h
  have hrT (n : ℕ) (ω : Ω) : r n ω ≤ T := min_le_right _ _
  have hτT (n : ℕ) (ω : Ω) : τ n ω ≤ T := WithTop.coe_le_coe.mpr (hrT n ω)
  have hCount (n : ℕ) : (range (τ n)).Countable := by
    apply (countable_range (fun j : ℕ =>
      ((min ((j : ℝ≥0)/((n : ℝ≥0)+1)) T : ℝ≥0) : WithTop ℝ≥0))).mono
    rintro a ⟨ω,rfl⟩
    exact ⟨Nat.ceil (((n : ℝ≥0)+1)*(ρ ω)),rfl⟩
  have hrLim (ω : Ω) : Tendsto (fun n => r n ω) atTop (𝓝 (ρ ω)) := by
    simpa only [r,min_eq_left (hρT ω)] using (upwardTimeGrid_tendsto (ρ ω)).min
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T))
  have hFmeas (n : ℕ) : StronglyMeasurable[(hτ n).measurableSpace] (fun ω => f (r n ω) ω) := by
    have h : Measurable[(hτ n).measurableSpace] (stoppedValue f (τ n)) :=
      measurable_stoppedValue hf (hτ n)
    have he : stoppedValue f (τ n) = fun ω => f (r n ω) ω := by
      funext ω
      simp only [stoppedValue,τ,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
    rw [he] at h
    exact h.stronglyMeasurable
  have hTop (n : ℕ) : (hτ n).measurableSpace ≤ mΩ :=
    (hτ n).measurableSpace_le_of_le (hτT n)
  have hWeight (n : ℕ) : (fun ω => W (r n ω) ω) =ᵐ[P] P[W T | (hτ n).measurableSpace] := by
    have he := hW.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hτ n) (hτT n) (hCount n)
    have h : stoppedValue W (τ n) = fun ω => W (r n ω) ω := by
      funext ω
      simp only [stoppedValue,τ,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
    rwa [h] at he
  have hfB (n : ℕ) : ∀ᵐ ω ∂P, ‖f (r n ω) ω‖ ≤ (C : ℝ) :=
    hC.mono fun ω hω => hω (r n ω) (hrT n ω)
  have hEq (n : ℕ) : (∫ ω, f (r n ω) ω ∂Q) = ∫ ω, W (r n ω) ω*f (r n ω) ω ∂P := by
    have hWTm : Measurable (W T) := ((hW.stronglyMeasurable T).mono (ℱ.le T)).measurable
    have hProd : Integrable (W T * fun ω => f (r n ω) ω) P :=
      (hW.integrable T).mul_bdd ((hFmeas n).mono (hTop n)).aestronglyMeasurable (hfB n)
    have hCE := condExp_mul_of_stronglyMeasurable_right (hFmeas n) hProd (hW.integrable T)
    change (∫ ω, f (r n ω) ω ∂P.withDensity (fun ω => ENNReal.ofReal (W T ω))) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ hWTm.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    calc
      _ = ∫ ω, (W T * fun q => f (r n q) q) ω ∂P := by
        apply integral_congr_ae
        filter_upwards [hWT] with ω hω
        rw [ENNReal.toReal_ofReal hω]
        rfl
      _ = ∫ ω, P[W T * (fun q => f (r n q) q) | (hτ n).measurableSpace] ω ∂P :=
        (integral_condExp (hTop n)).symm
      _ = _ := integral_congr_ae (hCE.trans ((hWeight n).symm.mul EventuallyEq.rfl))
  have hLeft : Tendsto (fun n => ∫ ω, f (r n ω) ω ∂Q) atTop (𝓝 (∫ ω, f (ρ ω) ω ∂Q)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ))
      (fun n => ((hFmeas n).mono (hTop n)).aestronglyMeasurable) (integrable_const _)
      (fun n => hQabs.ae_le (hfB n))
    filter_upwards [hQabs.ae_le hfc] with ω hc
    exact (hc.tendsto _).comp (hrLim ω)
  have hRight : Tendsto (fun n => ∫ ω, W (r n ω) ω*f (r n ω) ω ∂P) atTop
      (𝓝 (∫ ω, W (ρ ω) ω*f (ρ ω) ω ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (M : ℝ)*(C : ℝ)) ?_
      (integrable_const _) ?_ ?_
    · intro n
      exact (((stronglyMeasurable_condExp.mono (hTop n)).aestronglyMeasurable).congr (hWeight n).symm).mul
        ((hFmeas n).mono (hTop n)).aestronglyMeasurable
    · intro n
      filter_upwards [hM,hfB n] with ω hω hfw
      rw [norm_mul]
      exact mul_le_mul (hω _ (hrT n ω)) hfw (norm_nonneg _) M.coe_nonneg
    · filter_upwards [hWc,hfc] with ω hw hfω
      exact ((hw.tendsto _).comp (hrLim ω)).mul ((hfω.tendsto _).comp (hrLim ω))
  exact tendsto_nhds_unique hLeft (hRight.congr' (Eventually.of_forall fun n => (hEq n).symm))

/-- For a bounded observation measurable at the stopping time, the
terminal density can be evaluated at that stopping time. The weight
needs only right continuity at the actual stopped endpoint, and may
be unbounded or discontinuous elsewhere. -/
theorem integral_terminalDensity_eq_weight_at_rightContinuous_stop
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} (W : ℝ≥0 → Ω → ℝ) (hW : Martingale W ℱ P)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) (hWT : 0 ≤ᵐ[P] W T)
    (hCont : ∀ᵐ ω ∂P, ContinuousWithinAt (fun t => W t ω) (Ici (ρ ω)) (ρ ω))
    (f : Ω → ℝ) (hf : StronglyMeasurable[hρ.measurableSpace] f)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂P, ‖f ω‖ ≤ (C : ℝ)) :
    (∫ ω, f ω ∂P.withDensity (fun ω => ENNReal.ofReal (W T ω))) =
      ∫ ω, W (ρ ω) ω*f ω ∂P := by
  let r (n : ℕ) (ω : Ω) := min (upwardTimeGrid n (ρ ω)) T
  let τ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := r n ω
  have hτ (n : ℕ) : IsStoppingTime ℱ (τ n) := by
    simpa only [τ,r,WithTop.coe_min] using (upwardTimeGrid_isStoppingTime ℱ ρ hρ n).min_const T
  have hτT (n : ℕ) (ω : Ω) : τ n ω ≤ T := WithTop.coe_le_coe.mpr (min_le_right _ _)
  have hCount (n : ℕ) : (range (τ n)).Countable := by
    apply (countable_range (fun j : ℕ =>
      ((min ((j : ℝ≥0)/((n : ℝ≥0)+1)) T : ℝ≥0) : WithTop ℝ≥0))).mono
    rintro a ⟨ω,rfl⟩
    exact ⟨Nat.ceil (((n : ℝ≥0)+1)*(ρ ω)),rfl⟩
  have hLR (n : ℕ) (ω : Ω) : ρ ω ≤ r n ω :=
    le_min (upwardTimeGrid_bounds n (ρ ω)).1 (hρT ω)
  have hτA (n : ℕ) : hρ.measurableSpace ≤ (hτ n).measurableSpace :=
    hρ.measurableSpace_mono (hτ n) (fun ω => WithTop.coe_le_coe.mpr (hLR n ω))
  have hτM (n : ℕ) : (hτ n).measurableSpace ≤ mΩ := (hτ n).measurableSpace_le_of_le (hτT n)
  have hfm : AEStronglyMeasurable f P := (hf.mono ((hτA 0).trans (hτM 0))).aestronglyMeasurable
  have hRL (ω : Ω) : Tendsto (fun n => r n ω) atTop (𝓝[Ici (ρ ω)] (ρ ω)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall fun n => hLR n ω⟩
    simpa only [r,min_eq_left (hρT ω)] using (upwardTimeGrid_tendsto (ρ ω)).min
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T))
  let G (n : ℕ) := stoppedValue W (τ n)
  let g (ω : Ω) := W (ρ ω) ω
  have hRead (n : ℕ) (ω : Ω) : G n ω = W (r n ω) ω := by
    simp only [G,stoppedValue,τ,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  have hLim : ∀ᵐ ω ∂P, Tendsto (fun n => G n ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hCont] with ω hω
    simp only [hRead]
    exact (show Tendsto (fun t => W t ω) (𝓝[Ici (ρ ω)] (ρ ω)) (𝓝 (W (ρ ω) ω))
      from hω).comp (hRL ω)
  obtain ⟨hgI,hgLim,_⟩ := bounded_countable_stopped_limit ℱ W hW τ hτ T hτT hCount g hLim
  have hGI (n : ℕ) : Integrable (G n) P :=
    bounded_countable_stopped_integrable ℱ W hW (τ n) (hτ n) T (hτT n) (hCount n)
  have hComm (n : ℕ) : (∫ ω, f ω ∂P.withDensity (fun ω => ENNReal.ofReal (W T ω))) =
      ∫ ω, G n ω*f ω ∂P := by
    have hWTm : Measurable (W T) := ((hW.stronglyMeasurable T).mono (ℱ.le T)).measurable
    have hProd : Integrable (W T*f) P := (hW.integrable T).mul_bdd hfm hC
    have hCE := condExp_mul_of_stronglyMeasurable_right (hf.mono (hτA n)) hProd (hW.integrable T)
    have hWeight := hW.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hτ n) (hτT n) (hCount n)
    rw [integral_withDensity_eq_integral_toReal_smul₀ hWTm.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    calc
      _ = ∫ ω, (W T*f) ω ∂P := by
        apply integral_congr_ae
        filter_upwards [hWT] with ω hω
        rw [ENNReal.toReal_ofReal hω]
        rfl
      _ = ∫ ω, P[W T*f | (hτ n).measurableSpace] ω ∂P := (integral_condExp (hτM n)).symm
      _ = _ := integral_congr_ae (hCE.trans (hWeight.symm.mul EventuallyEq.rfl))
  have hNorm (n : ℕ) : eLpNorm (G n*f-g*f) 1 P ≤ C • eLpNorm (G n-g) 1 P := by
    apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (((hGI n).aestronglyMeasurable.mul hfm).sub (hgI.aestronglyMeasurable.mul hfm))
    filter_upwards [hC] with ω hω
    rw [Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,Pi.sub_apply,← sub_mul,nnnorm_mul, mul_comm (‖G n ω-g ω‖₊)]
    gcongr
    exact_mod_cast hω
  have hgC : Tendsto (fun n => C • eLpNorm (G n-g) 1 P) atTop (𝓝 0) := by
    simpa only [ENNReal.smul_def,smul_eq_mul,mul_zero] using ENNReal.Tendsto.const_mul hgLim
      (Or.inr ENNReal.coe_ne_top)
  have hLC : Tendsto (fun n => eLpNorm (G n*f-g*f) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgC (fun _ => zero_le) hNorm
  have hEnd := tendsto_integral_of_L1' (g*f) (Eventually.of_forall fun n => (hGI n).mul_bdd hfm hC) hLC
  have hSame : Tendsto (fun n => ∫ ω, (G n*f) ω ∂P) atTop
      (𝓝 (∫ ω, f ω ∂P.withDensity (fun ω => ENNReal.ofReal (W T ω)))) :=
    tendsto_const_nhds.congr' (Eventually.of_forall hComm)
  exact tendsto_nhds_unique hSame hEnd

end InterlacingDiffusions.Stochastic
