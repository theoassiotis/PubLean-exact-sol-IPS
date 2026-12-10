module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Conditional integral equalities survive dominated cutoff limits.
The two terminal limits may be specified by separate killed-test arguments. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A zero cutoff increment on a fixed event remains zero after passing
to two dominated, possibly killed, limits. The event itself may be any
set. The cutoff proof supplies its conditional measurability separately. -/
theorem setIntegral_eq_of_dominated_cutoff_limits
    (A : Set Ω) (X Y : ℕ → Ω → ℝ) (x y bound : Ω → ℝ)
    (hX : ∀ n, AEStronglyMeasurable (X n) P)
    (hY : ∀ n, AEStronglyMeasurable (Y n) P)
    (hb : Integrable bound P)
    (hB : ∀ n, ∀ᵐ ω ∂P, ‖X n ω‖ ≤ bound ω ∧ ‖Y n ω‖ ≤ bound ω)
    (hx : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (x ω)))
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (y ω)))
    (hMean : ∀ n, (∫ ω in A, X n ω-Y n ω ∂P) = 0) :
    Integrable x P ∧ Integrable y P ∧ (∫ ω in A, x ω ∂P) = ∫ ω in A, y ω ∂P := by
  have iX (n) := hb.mono' (hX n) ((hB n).mono (fun _ h => h.1))
  have iY (n) := hb.mono' (hY n) ((hB n).mono (fun _ h => h.2))
  have ix : Integrable x P :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop hX hx,
      hasFiniteIntegral_of_dominated_convergence hb.2 (fun n => (hB n).mono (fun _ h => h.1)) hx⟩
  have iy : Integrable y P :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop hY hy,
      hasFiniteIntegral_of_dominated_convergence hb.2 (fun n => (hB n).mono (fun _ h => h.2)) hy⟩
  have hEq (n : ℕ) : (∫ ω in A, X n ω ∂P) = ∫ ω in A, Y n ω ∂P := by
    have h := hMean n
    rw [integral_sub (iX n).integrableOn (iY n).integrableOn,sub_eq_zero] at h
    exact h
  have hlimX := tendsto_integral_of_dominated_convergence bound
    (fun n => (hX n).restrict (s := A)) hb.integrableOn
    (fun n => ae_restrict_of_ae ((hB n).mono (fun _ h => h.1))) (ae_restrict_of_ae hx)
  have hlimY := tendsto_integral_of_dominated_convergence bound
    (fun n => (hY n).restrict (s := A)) hb.integrableOn
    (fun n => ae_restrict_of_ae ((hB n).mono (fun _ h => h.2))) (ae_restrict_of_ae hy)
  simp_rw [hEq] at hlimX
  exact ⟨ix,iy,tendsto_nhds_unique hlimX hlimY⟩

/-- When only the integrability of cutoff increments is needed, taking
their dominated limit gives the same zero-integral statement. -/
theorem setIntegral_sub_eq_zero_of_dominated_cutoff_increments
    (A : Set Ω) (X Y : ℕ → Ω → ℝ) (x y bound : Ω → ℝ)
    (hI : ∀ n, Integrable (fun ω => X n ω-Y n ω) P)
    (hb : Integrable bound P)
    (hB : ∀ n, ∀ᵐ ω ∂P, ‖X n ω-Y n ω‖ ≤ bound ω)
    (hx : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (x ω)))
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (y ω)))
    (hMean : ∀ n, (∫ ω in A, X n ω-Y n ω ∂P) = 0) :
    Integrable (fun ω => x ω-y ω) P ∧ (∫ ω in A, x ω-y ω ∂P) = 0 := by
  have hL : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω-Y n ω) atTop (𝓝 (x ω-y ω)) :=
    (hx.and hy).mono (fun _ h => h.1.sub h.2)
  have hi : Integrable (fun ω => x ω-y ω) P :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hI n).1) hL,
      hasFiniteIntegral_of_dominated_convergence hb.2 hB hL⟩
  have hlim := tendsto_integral_of_dominated_convergence bound
    (fun n => (hI n).1.restrict (s := A)) hb.integrableOn
    (fun n => ae_restrict_of_ae (hB n)) (ae_restrict_of_ae hL)
  simp_rw [hMean] at hlim
  exact ⟨hi,(tendsto_nhds_unique tendsto_const_nhds hlim).symm⟩

end InterlacingDiffusions.Stochastic
