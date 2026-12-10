module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.KernelL2Average
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeAveragePoisson
import Mathlib.Tactic

/-! The generator of the normalized actual time average is the actual
difference quotient of two rows. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

include hNull hc hk in
theorem normalized_actualTimeAverage_generator
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, ‖g y‖ ≤ C)
    {t h : ℝ} (ht : 0 < t) (hh : 0 < h) :
    let A (r x : ℝ) := ∫ y, g y ∂F.realTimeKernel R r.toNNReal x
    let U (x : ℝ) := (∫ r in Ioc t (t+h), A r x) / h
    ContDiffOn ℝ 2 U I ∧ EqOn (scalarDiffusionGenerator a b U)
      (fun x => (A (t+h) x - A t x) / h) I := by
  let A (r x : ℝ) := ∫ y, g y ∂F.realTimeKernel R r.toNNReal x
  let V (x : ℝ) := ∫ r in Ioc t (t+h), A r x
  have hst : t.toNNReal ≤ (t+h).toNNReal := Real.toNNReal_mono (le_add_of_nonneg_right hh.le)
  have hPois := F.timeAverage_realTimeKernel_poisson R hNull
    hc hk g hg C hC hG (Real.toNNReal_pos.mpr ht) hst
  simp only [Real.coe_toNNReal _ ht.le, Real.coe_toNNReal _ (add_nonneg ht.le hh.le)] at hPois
  refine ⟨hPois.1.div_const h, ?_⟩
  have hDeriv : deriv (fun x => V x / h) = fun x => deriv V x / h :=
    funext fun _ => deriv_div_const h
  intro x hx
  change scalarDiffusionGenerator a b (fun x => V x / h) x = _
  rw [scalarDiffusionGenerator, hDeriv, deriv_div_const, ← mul_div_assoc, ← mul_div_assoc,
    ← add_div, ← scalarDiffusionGenerator, hPois.2 hx]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
