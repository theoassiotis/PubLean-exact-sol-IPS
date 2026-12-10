module

public import InfiniteDyson.Particles
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.Linarith

/-! Checked elementary inputs for the finite-driver calculus behind
Assiotis–Li, Lemma 8.22. The Brownian restriction has precisely the driver
hypothesis shapes of the continuous finite-driver product rule. No stochastic
integral construction or external project is imported here. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration Time m} {B : Particles Ω}

/-- Each driver of the Brownian family is strongly adapted to the common past. -/
theorem BrownianFamily.stronglyAdapted (hB : BrownianFamily P F B) (i : ℤ) :
    StronglyAdapted F (B i) :=
  (hB.1 i).2.stronglyAdapted

/-- A scalar increment is independent of the common past, as needed in
finite-driver calculus for Lemma 8.22. -/
theorem BrownianFamily.increment_indep_past (hB : BrownianFamily P F B)
    (i : ℤ) (s t : Time) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (F s) P := by
  apply indep_of_indep_of_le_left (hB.2.2 s t hst).symm
  exact MeasurableSpace.comap_le_comap_of_eq_comp
    (fun f : ℤ → ℝ => f i) (measurable_pi_apply i) rfl

/-- Distinct driver increments are independent, by restriction of the
independent full Brownian paths in Lemma 8.22. -/
theorem BrownianFamily.increments_indep (hB : BrownianFamily P F B)
    {i j : ℤ} (hij : i ≠ j) (s t : Time) :
    IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P := by
  exact (hB.2.1.indepFun hij).comp
    ((measurable_pi_apply t).sub (measurable_pi_apply s))
    ((measurable_pi_apply t).sub (measurable_pi_apply s))

/-- A pair of increments is jointly independent of the common past. This
is stronger than the distinct-index hypothesis of the finite-driver product rule. -/
theorem BrownianFamily.pair_increment_indep_past (hB : BrownianFamily P F B)
    (i j : ℤ) (s t : Time) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (F s) P := by
  apply indep_of_indep_of_le_left (hB.2.2 s t hst).symm
  exact MeasurableSpace.comap_le_comap_of_eq_comp
    (fun f : ℤ → ℝ => (f i, f j))
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) rfl

/-- Restriction to the finite subtype `I`, with the exact driver hypothesis
shapes of `continuous_finite_driver_product_ito`. This proves the driver inputs
for Lemma 8.22 without adopting that external calculus theorem. -/
theorem BrownianFamily.finite_driver_inputs (hB : BrownianFamily P F B) (I : Finset ℤ) :
    (∀ j : I, IsBrownianReal (B j) P) ∧
    (∀ j : I, StronglyAdapted F (B j)) ∧
    (∀ (j : I) s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (F s) P) ∧
    (∀ i j : I, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P) ∧
    (∀ i j : I, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (F s) P) := by
  refine ⟨fun j => (hB.1 j).1, fun j => hB.stronglyAdapted j,
    fun j s t hst => hB.increment_indep_past j s t hst, ?_, ?_⟩
  · intro i j hij s t _
    exact hB.increments_indep (fun he => hij (Subtype.ext he)) s t
  · intro i j _ s t hst
    exact hB.pair_increment_indep_past i j s t hst

/-- The finite Dyson drift is continuous along continuous strictly ordered
paths, the elementary finite-dimensional input used in Lemma 8.22. -/
theorem continuous_finiteDrift (I : Finset ℤ) (X : Time → ℤ → ℝ)
    (hc : ∀ i ∈ I, Continuous (fun t => X t i))
    (ho : ∀ t i j, i ∈ I → j ∈ I → i < j → X t i < X t j)
    {i : ℤ} (hi : i ∈ I) : Continuous (fun t => finiteDrift I (X t) i) := by
  classical
  apply continuous_finsetSum
  intro j hj
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hjI : j ∈ I := Finset.mem_of_mem_erase hj
  apply ((hc i hi).sub (hc j hjI)).inv₀
  intro t
  apply sub_ne_zero.mpr
  rcases lt_or_gt_of_ne (Ne.symm hji) with hij | hij
  · exact ne_of_lt (ho t i j hi hjI hij)
  · exact ne_of_gt (ho t j i hjI hi hij)

/-- Every finite-solution state coordinate is strongly adapted, matching
the state hypotheses of finite-driver calculus in Lemma 8.22. -/
theorem FiniteDysonSolution.stronglyAdapted {β : ℝ} {I : Finset ℤ}
    {x : ℤ → ℝ} {X : Particles Ω} (hX : FiniteDysonSolution P F B β I x X)
    {i : ℤ} (hi : i ∈ I) : StronglyAdapted F (X i) :=
  (hX.1 i hi).stronglyAdapted

/-- Almost surely, all real-endpoint drift integrals exist simultaneously,
including the clamping convention required in finite-driver calculus. -/
theorem FiniteDysonSolution.ae_intervalIntegrable_drift {β : ℝ} {I : Finset ℤ}
    {x : ℤ → ℝ} {X : Particles Ω} (hX : FiniteDysonSolution P F B β I x X) :
    ∀ᵐ ω ∂P, ∀ i ∈ I, ∀ s t : ℝ,
      IntervalIntegrable (fun r : ℝ => β / 2 *
        finiteDrift I (fun j => X j (Real.toNNReal r) ω) i) volume s t := by
  filter_upwards [hX.2] with ω hω
  intro i hi s t
  have hc := continuous_finiteDrift I (fun u j => X j u ω) hω.1 hω.2.1 hi
  exact ((hc.comp continuous_real_toNNReal).const_mul (β / 2)).intervalIntegrable s t

/-- The finite SDE residual is the Brownian increment, simultaneously for
all active labels and times. This is the elementary residual bridge for Lemma 8.22. -/
theorem FiniteDysonSolution.ae_drift_residual {β : ℝ} {I : Finset ℤ}
    {x : ℤ → ℝ} {X : Particles Ω} (hX : FiniteDysonSolution P F B β I x X) :
    ∀ᵐ ω ∂P, ∀ i ∈ I, ∀ T : Time,
      X i T ω - X i 0 ω -
        (∫ r in (0 : ℝ)..(T : ℝ), β / 2 *
          finiteDrift I (fun j => X j (Real.toNNReal r) ω) i) = B i T ω - B i 0 ω := by
  filter_upwards [hX.2] with ω hω
  intro i hi T
  have hzero := (hω.2.2 i hi 0).2
  have htime := (hω.2.2 i hi T).2
  simp only [NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, add_zero] at hzero
  rw [intervalIntegral.integral_const_mul]
  linarith

/-- The same residual with the `Ioc` integral used in the continuous
finite-driver product rule. No Brownian integral construction is assumed. -/
theorem FiniteDysonSolution.ae_drift_residual_Ioc {β : ℝ} {I : Finset ℤ}
    {x : ℤ → ℝ} {X : Particles Ω} (hX : FiniteDysonSolution P F B β I x X) :
    ∀ᵐ ω ∂P, ∀ i ∈ I, ∀ T : Time,
      X i T ω - X i 0 ω -
        (∫ r in Ioc (0 : ℝ) (T : ℝ), β / 2 *
          finiteDrift I (fun j => X j (Real.toNNReal r) ω) i) = B i T ω - B i 0 ω := by
  filter_upwards [hX.ae_drift_residual] with ω hω
  intro i hi T
  simpa only [intervalIntegral.integral_of_le T.coe_nonneg] using hω i hi T

end
end InfiniteDyson
