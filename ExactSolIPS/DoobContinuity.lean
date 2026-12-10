module

public import ExactSolIPS.DoobTilt
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace ExactSolIPS

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Scheffé's lemma in the constant-mass case. The minimum with the limiting
density supplies domination, so a common pointwise majorant for the whole
family is unnecessary. -/
theorem tendsto_integral_abs_sub_of_constant_mass {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → α → ℝ} {g : α → ℝ} (hg : Integrable g μ) (hg0 : 0 ≤ᵐ[μ] g)
    (hf : ∀ᶠ i in l, Integrable (f i) μ ∧ (0 ≤ᵐ[μ] f i) ∧
      (∫ a, f i a ∂μ) = ∫ a, g a ∂μ)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun i => f i a) l (𝓝 (g a))) :
    Tendsto (fun i => ∫ a, |f i a - g a| ∂μ) l (𝓝 0) := by
  have hmeas : ∀ᶠ i in l, AEStronglyMeasurable (fun a => min (f i a) (g a)) μ := by
    filter_upwards [hf] with i hi
    exact (hi.1.inf hg).aestronglyMeasurable
  have hbound : ∀ᶠ i in l, ∀ᵐ a ∂μ, ‖min (f i a) (g a)‖ ≤ g a := by
    filter_upwards [hf] with i hi
    filter_upwards [hi.2.1, hg0] with a ha hga
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min ha hga)]
    exact min_le_right _ _
  have hlim' : ∀ᵐ a ∂μ, Tendsto (fun i => min (f i a) (g a)) l (𝓝 (g a)) := by
    filter_upwards [hlim] with a ha
    simpa only [min_self] using ha.min (tendsto_const_nhds (x := g a))
  have hmin : Tendsto (fun i => ∫ a, min (f i a) (g a) ∂μ) l (𝓝 (∫ a, g a ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence g hmeas hbound hg hlim'
  have heq : (fun i => ∫ a, |f i a - g a| ∂μ) =ᶠ[l]
      fun i => 2 * (∫ a, g a ∂μ) - 2 * ∫ a, min (f i a) (g a) ∂μ := by
    filter_upwards [hf] with i hi
    have hEq (a : α) : |f i a - g a| = f i a + g a - 2 * min (f i a) (g a) := by
      by_cases ha : f i a ≤ g a
      · rw [min_eq_left ha, abs_of_nonpos (sub_nonpos.mpr ha)]
        ring
      · rw [min_eq_right (le_of_not_ge ha), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge ha))]
        ring
    simp_rw [hEq]
    have hmi : Integrable (fun a => min (f i a) (g a)) μ := hi.1.inf hg
    have ha : Integrable (fun a => f i a + g a) μ := hi.1.add hg
    have hb : Integrable (fun a => 2 * min (f i a) (g a)) μ := hmi.const_mul _
    rw [integral_sub ha hb, integral_add hi.1 hg,
      integral_const_mul, hi.2.2]
    ring
  refine Tendsto.congr' heq.symm ?_
  simpa using (tendsto_const_nhds (x := 2 * ∫ a, g a ∂μ)).sub (hmin.const_mul 2)

/-- Smoothness of the scalar version makes the strict Doob density
continuous in its starting row, before any limiting argument. -/
theorem continuousOn_doobDensity_start {I : Interval} {C : Coefficients} {N : ℕ}
    (p : ScalarTransitions I C) (t : ℝ) (ht : 0 < t)
    (y : Fin N → ℝ) (hy : ∀ j, y j ∈ I.carrier) :
    ContinuousOn (fun x => doobDensity C p.density t x y)
      {x | strictChamber I x} := by
  unfold doobDensity
  apply ContinuousOn.mul
  · exact continuousOn_const.div (continuous_vandermonde N).continuousOn
      (fun _ hx => (vandermonde_pos_of_strictMono hx.2).ne')
  · simp_rw [Matrix.det_apply']
    apply continuousOn_finsetSum
    intro σ _
    apply ContinuousOn.mul continuousOn_const
    apply continuousOn_finsetProd
    intro j _
    have hm : MapsTo (fun x : Fin N → ℝ => (x (σ j), y j))
        {x | strictChamber I x} (I.carrier ×ˢ I.carrier) := fun _ hx => ⟨hx.1 _, hy _⟩
    exact (p.smooth t ht).continuousOn.comp
      ((continuous_apply (σ j)).prodMk continuous_const).continuousOn hm

/-- At a fixed strict start the density is continuous in its arrival row. -/
theorem continuousOn_doobDensity_end {I : Interval} {C : Coefficients} {N : ℕ}
    (p : ScalarTransitions I C) (t : ℝ) (ht : 0 < t)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) :
    ContinuousOn (doobDensity C p.density t x) {y | strictChamber I y} := by
  unfold doobDensity
  apply ContinuousOn.mul
  · exact (continuous_const.mul (continuous_vandermonde N)).div_const _ |>.continuousOn
  · simp_rw [Matrix.det_apply']
    apply continuousOn_finsetSum
    intro σ _
    apply ContinuousOn.mul continuousOn_const
    apply continuousOn_finsetProd
    intro j _
    have hm : MapsTo (fun y : Fin N → ℝ => (x (σ j), y j))
        {y | strictChamber I y} (I.carrier ×ˢ I.carrier) := fun _ hy => ⟨hx _, hy.1 _⟩
    exact (p.smooth t ht).continuousOn.comp
      (continuous_const.prodMk (continuous_apply j)).continuousOn hm

/-- The real representative of the nonnegative measure density already
specified by the strict-start transition law. -/
def positiveDoobDensity {N : ℕ} (C : Coefficients) (p : ScalarDensity)
    (t : ℝ) (x y : Fin N → ℝ) : ℝ :=
  max 0 (doobDensity C p t x y)

private theorem positiveDoobDensity_eq_toReal {N : ℕ} (C : Coefficients) (p : ScalarDensity)
    (t : ℝ) (x y : Fin N → ℝ) :
    positiveDoobDensity C p t x y = (ENNReal.ofReal (doobDensity C p t x y)).toReal := by
  unfold positiveDoobDensity
  by_cases h : 0 ≤ doobDensity C p t x y
  · rw [max_eq_right h, ENNReal.toReal_ofReal h]
  · rw [max_eq_left (le_of_not_ge h), ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h), ENNReal.toReal_zero]

theorem NoncollidingSemigroup.strict_density_integral {I : Interval} {C : Coefficients}
    {N : ℕ} {p : ScalarTransitions I C} (Q : NoncollidingSemigroup I C N p)
    (t : ℝ≥0) (ht : 0 < t) (x : Fin N → ℝ) (hx : strictChamber I x) :
    let ν := chamberLebesgue I N
    let d := positiveDoobDensity C p.density t x
    Integrable d ν ∧ (∫ y, d y ∂ν) = 1 ∧
      ∀ f : (Fin N → ℝ) → ℝ, (∫ y, f y ∂Q.transition t x) = ∫ y, d y * f y ∂ν := by
  let ν := chamberLebesgue I N
  let d := positiveDoobDensity C p.density t x
  let r := fun y => ENNReal.ofReal (doobDensity C p.density t x y)
  have hxw : Direction.up.chamber I x := ⟨hx.1, hx.2.monotone⟩
  have hLaw : Q.transition t x = ν.withDensity r := Q.strictStartDensity t ht x hx
  let : IsProbabilityMeasure (Q.transition t x) := Q.probability t x hxw
  have hm : AEMeasurable r ν :=
    ((continuousOn_doobDensity_end p t ht x hx.1).aemeasurable
      (measurableSet_strictChamber I N)).ennreal_ofReal
  have hf : ∀ᵐ y ∂ν, r y < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hd (y : Fin N → ℝ) : d y = (r y).toReal := positiveDoobDensity_eq_toReal C p.density t x y
  have hi : Integrable (fun _ : Fin N → ℝ => (1 : ℝ)) (ν.withDensity r) := by
    rw [← hLaw]
    exact integrable_const _
  have hI : Integrable d ν := by
    simpa only [← hd, smul_eq_mul, mul_one] using
      (integrable_withDensity_iff_integrable_smul₀' hm hf).mp hi
  have h (f : (Fin N → ℝ) → ℝ) : (∫ y, f y ∂Q.transition t x) = ∫ y, d y * f y ∂ν := by
    rw [hLaw, integral_withDensity_eq_integral_toReal_smul₀ hm hf]
    simp only [← hd, smul_eq_mul]
  refine ⟨hI, ?_, h⟩
  simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, mul_one]
    using (h (fun _ => 1)).symm

/-- At a strictly ordered start, the transition density is continuous
within the strict chamber in the Lebesgue (L^1) norm. -/
theorem NoncollidingSemigroup.tendsto_strict_density_L1 {I : Interval} {C : Coefficients}
    {N : ℕ} {p : ScalarTransitions I C} (Q : NoncollidingSemigroup I C N p)
    (t : ℝ≥0) (ht : 0 < t) (x : Fin N → ℝ) (hx : strictChamber I x) :
    let ν := chamberLebesgue I N
    let d := positiveDoobDensity C p.density t
    Tendsto (fun z => ∫ y, |d z y - d x y| ∂ν) (𝓝[{z | strictChamber I z}] x) (𝓝 0) := by
  let ν := chamberLebesgue I N
  let d := positiveDoobDensity (N := N) C p.density t
  have nonneg (z : Fin N → ℝ) : 0 ≤ᵐ[ν] d z :=
    Filter.Eventually.of_forall fun _ => le_max_left _ _
  have hs := Q.strict_density_integral t ht x hx
  apply tendsto_integral_abs_sub_of_constant_mass hs.1 (nonneg x)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' := Q.strict_density_integral t ht z hz
    exact ⟨hz'.1, nonneg z, hz'.2.1.trans hs.2.1.symm⟩
  · filter_upwards [ae_restrict_mem (measurableSet_strictChamber I N)
      (μ := Measure.pi fun _ : Fin N => (volume : Measure ℝ))] with y hy
    have hc : ContinuousOn (fun _ : Fin N → ℝ => (0 : ℝ)) {z | strictChamber I z} :=
      continuousOn_const
    exact (hc x hx).max (continuousOn_doobDensity_start p t ht y hy.1 x hx)

/-- A bounded Borel backward test is continuous in the strict starting row.
This applies even to tests introduced later by a finite Markov chain. -/
theorem NoncollidingSemigroup.continuousOn_boundedTest {I : Interval} {C : Coefficients}
    {N : ℕ} {p : ScalarTransitions I C} (Q : NoncollidingSemigroup I C N p)
    (t : ℝ≥0) (ht : 0 < t) (f : (Fin N → ℝ) → ℝ)
    (hf : Measurable f) (B : ℝ) (hB : ∀ y, ‖f y‖ ≤ B) :
    ContinuousOn (fun x => ∫ y, f y ∂Q.transition t x) {x | strictChamber I x} := by
  let ν := chamberLebesgue I N
  let d := positiveDoobDensity (N := N) C p.density t
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hs := Q.strict_density_integral t ht x hx
  have hT := (Q.tendsto_strict_density_L1 t ht x hx).const_mul B
  simp only [mul_zero] at hT
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) _ hT
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h := Q.strict_density_integral t ht z hz
  have hI (w : Fin N → ℝ) (hw : Integrable (d w) ν) :
      Integrable (fun y => d w y * f y) ν :=
    hw.mul_bdd hf.aestronglyMeasurable (Filter.Eventually.of_forall hB)
  rw [h.2.2 f, hs.2.2 f, ← integral_sub (hI z h.1) (hI x hs.1)]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono ((hI z h.1).sub (hI x hs.1)).norm
    ((h.1.sub hs.1).norm.const_mul _)
  intro y
  change ‖d z y * f y - d x y * f y‖ ≤ B * ‖d z y - d x y‖
  rw [← sub_mul, norm_mul, Real.norm_eq_abs (d z y - d x y), mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB y) (abs_nonneg _)

end
end ExactSolIPS
