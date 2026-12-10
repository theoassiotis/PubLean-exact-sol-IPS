module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelDisplacementTails
public import InterlacingDiffusions.Analysis.ScalarDiffusionScale
import Mathlib.Tactic

/-! Source B-entry bounds for the full absorbed CDF. The speed factor
is the dual speed, and the CDF contains the physical endpoint atoms. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

/-- The actual full absorbed CDF is in the unit interval. -/
theorem absorbedRealCDF_mem_unit (x : I) (t : ℝ≥0) (y : ℝ) :
    F.absorbedRealCDF t x.val y ∈ Icc (0 : ℝ) 1 := by
  let : IsProbabilityMeasure ((F.interior x).absorbedLaw t) :=
    (F.interior x).absorbedLaw_probability t
  rw [F.absorbedRealCDF_apply x.property]
  exact ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩

include R hc in
/-- On a compact interior interval the literal B entry is uniformly
bounded. With its time-zero side indicator it decays at every integer
order away from the diagonal. -/
theorem absorbedRealCDF_B_entry_bounds {l u ε : ℝ} (hlu : l ≤ u)
    (hJ : Icc l u ⊆ I) (hε : 0 < ε) :
    let mhat := scalarScaleDensity a b c k
    ∃ M : ℝ, 0 ≤ M ∧ ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      (∀ (t : ℝ≥0) (x : I), x.val ∈ Icc l u → ∀ y ∈ Icc l u, ∀ d : ℝ, d = 0 ∨ d = 1 →
        |mhat y*(F.absorbedRealCDF t x.val y-d)| ≤ M) ∧
      ∀ (t : ℝ≥0) (x : I), x.val ∈ Icc l u → ∀ y ∈ Icc l u, ε ≤ |y-x.val| →
        ∀ n, |mhat y*(F.absorbedRealCDF t x.val y-(if x.val ≤ y then 1 else 0))|
          ≤ C n*(t:ℝ)^n := by
  let mhat := scalarScaleDensity a b c k
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((R.scaleDensity_continuousOn hc k).mono hJ)
  let M₀ := max 0 M
  have hM₀ : 0 ≤ M₀ := le_max_left _ _
  have hScale (y : ℝ) (hy : y ∈ Icc l u) : |mhat y| ≤ M₀ := (hM y hy).trans (le_max_right _ _)
  obtain ⟨C,hC,hTail⟩ := F.absorbedRealCDF_sub_step_le_pow R hlu hJ hε
  refine ⟨M₀,hM₀,fun n => M₀*C n,fun n => mul_nonneg hM₀ (hC n), ?_,?_⟩
  · intro t x hx y hy d hd
    have h := absorbedRealCDF_mem_unit F x t y
    have hB : |F.absorbedRealCDF t x.val y-d| ≤ 1 := by
      rcases hd with rfl|rfl
      · rw [sub_zero,abs_of_nonneg h.1]
        exact h.2
      · rw [abs_of_nonpos (sub_nonpos.mpr h.2)]
        linarith only [h.1]
    rw [abs_mul,← mul_one M₀]
    exact mul_le_mul (hScale y hy) hB (abs_nonneg _) hM₀
  · intro t x hx y hy hSep n
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (hScale y hy) (hTail x hx n t y hSep) (abs_nonneg _) hM₀

end InterlacingDiffusions.Stochastic.ScalarStartLaw
