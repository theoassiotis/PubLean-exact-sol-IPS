module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelScalarFixedWallTransform
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallRestart

/-! Natural scale on a compact scalar reflected interval. The source
drift needs only the continuity in (R). -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {A l u C c : ℝ}
  (R : ScalarDiffusionRegularOn a b univ)
  (M : ScalarWeakLaw.RegularScaleModel a b univ A C c)

local notation "p" => scalarScalePrimitive a b c 1

include R in
/-- The same natural-scale coefficients apply to both kinds of fixed
reflecting prefixes on the chart. -/
theorem fixedCompact_scaleCoefficients
    (hAl : A < l) (huC : u < C) :
    ContDiff ℝ 2 p ∧ StrictMono p ∧ (∀ x, 0 < deriv p x) ∧
    (∀ z ∈ Icc l u, deriv p z * Real.sqrt (2 * a z) = M.noise (p z)) ∧
    (∀ z ∈ Icc l u,
      deriv p z * b z + (1 / 2 : ℝ) * (iteratedDeriv 2 p z * Real.sqrt (2 * a z) ^ 2) = 0) := by
  have h1 : (0 : ℝ) < 1 := by norm_num
  have hp : ContDiff ℝ 2 p := contDiffOn_univ.mp (R.scalePrimitive_contDiffOn (mem_univ c) 1)
  have hMono : StrictMono p := fun x y h =>
    R.scalePrimitive_strictMonoOn (mem_univ c) h1 (mem_univ x) (mem_univ y) h
  have hpos (x : ℝ) : 0 < deriv p x := by
    rw [(R.hasDerivAt_scalePrimitive (mem_univ c) (mem_univ x) 1).deriv]
    exact scalarScaleDensity_pos a b c h1 x
  have hNoise (z : ℝ) (hz : z ∈ Icc l u) :
      deriv p z * Real.sqrt (2 * a z) = M.noise (p z) := by
    have hsz : p z ∈ Icc (p A) (p C) :=
      ⟨hMono.monotone (hAl.le.trans hz.1),hMono.monotone (hz.2.trans huC.le)⟩
    rw [(R.hasDerivAt_scalePrimitive (mem_univ c) (mem_univ z) 1).deriv,
      M.noise_eq _ hsz]
    rw [R.scaleInverse_scale (mem_univ c) h1 (mem_univ z)]
  have hDrift (z : ℝ) (_ : z ∈ Icc l u) :
      deriv p z * b z + (1 / 2 : ℝ) * (iteratedDeriv 2 p z * Real.sqrt (2 * a z) ^ 2) = 0 := by
    have h := R.scalePrimitive_generator_zero (k := 1) (mem_univ c) (mem_univ z)
    have ha : 0 ≤ 2 * a z := mul_nonneg (by norm_num) (R.positive z (mem_univ _)).le
    simp only [Real.sq_sqrt ha,show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
    change a z * deriv (deriv p) z + b z * deriv p z = 0 at h
    linarith only [h]
  exact ⟨hp,hMono,hpos,hNoise,hDrift⟩

include R in
/-- An actual closed original-coordinate equation becomes the actual
zero-drift fixed-wall equation in natural scale. -/
theorem exists_fixedWall_scalePrefix
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hAl : A < l) (hlu : l < u) (huC : u < C)
    {T : ℝ≥0}
    (S : FixedWallPrefixEquation P B hB ℱ hBa hind (fun x => Real.sqrt (2*a x)) b l u T) :
    ∃ Q : FixedWallPrefixEquation P B hB ℱ hBa hind M.noise (fun _ => 0) (p l) (p u) T,
      Q.path = fun t ω => p (S.path t ω) := by
  obtain ⟨hp,hMono,hpos,hNoise,hDrift⟩ := fixedCompact_scaleCoefficients R M hAl huC
  obtain ⟨Q,hQ,_⟩ := S.exists_fixedWalls_C2_transform hnull hlu p hp (hMono.monotone.monotoneOn (Icc l u))
    ⟨(hpos l).le,(hpos u).le⟩ M.noise (fun _ => 0) hNoise hDrift
  exact ⟨Q,hQ⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
