module

public import InterlacingDiffusions.Stochastic.OneWallCoordinateTransform
public import InterlacingDiffusions.Analysis.ScalarDiffusionScaleUniqueness
public import InterlacingDiffusions.Stochastic.OneWallExistenceConsistency

/-! A fixed reflecting wall has exact same-basis uniqueness on an
original regular compact chart. Forward natural scale removes the
continuous drift and gives a checked locally Lipschitz noise. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallPrefixEquation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {isLower : Bool} {w l u : ℝ}
  {q : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  (S U : OneWallPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b isLower
    (scalarConstantWall w) (boundedClosedExitTime q T))

theorem path_push_unique_on_regular_chart
    (R : ScalarDiffusionRegularOn a b univ) (hw : w ∈ Icc l u)
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (q · ω))
    (hS : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, S.path t ω ∈ Icc l u)
    (hU : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, U.path t ω ∈ Icc l u)
    (hInit : S.path 0 =ᵐ[P] U.path 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω,
      S.path t ω = U.path t ω ∧ S.push ω t = U.push ω t := by
  let s := scalarScalePrimitive a b l 1
  let inv := scalarScaleInverse a b univ l 1
  let σ (z : ℝ) := scalarScaleDensity a b l 1 (inv z) * Real.sqrt (2 * a (inv z))
  have h1 : (0 : ℝ) < 1 := by norm_num
  have hs : ContDiff ℝ 2 s := contDiffOn_univ.mp (R.scalePrimitive_contDiffOn (mem_univ l) 1)
  have hsMono : StrictMono s := fun _ _ h =>
    R.scalePrimitive_strictMonoOn (mem_univ l) h1 (mem_univ _) (mem_univ _) h
  have hlu : l ≤ u := hw.1.trans hw.2
  have hDer : 0 ≤ deriv s w := by
    rw [(R.hasDerivAt_scalePrimitive (mem_univ l) (mem_univ w) 1).deriv]
    exact (scalarScaleDensity_pos a b l h1 w).le
  have hNoise (z : ℝ) (_ : z ∈ Icc l u) :
      deriv s z * Real.sqrt (2 * a z) = σ (s z) := by
    rw [(R.hasDerivAt_scalePrimitive (mem_univ l) (mem_univ z) 1).deriv]
    dsimp only [σ,inv,s]
    rw [R.scaleInverse_scale (mem_univ l) h1 (mem_univ z)]
  have hDrift (z : ℝ) (_ : z ∈ Icc l u) :
      deriv s z * b z + (1 / 2 : ℝ) * (iteratedDeriv 2 s z * Real.sqrt (2 * a z) ^ 2) = 0 := by
    have h := R.scalePrimitive_generator_zero (k := 1) (mem_univ l) (mem_univ z)
    have ha : 0 ≤ 2 * a z := mul_nonneg (by norm_num) (R.positive z (mem_univ _)).le
    simp only [Real.sq_sqrt ha,show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
    change a z * deriv (deriv s) z + b z * deriv s z = 0 at h
    linarith only [h]
  obtain ⟨Q,hQ,_⟩ := S.exists_fixedWall_C2_transform s hs (hsMono.monotone.monotoneOn (Icc l u)) hw hDer hS
    σ (fun _ => 0) hNoise hDrift
  obtain ⟨V,hV,_⟩ := U.exists_fixedWall_C2_transform s hs (hsMono.monotone.monotoneOn (Icc l u)) hw hDer hU
    σ (fun _ => 0) hNoise hDrift
  have hImage : Icc (s l) (s u) ⊆ s '' univ := by
    rw [← R.scalePrimitive_image_segment (mem_univ l) h1 hlu (subset_univ _)]
    exact image_mono (subset_univ _)
  obtain ⟨L,hL⟩ := R.scaleNoise_lipschitzOn_segment (mem_univ l) h1 hImage
  obtain ⟨C,hC⟩ := scalar_lipschitz_noise_bound (hsMono.monotone hlu) (show LipschitzOnWith L σ _ from hL)
  have hQ' : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, Q.path t ω ∈ Icc (s l) (s u) := by
    rw [hQ]
    exact hS.mono fun _ h t ht => ⟨hsMono.monotone (h t ht).1,hsMono.monotone (h t ht).2⟩
  have hV' : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, V.path t ω ∈ Icc (s l) (s u) := by
    rw [hV]
    exact hU.mono fun _ h t ht => ⟨hsMono.monotone (h t ht).1,hsMono.monotone (h t ht).2⟩
  have hInit' : Q.path 0 =ᵐ[P] V.path 0 := by
    rw [hQ,hV]
    exact hInit.mono fun _ h => congrArg s h
  have hEq := Q.pathwise_unique_of_modulus V hqa hqc scalarLinearYWModulus C
    (fun p hp r hr _ => hC p hp r hr) hQ' hV' 0 (by simp) hInit'
  have hPath : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, S.path t ω = U.path t ω := by
    rw [hQ,hV] at hEq
    exact hEq.mono fun _ h t ht => hsMono.injective (h t ht)
  have hPush := S.push_eq_on_prefix U hPath
  filter_upwards [hPath,hPush] with ω hPath hPush t ht
  exact ⟨hPath t ht,hPush t ht⟩

end InterlacingDiffusions.Stochastic.OneWallPrefixEquation
