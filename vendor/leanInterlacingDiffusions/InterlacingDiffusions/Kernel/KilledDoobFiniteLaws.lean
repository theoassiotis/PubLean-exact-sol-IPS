module

public import InterlacingDiffusions.Kernel.KilledDoobTransition
public import InterlacingDiffusions.Kernel.EarlierEventFiniteLaws

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace InterlacingDiffusions

/-- The exact shifted finite-horizon law on the original killed sample
space. Both the change of measure and the initial law are fixed by the
original deterministic live start and the genuine killing clock. -/
theorem nnrealKilledDoobMeasure_finite_laws {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (ℱ : Filtration ℝ≥0 mΩ)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hAdapt : ∀ u : ℝ≥0, Measurable[ℱ u] (liveCarrierPath z₀ Z u))
    (K : ℝ≥0 → Kernel S S) [∀ d, IsSFiniteKernel (K d)]
    (hK₀ : K 0 = Kernel.id) (hKAdd : ∀ s t, K (s+t) = K t ∘ₖ K s)
    (h : S → ℝ≥0∞) (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1)
    (hη : ∀ t, 0 < η t ∧ η t < ∞) (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (heigen : ∀ d z, ∫⁻ z', h z' ∂K d z = η d*h z)
    (hTransition : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (K (t-s)))
    (hInit : nnrealKilledCarrierMeasure P z₀ Z τ 0 = Measure.dirac z₀) (T : ℝ≥0) :
    let Q (d : ℝ≥0) := hTransform (K d) (η d) h
    let H := hTransform_semigroup K η hh hPosFin hη hη₀ hηAdd hK₀ hKAdd heigen
    let μ := nnrealKilledDoobMeasure P z₀ Z τ h η T
    let Obs (t : ℝ≥0) := liveCarrierPath z₀ Z (min t T : ℝ≥0)
    IsProbabilityMeasure μ ∧
      HasMarkovFiniteDimensionalLaws μ Obs (Measure.dirac z₀)
        (MarkovTransitionFamily.ofStoppedSemigroup Q H.2.1 H.1 H.2.2 T) := by
  intro Q H μ Obs
  have hZ (u : ℝ≥0) : Measurable (liveCarrierPath z₀ Z u) := (hAdapt u).mono (ℱ.le u) le_rfl
  have hCons := nnrealKilledDoobMeasure_consistent P z₀ Z τ ℱ hτ hZ K h hh η hη hηAdd heigen hTransition
  refine ⟨isProbabilityMeasure_nnrealKilledDoobMeasure P z₀ Z τ ℱ hτ hZ K h hh η hη hη₀ hηAdd
    (hPosFin z₀) heigen hTransition hInit T,?_⟩
  have hInitT : μ.map (Obs 0) = Measure.dirac z₀ := by
    have he := map_restrict_nnrealKilledDoobMeasure_eq_same_horizon P z₀ Z τ ℱ h η hτ hAdapt hCons
      (s := 0) (t := 0) (T := T) le_rfl bot_le univ MeasurableSet.univ
    simp only [Measure.restrict_univ,NNReal.coe_zero] at he
    change μ.map (liveCarrierPath z₀ Z (min 0 T : ℝ≥0)) = _
    rw [min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le),NNReal.coe_zero,he]
    let g (z : S) := ((η 0)⁻¹/h z₀)*h z
    have hg : Measurable g := measurable_const.mul hh
    have hG : nnrealKilledCarrierMeasure (nnrealKilledDoobMeasure P z₀ Z τ h η 0) z₀ Z τ 0 =
        (nnrealKilledCarrierMeasure P z₀ Z τ 0).withDensity g :=
      withDensity_nnrealKilledCarrierMeasure_at_horizon P z₀ Z τ 0 (hτ 0) (hZ 0) g hg
    rw [hG,hInit,dirac_withDensity' hg]
    simp only [g,hη₀,inv_one,one_div,ENNReal.inv_mul_cancel (hPosFin z₀).1.ne' (hPosFin z₀).2.ne,
      one_smul]
  apply hasMarkovFiniteDimensionalLaws_of_earlier_event μ (Measure.dirac z₀) _ ℱ Obs
    (fun u => (hAdapt (min u T)).mono (ℱ.mono (min_le_left _ _)) le_rfl) hInitT
  intro s t hst A hA
  by_cases hsT : s ≤ T
  · have hsmin : s ≤ min t T := le_min hst hsT
    have hStep := nnrealKilledDoobMeasure_conditional_transition P z₀ Z τ ℱ hτ hAdapt K hK₀
      h hh hPosFin η hη₀ hη hηAdd heigen hTransition hsmin (min_le_right t T) A hA
    simpa only [μ,Obs,MarkovTransitionFamily.ofStoppedSemigroup,min_eq_left hsT,Q] using hStep
  · have hsT' := le_of_not_ge hsT
    have hQ0 : Q 0 = Kernel.id := H.1
    simp only [Obs,MarkovTransitionFamily.ofStoppedSemigroup,min_eq_right hsT',
      min_eq_right (hsT'.trans hst),tsub_self,hQ0,Measure.id_comp]

end InterlacingDiffusions
