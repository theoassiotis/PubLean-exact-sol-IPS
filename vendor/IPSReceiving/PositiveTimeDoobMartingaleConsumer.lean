import ExactSolIPS.TransitionExpectations
import InterlacingDiffusions.Kernel.EntranceHistoryIntertwining
import InterlacingDiffusions.Kernel.ProcessDoobFuture

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open InterlacingDiffusions ExactSolIPS
open scoped NNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

section EntranceMartingale

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [mA : MeasurableSpace A]
  [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]

/-- Naturality uses all observations in the positive past. -/
def positiveEntranceFiltration (X : ℝ≥0 → Ω → A) (hX : ∀ t, Measurable (X t)) :
    Filtration (Ioi (0 : ℝ≥0)) mΩ where
  seq s := entranceHistorySpace X s.val
  mono' := by
    intro s t hst
    unfold entranceHistorySpace observationSpace
    exact iSup_le fun r => le_iSup_of_le ⟨r.val,r.property.1,r.property.2.trans hst⟩ le_rfl
  le' s := entranceHistorySpace_le X hX s.val

private theorem integrable_condExp_of_entranceHistory
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → A)
    (hX : ∀ t, StronglyMeasurable (X t)) (P : MarkovTransitionFamily A)
    (hPast : HasEntranceHistoryMarkovProperty μ X P)
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    {f : A → ℝ} (hf : StronglyMeasurable f) (hInt : Integrable (fun ω => f (X t ω)) μ) :
    condExp (entranceHistorySpace X s) μ (fun ω => f (X t ω)) =ᵐ[μ]
      fun ω => ∫ a, f a ∂P.kernel s t (X s ω) := by
  let κ : Kernel[entranceHistorySpace X s, mA] Ω A :=
    (P.kernel s t).comap (X s) (measurable_entranceHistorySpace_current X s hs)
  have hM : entranceHistorySpace X s ≤ mΩ := entranceHistorySpace_le X (fun r => (hX r).measurable) s
  apply condExp_eq_integral_of_indicator hM (hX t).measurable κ ?_ hf hInt
  intro B hB
  let g := B.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hB
  have hBnd (a : A) : ‖g a‖ ≤ (1 : ℝ) := by
    by_cases h : a ∈ B <;> simp [g,h]
  have he : (fun ω => g (X t ω)) = (X t ⁻¹' B).indicator (fun _ => (1:ℝ)) := by
    funext ω
    by_cases h : X t ω ∈ B <;> simp [g,h]
  rw [← he]
  refine (hPast s t hs hst g hg 1 hBnd).trans (Eventually.of_forall fun ω => ?_)
  change (∫ a, g a ∂P.kernel s t (X s ω)) = (κ ω B).toReal
  simp only [g, integral_indicator_const (1 : ℝ) hB, smul_eq_mul, mul_one, measureReal_def]
  rfl

/-- Every integrable final observation gives an actual backward-kernel
martingale on the positive entrance law. The process is held at its final
observation after the horizon. -/
theorem entranceFiniteDimensionalLaws_backwardKernelMartingale
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → A)
    (hX : ∀ t, StronglyMeasurable (X t))
    (P : MarkovTransitionFamily A) (η : ℝ≥0 → Measure A)
    (hη : ∀ t : ℝ≥0, 0 < t → IsProbabilityMeasure (η t))
    (hEntrance : HasEntranceFiniteDimensionalLaws μ X η P)
    {T : ℝ≥0} (hT : 0 < T) {f : A → ℝ}
    (hf : StronglyMeasurable f) (hInt : Integrable (fun ω => f (X T ω)) μ) :
    let F := positiveEntranceFiltration X (fun t => (hX t).measurable)
    Martingale (fun (s : Ioi (0 : ℝ≥0)) ω =>
      ∫ a, f a ∂P.kernel (min s.val T) T (X (min s.val T) ω)) F μ := by
  intro F
  have hPast := entranceHistoryMarkov_of_shifted_natural_markov μ X hX P (fun e he => by
    let : IsProbabilityMeasure (η e) := hη e he
    exact hasNaturalMarkovProperty_of_markovFDD μ (η e) (entranceShiftTransitions P e)
      (fun u => X (e+u)) (fun u => hX (e+u)) (hEntrance e he))
  let U : Ioi (0 : ℝ≥0) → Ω → ℝ := fun s ω =>
    ∫ a, f a ∂P.kernel (min s.val T) T (X (min s.val T) ω)
  apply (martingale_condExp (fun ω => f (X T ω)) F μ).congr
  · intro s
    let r : Ioi (0 : ℝ≥0) := ⟨min s.val T,lt_min s.property hT⟩
    exact ((hf.integral_kernel (κ := P.kernel r.val T)).comp_measurable
      (measurable_entranceHistorySpace_current X r.val r.property)).mono
        (F.mono (show r.val ≤ s.val from min_le_left _ _))
  · intro s
    by_cases hs : s.val ≤ T
    · simpa only [F, positiveEntranceFiltration, U, min_eq_left hs] using
        integrable_condExp_of_entranceHistory μ X hX P hPast s.property hs hf hInt
    · have hle : T ≤ s.val := le_of_not_ge hs
      let v : Ioi (0 : ℝ≥0) := ⟨T,hT⟩
      have hMeas : StronglyMeasurable[F s] (fun ω => f (X T ω)) :=
        (hf.comp_measurable (measurable_entranceHistorySpace_current X T hT)).mono
          (F.mono (show v ≤ s from hle))
      rw [condExp_of_stronglyMeasurable (F.le s) hMeas hInt]
      simp only [min_eq_right hle,P.identity, Kernel.id_apply, integral_dirac' f _ hf,
        Filter.EventuallyEq.rfl]

end EntranceMartingale

end ExactSolIPS

#print axioms ExactSolIPS.entranceFiniteDimensionalLaws_backwardKernelMartingale
