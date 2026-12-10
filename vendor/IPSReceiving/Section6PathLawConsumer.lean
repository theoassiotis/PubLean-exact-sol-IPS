import InterlacingDiffusions.Kernel.MarkovFunctionsFinite
import InterlacingDiffusions.Stochastic.ContinuousPathHorizonFiniteLaw

/-! Whole path laws in Corollary 6.8 of arXiv:2210.12450v2.
The link is supported on equality of the corner coordinate of the two states. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped ENNReal NNReal

namespace ExactSolIPS.Reuse

variable {A B E Ω Ξ : Type*}
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]
  [MeasurableSpace Ω] [MeasurableSpace Ξ]

private theorem section6_weightedIntertwining
    (P : Kernel A A) (Q : Kernel B B) (L : Kernel A B)
    [IsMarkovKernel P] [IsMarkovKernel Q] [IsMarkovKernel L]
    {u : A → E} {v : B → E} (hu : Measurable u) (hv : Measurable v)
    (hCorner : ∀ a, ∀ᵐ b ∂L a, v b = u a)
    (hInter : L ∘ₖ P = Q ∘ₖ L) {w : E → ℝ≥0} (hw : Measurable w) :
    L ∘ₖ observedKernel P (w ∘ u) = observedKernel Q (w ∘ v) ∘ₖ L := by
  apply Kernel.ext_fun
  intro a f hf
  have hWeight : Measurable (fun b => (w (v b) : ℝ≥0∞) * f b) := by fun_prop
  calc
    (∫⁻ b, f b ∂(L ∘ₖ observedKernel P (w ∘ u)) a) =
        ∫⁻ a', (w (u a') : ℝ≥0∞) * (∫⁻ b, f b ∂L a') ∂P a := by
      rw [Kernel.lintegral_comp _ _ _ hf,
        lintegral_observedKernel _ (hw.comp hu) _ hf.lintegral_kernel]
      rfl
    _ = ∫⁻ a', ∫⁻ b, (w (v b) : ℝ≥0∞) * f b ∂L a' ∂P a := by
      apply lintegral_congr
      intro a'
      rw [← lintegral_const_mul _ hf]
      apply lintegral_congr_ae
      filter_upwards [hCorner a'] with b hb
      rw [hb]
    _ = ∫⁻ b, (w (v b) : ℝ≥0∞) * f b ∂(L ∘ₖ P) a :=
      (Kernel.lintegral_comp _ _ _ hWeight).symm
    _ = ∫⁻ b, f b ∂(observedKernel Q (w ∘ v) ∘ₖ L) a := by
      rw [hInter, Kernel.lintegral_comp _ _ _ hWeight, Kernel.lintegral_comp _ _ _ hf]
      apply lintegral_congr
      intro b
      exact (lintegral_observedKernel Q (hw.comp hv) b hf).symm

private theorem section6_finiteObservationIntertwining
    (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (L : Kernel A B) [IsMarkovKernel L]
    {u : A → E} {v : B → E} (hu : Measurable u) (hv : Measurable v)
    (hCorner : ∀ a, ∀ᵐ b ∂L a, v b = u a)
    (hInter : ∀ s t, s ≤ t → L ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ L)
    (w : ℝ≥0 → E → ℝ≥0) (hw : ∀ t, Measurable (w t))
    (ts : List ℝ≥0) (hts : ts.Pairwise (· ≤ ·)) (t : ℝ≥0) (ht : ∀ r ∈ ts, r ≤ t) :
    L ∘ₖ markovFiniteObservationKernel P (fun r => w r ∘ u) ts t =
      markovFiniteObservationKernel Q (fun r => w r ∘ v) ts t ∘ₖ L := by
  let p (i : ℝ≥0 × ℝ≥0) := P.kernel i.1 i.2
  let q (i : ℝ≥0 × ℝ≥0) := Q.kernel i.1 i.2
  have hChain (is : List (ℝ≥0 × ℝ≥0)) (hi : ∀ i ∈ is, i.1 ≤ i.2) :
      L ∘ₖ observedChain p (fun i => w i.2 ∘ u) is =
        observedChain q (fun i => w i.2 ∘ v) is ∘ₖ L := by
    induction is with
    | nil => simp [observedChain]
    | cons i is ih =>
      dsimp only [observedChain]
      rw [← Kernel.comp_assoc, ih (fun j hj => hi j (by simp [hj])), Kernel.comp_assoc,
        section6_weightedIntertwining (p i) (q i) L hu hv hCorner
          (hInter i.1 i.2 (hi i (by simp))) (hw i.2), ← Kernel.comp_assoc]
  have hPairs := markovTimePairs_ordered 0 ts (fun _ _ => bot_le) hts
  have hLast := markovLastTime_le 0 ts t bot_le ht
  unfold markovFiniteObservationKernel
  rw [← Kernel.comp_assoc, hInter _ _ hLast, Kernel.comp_assoc,
    hChain (markovTimePairs 0 ts) hPairs, ← Kernel.comp_assoc]

/-- Intertwining and support on a common observed coordinate identify every
finite evaluation law, even when the two full states cannot be reconstructed
from one another. This is the chronological step in Corollary 6.8. -/
theorem section6_corollary68_finiteEvaluations
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (init : Measure A) (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (L : Kernel A B) [IsMarkovKernel L]
    {u : A → E} {v : B → E} (hu : Measurable u) (hv : Measurable v)
    (hCorner : ∀ a, ∀ᵐ b ∂L a, v b = u a)
    (hInter : ∀ s t, s ≤ t → L ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ L)
    (X : ℝ≥0 → Ω → A) (hX : ∀ t, Measurable (X t))
    (Y : ℝ≥0 → Ξ → B) (hY : ∀ t, Measurable (Y t))
    (hμ : HasMarkovFiniteDimensionalLaws μ X init P)
    (hν : HasMarkovFiniteDimensionalLaws ν Y (L ∘ₘ init) Q)
    (I : Finset ℝ≥0) :
    μ.map (fun ω (i : I) => u (X i.val ω)) = ν.map (fun ω (i : I) => v (Y i.val ω)) := by
  classical
  let Xeval (ω : Ω) (i : I) := u (X i.val ω)
  let Yeval (ω : Ξ) (i : I) := v (Y i.val ω)
  have hXm : Measurable Xeval := Measurable.of_eval fun i => hu.comp (hX i.val)
  have hYm : Measurable Yeval := Measurable.of_eval fun i => hv.comp (hY i.val)
  change μ.map Xeval = ν.map Yeval
  apply ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi
  · rintro _ ⟨U, hU, rfl⟩
    have hUm : ∀ i : I, MeasurableSet (U i) := fun i => hU i (mem_univ _)
    let V (r : ℝ≥0) := if hr : r ∈ I then U ⟨r, hr⟩ else univ
    have hVm (r : ℝ≥0) : MeasurableSet (V r) := by
      by_cases hr : r ∈ I
      · simpa only [V, dite_eq_left hr] using hUm ⟨r, hr⟩
      · simp only [V, dite_eq_right hr, MeasurableSet.univ]
    let ts := I.sort (· ≤ ·)
    let t := I.sup id
    have hts : ts.Pairwise (· ≤ ·) := I.pairwise_sort _
    have hMem (r : ℝ≥0) : r ∈ ts ↔ r ∈ I := by simp only [ts, Finset.mem_sort]
    have ht : ∀ r ∈ ts, r ≤ t := fun r hr =>
      Finset.le_sup (f := id) ((hMem r).mp hr)
    have hEvent (p : ℝ≥0 → E) :
        (fun i : I => p i.val) ∈ univ.pi U ↔ ∀ r ∈ ts, p r ∈ V r := by
      simp only [Set.mem_pi, mem_univ, forall_const]
      refine ⟨fun h r hr => ?_, fun h i => ?_⟩
      · have hr' : r ∈ I := (hMem r).mp hr
        simpa only [V, dite_eq_left hr'] using h ⟨r, hr'⟩
      · simpa only [V, dite_eq_left i.property] using h i.val ((hMem i.val).mpr i.property)
    have hPreX : Xeval ⁻¹' (univ.pi U) = markovCylinder X ts (fun r => u ⁻¹' V r) := by
      ext ω
      exact hEvent (fun r => u (X r ω))
    have hPreY : Yeval ⁻¹' (univ.pi U) = markovCylinder Y ts (fun r => v ⁻¹' V r) := by
      ext ω
      exact hEvent (fun r => v (Y r ω))
    let w (r : ℝ≥0) := (V r).indicator (fun _ => (1 : ℝ≥0))
    have hw (r : ℝ≥0) : Measurable (w r) := measurable_const.indicator (hVm r)
    have hLeft := hμ ts hts t ht _ (fun r => hu (hVm r))
    have hRight := hν ts hts t ht _ (fun r => hv (hVm r))
    have hChain := section6_finiteObservationIntertwining P Q L hu hv hCorner hInter w hw ts hts t ht
    have hWeightX : (fun r => (u ⁻¹' V r).indicator (fun _ : A => (1 : ℝ≥0))) =
        (fun r => w r ∘ u) := by
      funext r a
      by_cases ha : u a ∈ V r <;> simp [w, indicator, ha]
    have hWeightY : (fun r => (v ⁻¹' V r).indicator (fun _ : B => (1 : ℝ≥0))) =
        (fun r => w r ∘ v) := by
      funext r b
      by_cases hb : v b ∈ V r <;> simp [w, indicator, hb]
    rw [hWeightX] at hLeft
    rw [hWeightY] at hRight
    rw [Measure.comp_assoc, ← hChain, ← Measure.comp_assoc] at hRight
    have hLeftMass := congrArg (fun ρ : Measure A => ρ univ) hLeft
    have hRightMass := congrArg (fun ρ : Measure B => ρ univ) hRight
    simp only [Measure.map_apply (hX t) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at hLeftMass
    simp only [Measure.map_apply (hY t) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Measure.comp_apply_univ] at hRightMass
    rw [Measure.map_apply hXm (MeasurableSet.univ_pi hUm),
      Measure.map_apply hYm (MeasurableSet.univ_pi hUm), hPreX, hPreY]
    exact hLeftMass.trans hRightMass.symm
  · rw [Measure.map_apply hXm MeasurableSet.univ, Measure.map_apply hYm MeasurableSet.univ]
    simp only [preimage_univ, measure_univ]

/-- Corollary 6.8 at the level of the complete Borel path law. The hypotheses
are the Markov laws of the full states, the initial link, and the corner
support and intertwining of Proposition 6.5. -/
theorem section6_corollary68_continuousPathLaw
    [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (init : Measure A) (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (L : Kernel A B) [IsMarkovKernel L]
    {u : A → E} {v : B → E} (hu : Measurable u) (hv : Measurable v)
    (hCorner : ∀ a, ∀ᵐ b ∂L a, v b = u a)
    (hInter : ∀ s t, s ≤ t → L ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ L)
    (X : ℝ≥0 → Ω → A) (hX : ∀ t, Measurable (X t))
    (Y : ℝ≥0 → Ξ → B) (hY : ∀ t, Measurable (Y t))
    (hμ : HasMarkovFiniteDimensionalLaws μ X init P)
    (hν : HasMarkovFiniteDimensionalLaws ν Y (L ∘ₘ init) Q)
    (F : Ω → C(ℝ≥0, E)) (G : Ξ → C(ℝ≥0, E)) (hF : Measurable F) (hG : Measurable G)
    (hFX : ∀ t, (fun ω => F ω t) =ᵐ[μ] fun ω => u (X t ω))
    (hGY : ∀ t, (fun ω => G ω t) =ᵐ[ν] fun ω => v (Y t ω)) :
    μ.map F = ν.map G := by
  have : IsFiniteMeasure (μ.map F) := Measure.isFiniteMeasure_map μ F
  apply Stochastic.ContinuousPathHorizon.measure_eq_of_finite_evaluations_eq
  intro I
  have hEval : Measurable (fun (f : C(ℝ≥0, E)) (i : I) => f i.val) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval i.val
  have hF' : (fun ω (i : I) => F ω i.val) =ᵐ[μ] fun ω i => u (X i.val ω) :=
    (ae_all_iff.mpr fun i : I => hFX i.val).mono fun _ h => funext h
  have hG' : (fun ω (i : I) => G ω i.val) =ᵐ[ν] fun ω i => v (Y i.val ω) :=
    (ae_all_iff.mpr fun i : I => hGY i.val).mono fun _ h => funext h
  rw [Measure.map_map hEval hF, Measure.map_map hEval hG]
  exact (Measure.map_congr hF').trans
    ((section6_corollary68_finiteEvaluations μ ν init P Q L hu hv hCorner hInter X hX Y hY hμ hν I).trans
      (Measure.map_congr hG').symm)

end ExactSolIPS.Reuse
