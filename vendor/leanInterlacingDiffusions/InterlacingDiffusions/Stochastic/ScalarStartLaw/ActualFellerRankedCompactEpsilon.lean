module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerRankedCompactBound
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualNonregularTerminalProjection
public import InterlacingDiffusions.Kernel.NNRealKilledCarrier

/-! Epsilon-limit inputs for the same actual compact block test on the
full physical live carrier. The backward mean remains a separate input. -/

@[expose] public section
noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions

/-- Uniform live-carrier bounds give the integrable constant envelope used
in the killed epsilon limit, with the exact strict-survival extension. -/
theorem killedLiveCarrier_epsilon_bound_of_uniform {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {S : Set X}
    (z₀ : S) (Z : ℝ≥0 → Ω → X) (τ : Ω → WithTop ℝ≥0) (Q : ℝ → S → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ ε > 0, ∀ w : S, ‖Q ε w‖ ≤ M) (t : ℝ) :
    Integrable (fun _ : Ω => M) P ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂P,
      ‖killedTerminalTest (fun ω => nnrealClockToReal (τ ω)) (liveCarrierPath z₀ Z) (Q ε) t ω‖ ≤ M := by
  refine ⟨integrable_const _, ?_⟩
  filter_upwards [show Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) from self_mem_nhdsWithin] with ε hε
  apply ae_of_all
  intro ω
  by_cases h : (t : WithTop ℝ) < nnrealClockToReal (τ ω)
  · simpa only [killedTerminalTest, ite_eq_left h] using hBound ε hε (liveCarrierPath z₀ Z t ω)
  · simpa only [killedTerminalTest, ite_eq_right h, norm_zero] using hM

/-- The bounded live-carrier test supplied by an ambient compactly
supported continuous test in merged ranks. -/
def rankedLiveCompactFunction {nx ny m : ℕ}
    {S : Set ((Fin nx → ℝ) × (Fin ny → ℝ))}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) (f : C_c((Fin m → ℝ), ℝ)) : S →ᵇ ℝ :=
  f.toBoundedContinuousFunction.compContinuous
    ⟨fun w : S => Sum.elim w.val.1 w.val.2 ∘ r, by
      apply continuous_pi
      intro i
      rcases h : r i with j | j
      · simpa only [Function.comp_def, h, Sum.elim_inl] using
          (continuous_apply j).comp (continuous_fst.comp continuous_subtype_val :
            Continuous (fun w : S => w.val.1))
      · simpa only [Function.comp_def, h, Sum.elim_inr] using
          (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val :
            Continuous (fun w : S => w.val.2))⟩

@[simp] theorem rankedLiveCompactFunction_apply {nx ny m : ℕ}
    {S : Set ((Fin nx → ℝ) × (Fin ny → ℝ))}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) (f : C_c((Fin m → ℝ), ℝ)) (w : S) :
    rankedLiveCompactFunction r f w = f (Sum.elim w.val.1 w.val.2 ∘ r) := rfl

namespace Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

private theorem live_interlacing_merged_interior {nx ny : ℕ}
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))}
    (w : interlacingLiveSet weak I I) :
    ∀ i, Sum.elim w.val.1 w.val.2 i ∈ I := by
  intro i
  cases i with
  | inl i => exact w.property.2.2.1 i
  | inr j => exact w.property.2.2.2 j

/-- The strict initial trace, right continuity, and uniform envelope for
the actual unequal compact block test on the full live carrier. -/
theorem actualFellerRankedCompactUnequalTest_epsilon_hypotheses {n : ℕ}
    {K : Set (Fin (2*n+1) → ℝ)} (hK : IsCompact K)
    (hKI : K ⊆ scalarInteriorProduct I (2*n+1))
    (f : C_c((Fin (2*n+1) → ℝ), ℝ)) (hfK : tsupport f ⊆ K)
    (hv : v ∈ I) (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤) :
    let r := unequalFlowRankEquiv n
    let S := interlacingLiveSet {z | unequalInterlaces z.1 z.2} I I
    let merge (w : S) := Sum.elim w.val.1 w.val.2
    let fLive : S →ᵇ ℝ := rankedLiveCompactFunction r f
    let Q (t : ℝ) (w : S) := actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f t 0 (merge w)
    (∀ w : S, StrictMono (merge w ∘ r) →
      Tendsto (fun ε => Q ε w) (𝓝[>] (0 : ℝ)) (𝓝 (fLive w))) ∧
    (∀ (w : S) (t : ℝ), 0 < t → Tendsto (fun s => Q s w) (𝓝[>] t) (𝓝 (Q t w))) ∧
    ∀ (w : S) (t : ℝ), 0 < t → ‖Q t w‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
  intro r S merge fLive Q
  refine ⟨?_,?_,?_⟩
  · intro w hw
    exact tendsto_actualRankedCompactFellerBlockTest_initial F G R hNull hc hk r hK hKI f hfK
      (merge w) (live_interlacing_merged_interior w) hw
  · intro w t ht
    exact tendsto_actualRankedCompactFellerBlockTest_right_pos F G R hNull hc hk r hK hKI f
      hv (Or.inl hLower) hUpper (merge w) (live_interlacing_merged_interior w) ht
  · intro w t ht
    obtain ⟨_,hInt,hNonneg,_,hMass⟩ :=
      actual_absorbedUnequalDensity_terminal_marginal_of_nonregularBC F G R hNull hc hk hv hLower hUpper
        (Real.toNNReal_pos.mpr ht) w.val.1 w.val.2 w.property.2.2.1 w.property.2.2.2 w.property.1
    apply norm_actualRankedCompactFellerBlockTest_le_of_submass F G R hNull hc hk r hK hKI
      {z | unequalInterlaces z.1 z.2} mem_weakChamber_iff_rankedTerminalUnequal
      (fun _ hz => monotone_unequalInterlaces_Y hz) f hfK t 0 (merge w)
    all_goals
      simp only [r, merge, sub_zero, Sum.elim_inl, Sum.elim_inr, unequalFlowRankEquiv_symm_val,
        unequalFlowRankShift_upperRight] at *
      simp only [BlockFormula.unequalDensity_eq_diffusionBlockDensity] at hInt hNonneg hMass
    · exact hInt
    · exact hNonneg
    · exact hMass

/-- The corresponding exact input bundle for the actual equal compact
block test. The lower possible absorbing atom is retained throughout. -/
theorem actualFellerRankedCompactEqualTest_epsilon_hypotheses {n : ℕ}
    {K : Set (Fin (2*n) → ℝ)} (hK : IsCompact K)
    (hKI : K ⊆ scalarInteriorProduct I (2*n))
    (f : C_c((Fin (2*n) → ℝ), ℝ)) (hfK : tsupport f ⊆ K)
    (hv : v ∈ I) (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤) :
    let r := equalFlowRankEquiv n
    let S := interlacingLiveSet {z | equalInterlaces z.1 z.2} I I
    let merge (w : S) := Sum.elim w.val.1 w.val.2
    let fLive : S →ᵇ ℝ := rankedLiveCompactFunction r f
    let Q (t : ℝ) (w : S) := actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f t 0 (merge w)
    (∀ w : S, StrictMono (merge w ∘ r) →
      Tendsto (fun ε => Q ε w) (𝓝[>] (0 : ℝ)) (𝓝 (fLive w))) ∧
    (∀ (w : S) (t : ℝ), 0 < t → Tendsto (fun s => Q s w) (𝓝[>] t) (𝓝 (Q t w))) ∧
    ∀ (w : S) (t : ℝ), 0 < t → ‖Q t w‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
  intro r S merge fLive Q
  refine ⟨?_,?_,?_⟩
  · intro w hw
    exact tendsto_actualRankedCompactFellerBlockTest_initial F G R hNull hc hk r hK hKI f hfK
      (merge w) (live_interlacing_merged_interior w) hw
  · intro w t ht
    exact tendsto_actualRankedCompactFellerBlockTest_right_pos F G R hNull hc hk r hK hKI f
      hv (Or.inr hLower) hUpper (merge w) (live_interlacing_merged_interior w) ht
  · intro w t ht
    obtain ⟨_,hInt,hNonneg,_,hMass⟩ :=
      actual_absorbedEqualDensity_terminal_marginal_of_nonregularBC F G R hNull hc hk hv hLower hUpper
        (Real.toNNReal_pos.mpr ht) w.val.1 w.val.2 w.property.2.2.1 w.property.2.2.2 w.property.1
    apply norm_actualRankedCompactFellerBlockTest_le_of_submass F G R hNull hc hk r hK hKI
      {z | equalInterlaces z.1 z.2} mem_weakChamber_iff_rankedTerminalEqual
      (fun _ hz => monotone_equalInterlaces_Y hz) f hfK t 0 (merge w)
    all_goals
      simp only [r, merge, sub_zero, Sum.elim_inl, Sum.elim_inr, equalFlowRankEquiv_symm_val,
        equalFlowRankShift_upperRight] at *
      simp only [BlockFormula.equalDensity_eq_diffusionBlockDensity] at hInt hNonneg hMass
    · exact hInt
    · exact hNonneg
    · exact hMass

end Stochastic.ScalarStartLaw
end InterlacingDiffusions
