module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonMarkov

/-! Recover the same natural Markov law on the continuous path carrier,
including equality to its physical coordinate at every fixed time. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

/-- Extend a physical observation to a measurable carrier using a fixed
point away from the carrier. -/
def observationIn {E A : Type*} {S : Set A} (x₀ : S) (raw : E → A) (z : E) : S := by
  classical
  exact if h : raw z ∈ S then ⟨raw z,h⟩ else x₀

theorem measurable_observationIn {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]
    {S : Set A} (hS : MeasurableSet S) (x₀ : S) {raw : E → A} (hRaw : Measurable raw) :
    Measurable (observationIn x₀ raw) := by
  classical
  apply (MeasurableEmbedding.subtype_coe hS).measurable_comp_iff.mp
  have he : (fun z => ((observationIn x₀ raw z : S) : A)) =
      fun z => if raw z ∈ S then raw z else x₀.val := by
    funext z
    by_cases h : raw z ∈ S <;> simp only [observationIn,h,dite_true,dite_false,ite_true,ite_false]
  change Measurable (fun z => ((observationIn x₀ raw z : S) : A))
  rw [he]
  exact Measurable.ite (hRaw hS) hRaw measurable_const

@[simp] theorem observationIn_coe_of_mem {E A : Type*}
    {S : Set A} (x₀ : S) (raw : E → A) (z : E) (hz : raw z ∈ S) :
    (observationIn x₀ raw z).val = raw z := by
  simp only [observationIn,dite_eq_left hz]

/-- Absolute-time transitions determined by their common elapsed kernel
on every large enough clamped horizon. -/
def transitionFamily_of_horizonKernels {A : Type*} [MeasurableSpace A]
    (U : ℝ≥0 → Kernel A A) (M : ℕ → MarkovTransitionFamily A)
    (hM : ∀ (n : ℕ) s t, (M n).kernel s t = U (min t (n:ℝ≥0)-min s (n:ℝ≥0))) :
    MarkovTransitionFamily A where
  kernel s t := U (t-s)
  markov s t := by
    obtain ⟨n,hn⟩ := exists_nat_ge (max s t)
    have hS := (le_max_left s t).trans hn
    have hT := (le_max_right s t).trans hn
    have he := hM n s t
    rw [min_eq_left hS,min_eq_left hT] at he
    rw [← he]
    infer_instance
  identity s := by
    rw [tsub_self,← show (M 0).kernel 0 0 = U 0 by simpa only [min_self,tsub_self] using hM 0 0 0]
    exact (M 0).identity 0
  composition s t u hst htu := by
    obtain ⟨n,hn⟩ := exists_nat_ge u
    have hs := (hst.trans htu).trans hn
    have ht := htu.trans hn
    have he₁ := hM n t u
    have he₂ := hM n s t
    have he₃ := hM n s u
    rw [min_eq_left hn,min_eq_left ht] at he₁
    rw [min_eq_left ht,min_eq_left hs] at he₂
    rw [min_eq_left hn,min_eq_left hs] at he₃
    rw [← he₁,← he₂,← he₃]
    exact (M n).composition s t u hst htu

section
variable {Ω E A : Type*} [MeasurableSpace Ω]
  [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace A] [MetrizableSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]

/-- If every horizon's Markov observation agrees with the physical row,
one common continuous path law has the asserted natural Markov process
with that same physical row at each deterministic time. -/
theorem naturalMarkov_physicalObservation_of_horizons
    (ν : Measure C(ℝ≥0, E)) [IsProbabilityMeasure ν]
    (Q : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (Q n)]
    (F : ∀ n : ℕ, Ω → Segment E n)
    (hF : ∀ n, Measurable (F n))
    (hν : ∀ n, ν.map (restrict n) = (Q n).map (F n))
    {S : Set A} (hS : MeasurableSet S) (x₀ : S)
    (raw : E → A) (hRaw : Measurable raw)
    (W : ℕ → ℝ≥0 → Ω → S)
    (hPhysical : ∀ (n : ℕ) r, ∀ hr : r ≤ (n : ℝ≥0),
      ∀ᵐ ω ∂Q n, (W n r ω).val = raw (F n ω ⟨r,hr⟩))
    (U : ℝ≥0 → Kernel S S)
    (hW : ∀ n, ∃ (M : MarkovTransitionFamily S) (hM : ∀ t, StronglyMeasurable (W n t)),
      (∀ s t, M.kernel s t = U (min t (n:ℝ≥0)-min s (n:ℝ≥0))) ∧
      HasNaturalMarkovProperty (Q n) (W n) hM M) :
    let X (t : ℝ≥0) (f : C(ℝ≥0, E)) := observationIn x₀ raw (f t)
    (∀ t : ℝ≥0, ∀ᵐ f ∂ν, (X t f).val = raw (f t)) ∧
    (ν.map (X 0) = (Q 0).map (W 0 0)) ∧
    ∃ (M : MarkovTransitionFamily S) (hX : ∀ t, StronglyMeasurable (X t)),
      (∀ s t, M.kernel s t = U (t-s)) ∧ HasNaturalMarkovProperty ν X hX M := by
  intro X
  choose M hMeas hM hNatural using hW
  let φ := observationIn x₀ raw
  have hφ : Measurable φ := measurable_observationIn hS x₀ hRaw
  have hX (t : ℝ≥0) : StronglyMeasurable (X t) :=
    (hφ.comp (ContinuousMap.measurable_eval t)).stronglyMeasurable
  have hEq (n : ℕ) (t : ℝ≥0) (ht : t ≤ (n : ℝ≥0)) :
      (fun ω => φ (F n ω ⟨t,ht⟩)) =ᵐ[Q n] W n t := by
    filter_upwards [hPhysical n t ht] with ω he
    apply Subtype.ext
    rw [observationIn_coe_of_mem x₀ raw _ (he ▸ (W n t ω).property),he]
  have hObsMap (n : ℕ) (t : ℝ≥0) (ht : t ≤ (n : ℝ≥0)) :
      ν.map (X t) = (Q n).map (W n t) := by
    let eval (f : Segment E n) := φ (f ⟨t,ht⟩)
    have hEval : Measurable eval := hφ.comp (ContinuousMap.measurable_eval (⟨t,ht⟩ : Iic (n:ℝ≥0)))
    calc
      _ = (ν.map (restrict n)).map eval := (Measure.map_map hEval (measurable_restrict n)).symm
      _ = ((Q n).map (F n)).map eval := congrArg _ (hν n)
      _ = (Q n).map (W n t) := (Measure.map_map hEval (hF n)).trans (Measure.map_congr (hEq n t ht))
  refine ⟨fun t => ?_, hObsMap 0 0 (by simp),
    transitionFamily_of_horizonKernels U M hM,hX,(fun _ _ => rfl),?_⟩
  · obtain ⟨n,hn⟩ := exists_nat_ge t
    let eval (f : Segment E n) := f ⟨t,hn⟩
    have heval : Measurable eval := ContinuousMap.measurable_eval (⟨t,hn⟩ : Iic (n:ℝ≥0))
    have hRawMap : ν.map (fun f => raw (f t)) = (Q n).map (raw ∘ eval ∘ F n) := by
      calc
        _ = (ν.map (restrict n)).map (raw ∘ eval) :=
          (Measure.map_map (hRaw.comp heval) (measurable_restrict n)).symm
        _ = ((Q n).map (F n)).map (raw ∘ eval) := congrArg _ (hν n)
        _ = _ := Measure.map_map (hRaw.comp heval) (hF n)
    have h : ∀ᵐ z ∂ν.map (fun f => raw (f t)), z ∈ S := by
      rw [hRawMap]
      apply (ae_map_iff ((hRaw.comp (heval.comp (hF n))).aemeasurable) hS).mpr
      filter_upwards [hPhysical n t hn] with ω hw
      change raw (F n ω ⟨t,hn⟩) ∈ S
      rw [← hw]
      exact (W n t ω).property
    exact (ae_of_ae_map (hRaw.comp (ContinuousMap.measurable_eval t)).aemeasurable h).mono
      fun f hf => observationIn_coe_of_mem x₀ raw (f t) hf
  · apply hasNaturalMarkovProperty_of_horizon_laws ν Q F hF hν φ hφ hX W hMeas hEq
      (transitionFamily_of_horizonKernels U M hM) M _ hNatural
    intro n s t hst ht
    rw [hM,min_eq_left (hst.trans ht),min_eq_left ht]
    rfl

end
end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
