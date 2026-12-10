module

public import InterlacingDiffusions.Kernel.IntertwinedEntranceLaw
public import InterlacingDiffusions.Kernel.DensityComposition
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! An almost-everywhere limit of positive-time transition densities has
subprobability mass and is subconsistent. A short-time mass limit equal
to one then suffices for an actual entrance law at every positive time. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [SigmaFinite μ]

/-- Push a law given by a density through another density kernel. -/
theorem densityKernel_comp_withDensity {f : A → ℝ≥0∞} {g : A → A → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable (uncurry g)) :
    densityKernel μ g ∘ₘ μ.withDensity f = μ.withDensity (fun y => ∫⁻ x, f x * g x y ∂μ) := by
  have h₁ : Measurable (uncurry (fun (_ : Unit) => f)) := hf.comp measurable_snd
  have h₂ := measurable_density_convolution μ h₁ hg
  have h := congrArg (fun K : Kernel Unit A => K ()) (densityKernel_comp μ μ h₁ hg)
  rw [Kernel.comp_apply,densityKernel_apply _ h₁,densityKernel_apply _ h₂] at h
  exact h

/-- Fatou's lemma gives the mass bound and subconsistency of the
pointwise sequential limit. This consumes exact density kernels and
requires no domination over the whole state space. -/
theorem density_limits_subconsistent
    (g : ℝ≥0 → A → A → ℝ≥0∞) (hg : ∀ t, Measurable (uncurry (g t)))
    (hFin : ∀ t x y, g t x y ≠ ⊤)
    (F : ℕ → ℝ≥0 → A → ℝ≥0∞) (f : ℝ≥0 → A → ℝ≥0∞)
    (hF : ∀ j t, Measurable (F j t)) (hf : ∀ t, Measurable (f t))
    (hLimit : ∀ t > 0, ∀ᵐ y ∂μ, Tendsto (fun j => F j t y) atTop (𝓝 (f t y)))
    (hMass : ∀ j t, 0 < t → (μ.withDensity (F j t)) univ ≤ 1)
    (hCons : ∀ j, IsKernelEntranceLaw (fun t => densityKernel μ (g t))
      (fun t => μ.withDensity (F j t))) :
    (∀ t > 0, (μ.withDensity (f t)) univ ≤ 1) ∧
      ∀ s t, 0 < s → 0 < t → densityKernel μ (g t) ∘ₘ μ.withDensity (f s) ≤ μ.withDensity (f (s+t)) := by
  constructor
  · intro t ht
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      _ = ∫⁻ y, liminf (fun j => F j t y) atTop ∂μ := lintegral_congr_ae
        ((hLimit t ht).mono fun _ h => h.liminf_eq.symm)
      _ ≤ liminf (fun j => ∫⁻ y, F j t y ∂μ) atTop := lintegral_liminf_le (fun j => hF j t)
      _ ≤ 1 := by
        have hBound : ∀ j, (∫⁻ y, F j t y ∂μ) ≤ 1 := by
          intro j
          simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hMass j t ht
        simpa only [liminf_const] using
          (liminf_le_liminf (show ∀ᶠ j in atTop, (∫⁻ y, F j t y ∂μ) ≤ (fun _ : ℕ => (1 : ℝ≥0∞)) j from
            Eventually.of_forall hBound))
  · intro s t hs ht
    rw [densityKernel_comp_withDensity (hf s) (hg t)]
    apply withDensity_mono
    have hEq (j : ℕ) : (fun y => ∫⁻ x, F j s x * g t x y ∂μ) =ᵐ[μ] F j (s+t) := by
      have h := hCons j s t hs ht
      change densityKernel μ (g t) ∘ₘ μ.withDensity (F j s) = μ.withDensity (F j (s+t)) at h
      rw [densityKernel_comp_withDensity (hF j s) (hg t)] at h
      apply (withDensity_eq_iff_of_sigmaFinite ?_ (hF j (s+t)).aemeasurable).1 h
      exact ((measurable_density_convolution μ
        (show Measurable (uncurry (fun (_ : Unit) => F j s)) from (hF j s).comp measurable_snd)
        (hg t)).of_uncurry_left (x := ())).aemeasurable
    filter_upwards [ae_all_iff.mpr hEq,hLimit (s+t) (add_pos hs ht)] with y hY hFinal
    have hLim : ∀ᵐ x ∂μ, Tendsto (fun j => F j s x * g t x y) atTop (𝓝 (f s x * g t x y)) :=
      (hLimit s hs).mono fun x h => ENNReal.Tendsto.mul_const h (Or.inr (hFin t x y))
    calc
      _ = ∫⁻ x, liminf (fun j => F j s x * g t x y) atTop ∂μ :=
        lintegral_congr_ae (hLim.mono fun _ h => h.liminf_eq.symm)
      _ ≤ liminf (fun j => ∫⁻ x, F j s x * g t x y ∂μ) atTop :=
        lintegral_liminf_le (fun j => (hF j s).mul ((hg t).of_uncurry_right))
      _ = f (s+t) y := by rw [show (fun j => ∫⁻ x, F j s x * g t x y ∂μ) =
          (fun j => F j (s+t) y) from funext hY,hFinal.liminf_eq]

/-- Once the density limit has mass tending to one at the initial time,
subconsistency and Markov conservation recover unit mass at every time
and promote all the subconsistency inequalities to equalities. -/
theorem kernelEntranceLaw_of_subconsistent_mass_at_zero
    (K : ℝ≥0 → Kernel A A) (ν : ℝ≥0 → Measure A)
    (hK : ∀ t > 0, IsMarkovKernel (K t))
    (hSubprob : ∀ t > 0, ν t univ ≤ 1)
    (hSubcons : ∀ s t, 0 < s → 0 < t → K t ∘ₘ ν s ≤ ν (s+t))
    (hLimit : Tendsto (fun t => ν t univ) (𝓝[Ioi 0] 0) (𝓝 1)) :
    (∀ t > 0, IsProbabilityMeasure (ν t)) ∧ IsKernelEntranceLaw K ν := by
  have hPreserve (t : ℝ≥0) (ht : 0 < t) (m : Measure A) : (K t ∘ₘ m) univ = m univ := by
    letI := hK t ht
    rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
    simp
  have hOne (T : ℝ≥0) (hT : 0 < T) : ν T univ = 1 := by
    apply (hSubprob T hT).antisymm
    have hPos : ∀ᶠ s : ℝ≥0 in 𝓝[Ioi 0] 0, s ∈ Ioi 0 := self_mem_nhdsWithin
    have hLt : ∀ᶠ s : ℝ≥0 in 𝓝[Ioi 0] 0, s ∈ Iio T :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)
    apply le_of_tendsto hLimit
    filter_upwards [hPos,hLt] with s hs ht
    have hLag : 0 < T-s := tsub_pos_of_lt ht
    have hTime : s + (T-s) = T := by
      rw [add_comm,tsub_add_cancel_of_le (show s ≤ T from ht.le)]
    have h := hSubcons s (T-s) hs hLag univ
    rwa [hPreserve _ hLag,hTime] at h
  refine ⟨fun t ht => ⟨hOne t ht⟩,?_⟩
  intro s t hs ht
  letI : IsProbabilityMeasure (ν s) := ⟨hOne s hs⟩
  letI := hK t ht
  apply Measure.eq_of_le_of_measure_univ_eq (hSubcons s t hs ht)
  rw [hPreserve t ht,hOne s hs,hOne (s+t) (add_pos hs ht)]

end InterlacingDiffusions
