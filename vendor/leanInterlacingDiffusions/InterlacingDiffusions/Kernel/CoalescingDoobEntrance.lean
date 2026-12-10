module

public import InterlacingDiffusions.Kernel.EntranceDensityConsistency
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity
public import InterlacingDiffusions.Analysis.AppendixEntranceDensity

/-! The actual confluent Doob density of Appendix 6 defines a subconsistent
measure on the strict chamber. Unit mass near time zero is isolated as a
separate condition before invoking Corollary 2.20. -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions

/-- Choose strictly ordered starts in the physical interval approaching
an interior coincidence point. -/
theorem exists_interior_coalescing_sequence (n : ℕ) {I : Set ℝ} {x : ℝ}
    (hI : IsOpen I) (hx : x ∈ I) :
    ∃ z : ℕ → interiorStrictChamber I n,
      Tendsto (fun j => (z j).val) atTop (coalescingStarts n x) := by
  letI : (coalescingStarts n x).NeBot := coalescingStarts_neBot n x
  letI : (coalescingStarts n x).IsCountablyGenerated := by
    unfold coalescingStarts
    infer_instance
  obtain ⟨z,hz⟩ := (coalescingStarts n x).exists_seq_tendsto
  have hm : ∀ᶠ w in coalescingStarts n x, ∀ i : Fin n, w i ∈ I :=
    eventually_all.mpr fun i => (tendsto_coalescingStarts_apply x i).eventually (hI.mem_nhds hx)
  have hA : ∀ᶠ w in coalescingStarts n x, w ∈ interiorStrictChamber I n := by
    filter_upwards [eventually_coalescingStarts_strictMono x,hm] with w hw hi
    exact ⟨hw,hi⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually hA)
  exact ⟨fun j => ⟨z (j+N),hN _ (Nat.le_add_left N j)⟩,hz.comp (tendsto_add_atTop_nat N)⟩

variable {n : ℕ} {I : Set ℝ}
  (μ : Measure (interiorStrictChamber I n)) [SigmaFinite μ]
  (p : ℝ≥0 → ℝ → ℝ → ℝ) (h : Fin n → ℝ → ℝ) (rate x : ℝ)

/-- The Doob row with the exact real determinant and eigenvalue convention
used in the confluent limit. -/
def strictDoobDeterminantDensity (t : ℝ≥0)
    (u y : interiorStrictChamber I n) : ℝ≥0∞ :=
  ENNReal.ofReal (doobDeterminantDensity (p t) h t rate y.val u.val)

/-- The Wronskian limit in Appendix 6, on the physical terminal chamber. -/
def confluentDoobDeterminantDensity (t : ℝ≥0) (y : interiorStrictChamber I n) : ℝ≥0∞ :=
  if t = 0 then 0 else ENNReal.ofReal (Real.exp (-rate * t) * evaluationDeterminant h y.val *
    (derivativeDeterminant (fun j r => p t r (y.val j)) x / derivativeDeterminant h x))

/-- The limit measure, whose short-time mass is a separate analytic
obligation in the general coincidence construction. -/
def confluentDoobDeterminantMeasure (t : ℝ≥0) : Measure (interiorStrictChamber I n) :=
  μ.withDensity (confluentDoobDeterminantDensity (I := I) p h rate x t)

local notation "G" => (fun t => densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t))
local notation "ν" => confluentDoobDeterminantMeasure μ p h rate x

/-- The exact strict Doob densities converge at each terminal point
along a sequence of strict starts approaching a common interior point. -/
theorem tendsto_strictDoobDeterminantDensity_confluent
    (hh : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    {t : ℝ≥0} (ht : 0 < t)
    (hp : ∀ y ∈ I, ContDiffAt ℝ (n-1 : ℕ) (fun z => p t z y) x)
    {u : ℕ → interiorStrictChamber I n}
    (hu : Tendsto (fun j => (u j).val) atTop (coalescingStarts n x))
    (y : interiorStrictChamber I n) :
    Tendsto (fun j => strictDoobDeterminantDensity (I := I) p h rate t (u j) y) atTop
      (𝓝 (confluentDoobDeterminantDensity (I := I) p h rate x t y)) := by
  have hL := tendsto_doobDeterminantDensity_derivative (p := p t) (t := (t : ℝ)) (rate := rate)
    (y := y.val) hh hW (fun j => hp _ (y.property.2 j))
  have hC := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hL.comp hu)
  simpa only [confluentDoobDeterminantDensity,if_neg ht.ne',strictDoobDeterminantDensity,Function.comp_def]
    using hC

/-- Turn the pointwise confluent determinant limit into a subprobability
measure and a subconsistency inequality for the actual determinant chain. -/
theorem confluentDoobDeterminant_subconsistent (hI : IsOpen I) (hx : x ∈ I)
    (hh : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    (hp : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ (n-1 : ℕ) (fun z => p t z y) x)
    (hg : ∀ t, Measurable (uncurry (strictDoobDeterminantDensity (I := I) p h rate t)))
    (hMass : ∀ t > 0, IsMarkovKernel (G t))
    (hCK : ∀ s t, 0 < s → 0 < t → G t ∘ₖ G s = G (s+t)) :
    (∀ t > 0, ν t univ ≤ 1) ∧ ∀ s t, 0 < s → 0 < t → G t ∘ₘ ν s ≤ ν (s+t) := by
  obtain ⟨z,hz⟩ := exists_interior_coalescing_sequence n hI hx
  let F (j : ℕ) (t : ℝ≥0) := strictDoobDeterminantDensity (I := I) p h rate t (z j)
  let f := confluentDoobDeterminantDensity (I := I) p h rate x
  have hLim (t : ℝ≥0) (ht : 0 < t) (y : interiorStrictChamber I n) :
      Tendsto (fun j => F j t y) atTop (𝓝 (f t y)) :=
    tendsto_strictDoobDeterminantDensity_confluent p h rate x hh hW ht (hp t ht) hz y
  have hFM (j : ℕ) (t : ℝ≥0) : Measurable (F j t) := (hg t).of_uncurry_left
  have hf (t : ℝ≥0) : Measurable (f t) := by
    rcases eq_zero_or_pos t with h₀ | ht
    · subst t
      unfold f confluentDoobDeterminantDensity
      simp
    · exact measurable_of_tendsto_metrizable (fun k => hFM k t) (tendsto_pi_nhds.mpr (hLim t ht))
  have hRow (j : ℕ) (t : ℝ≥0) : μ.withDensity (F j t) = G t (z j) :=
    (densityKernel_apply μ (hg t) (z j)).symm
  apply density_limits_subconsistent _ hg (fun _ _ _ => ENNReal.ofReal_ne_top) F f hFM hf
    (fun t ht => Eventually.of_forall (hLim t ht))
  · intro j t ht
    letI := hMass t ht
    rw [hRow,measure_univ]
  · intro j s t hs ht
    change G t ∘ₘ μ.withDensity (F j s) = μ.withDensity (F j (s+t))
    rw [hRow,hRow,← Kernel.comp_apply,hCK s t hs ht]

/-- The remaining normalization can be verified at short times only.
The resulting literal confluent family is consistent at all positive times. -/
theorem confluentDoobDeterminant_entranceLaw_of_mass_at_zero (hI : IsOpen I) (hx : x ∈ I)
    (hh : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    (hp : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ (n-1 : ℕ) (fun z => p t z y) x)
    (hg : ∀ t, Measurable (uncurry (strictDoobDeterminantDensity (I := I) p h rate t)))
    (hMass : ∀ t > 0, IsMarkovKernel (G t))
    (hCK : ∀ s t, 0 < s → 0 < t → G t ∘ₖ G s = G (s+t))
    (hLimit : Tendsto (fun t => ν t univ) (𝓝[Ioi 0] 0) (𝓝 1)) :
    (∀ t > 0, IsProbabilityMeasure (ν t)) ∧ IsKernelEntranceLaw G ν := by
  obtain ⟨hSubprob,hSubcons⟩ := confluentDoobDeterminant_subconsistent μ p h rate x hI hx hh hW hp hg hMass hCK
  exact kernelEntranceLaw_of_subconsistent_mass_at_zero G ν hMass hSubprob hSubcons hLimit

end InterlacingDiffusions
