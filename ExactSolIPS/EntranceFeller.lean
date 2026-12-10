module

public import ExactSolIPS.DoobContinuity
public import ExactSolIPS.NoncollidingEntranceGrid
public import ExactSolIPS.ReflectedBiorthogonality
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace ExactSolIPS

noncomputable section

/-- Strict order and physical membership are both open conditions. -/
theorem isOpen_strictChamber (I : Interval) (N : ℕ) :
    IsOpen {x : Fin N → ℝ | strictChamber I x} := by
  change IsOpen ({x : Fin N → ℝ | ∀ j, x j ∈ I.carrier} ∩
    {x : Fin N → ℝ | StrictMono x})
  apply IsOpen.inter
  · simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun j => I.isOpen_carrier.preimage (continuous_apply j))
  · simp only [StrictMono, Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (fun j =>
      isOpen_iInter_of_finite (fun _ : i < j => isOpen_lt (continuous_apply i) (continuous_apply j))))

private def openCutoff {α : Type*} [MetricSpace α] (s : Set α) (n : ℕ) (y : α) : ℝ :=
  min 1 ((n : ℝ) * Metric.infDist y sᶜ)

private theorem continuous_openCutoff {α : Type*} [MetricSpace α] (s : Set α) (n : ℕ) :
    Continuous (openCutoff s n) :=
  continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt sᶜ))

private theorem openCutoff_bounds {α : Type*} [MetricSpace α] (s : Set α) (n : ℕ) (y : α) :
    0 ≤ openCutoff s n y ∧ openCutoff s n y ≤ 1 :=
  ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg), min_le_left _ _⟩

private theorem continuous_openCutoff_mul {α : Type*} [MetricSpace α] {s : Set α} (hs : IsOpen s)
    {f : α → ℝ} (hf : ContinuousOn f s) (B : ℝ) (hB : ∀ y, ‖f y‖ ≤ B) (n : ℕ) :
    Continuous (fun y => openCutoff s n y * f y) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : y ∈ s
  · exact (continuous_openCutoff s n).continuousAt.mul ((hf y hy).continuousAt (hs.mem_nhds hy))
  · have hzero : openCutoff s n y = 0 := by
      simp [openCutoff, Metric.infDist_zero_of_mem (show y ∈ sᶜ from hy)]
    rw [ContinuousAt, hzero, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) ?_
      (show Tendsto (fun z => openCutoff s n z * B) (𝓝 y) (𝓝 0) by
        simpa only [hzero, zero_mul] using
          ((continuous_openCutoff s n).tendsto y).mul (tendsto_const_nhds (x := B)))
    intro z
    rw [norm_mul, Real.norm_of_nonneg (openCutoff_bounds s n z).1]
    exact mul_le_mul_of_nonneg_left (hB z) (openCutoff_bounds s n z).1

private theorem tendsto_openCutoff_one {α : Type*} [MetricSpace α] {s : Set α} (hs : IsOpen s)
    (hne : sᶜ.Nonempty) {y : α} (hy : y ∈ s) :
    Tendsto (fun n => openCutoff s n y) atTop (𝓝 1) := by
  have hd : 0 < Metric.infDist y sᶜ :=
    (hs.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa only [mem_compl_iff, not_not] using hy)
  obtain ⟨n, hn⟩ := exists_nat_gt (Metric.infDist y sᶜ)⁻¹
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hnm
  apply Eq.symm
  apply min_eq_left
  have hc : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  have hh : (Metric.infDist y sᶜ)⁻¹ ≤ (m : ℝ) := hn.le.trans hc
  exact (inv_le_iff_one_le_mul₀ hd).mp hh

/-- Weak convergence extends to bounded Borel tests that are continuous on an
open set carrying the full limiting measure. A bounded continuous cutoff
controls the error under the approximating measures. -/
theorem tendsto_integral_of_weak_of_continuousOn_open
    {α ι : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
    {l : Filter ι} {ν : Measure α} [IsFiniteMeasure ν] {μ : ι → Measure α}
    (hfinite : ∀ᶠ i in l, IsFiniteMeasure (μ i))
    (hweak : ∀ g : α → ℝ, Continuous g → (∃ B : ℝ, ∀ y, ‖g y‖ ≤ B) →
      Tendsto (fun i => ∫ y, g y ∂μ i) l (𝓝 (∫ y, g y ∂ν)))
    {s : Set α} (hs : IsOpen s) (hν : ∀ᵐ y ∂ν, y ∈ s)
    {f : α → ℝ} (hf : Measurable f) (hcont : ContinuousOn f s)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ y, ‖f y‖ ≤ B) :
    Tendsto (fun i => ∫ y, f y ∂μ i) l (𝓝 (∫ y, f y ∂ν)) := by
  by_cases hne : sᶜ.Nonempty
  · let c (n : ℕ) := openCutoff s n
    let d (n : ℕ) (y : α) := B * (1 - c n y)
    let g (n : ℕ) (y : α) := c n y * f y
    have hdcont (n : ℕ) : Continuous (d n) :=
      continuous_const.mul (continuous_const.sub (continuous_openCutoff s n))
    have hd0 (n : ℕ) (y : α) : 0 ≤ d n y :=
      mul_nonneg hB0 (sub_nonneg.mpr (openCutoff_bounds s n y).2)
    have hdB (n : ℕ) (y : α) : ‖d n y‖ ≤ B := by
      rw [Real.norm_of_nonneg (hd0 n y)]
      exact mul_le_of_le_one_right hB0 (sub_le_self _ (openCutoff_bounds s n y).1)
    have hgcont (n : ℕ) : Continuous (g n) := continuous_openCutoff_mul hs hcont B hB n
    have hgB (n : ℕ) (y : α) : ‖g n y‖ ≤ B := by
      change ‖c n y * f y‖ ≤ B
      rw [norm_mul, Real.norm_of_nonneg (openCutoff_bounds s n y).1]
      exact (mul_le_mul_of_nonneg_right (openCutoff_bounds s n y).2 (norm_nonneg _)).trans
        (by simpa only [one_mul] using hB y)
    have hlim : Tendsto (fun n => ∫ y, d n y ∂ν) atTop (𝓝 0) := by
      simpa only [integral_zero] using
        (tendsto_integral_of_dominated_convergence (fun _ : α => B)
          (F := d) (f := fun _ => 0) (fun n => (hdcont n).measurable.aestronglyMeasurable)
          (integrable_const B) (fun n => ae_of_all _ (hdB n)) (by
            filter_upwards [hν] with y hy
            simpa only [sub_self, mul_zero] using
              (tendsto_const_nhds (x := B)).mul
                ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_openCutoff_one hs hne hy))))
    have err (n : ℕ) (ρ : Measure α) [IsFiniteMeasure ρ] :
        dist (∫ y, f y ∂ρ) (∫ y, g n y ∂ρ) ≤ ∫ y, d n y ∂ρ := by
      have hfi := Integrable.of_bound (μ := ρ) hf.aestronglyMeasurable B (ae_of_all _ hB)
      have hgi := Integrable.of_bound (μ := ρ) (hgcont n).measurable.aestronglyMeasurable B
        (ae_of_all _ (hgB n))
      rw [Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub hfi hgi]
      apply norm_integral_le_of_norm_le (Integrable.of_bound (μ := ρ)
        (hdcont n).measurable.aestronglyMeasurable B (ae_of_all _ (hdB n)))
      filter_upwards [] with y
      change ‖f y - c n y * f y‖ ≤ B * (1 - c n y)
      rw [← one_sub_mul, norm_mul, Real.norm_of_nonneg
        (sub_nonneg.mpr (openCutoff_bounds s n y).2), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB y) (sub_nonneg.mpr (openCutoff_bounds s n y).2)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 (ε / 4) (by positivity)).exists
    have hdlim := hweak (d n) (hdcont n) ⟨B, hdB n⟩
    have hglim := hweak (g n) (hgcont n) ⟨B, hgB n⟩
    filter_upwards [hfinite, (tendsto_order.mp hdlim).2 (ε / 2) (by linarith),
      (Metric.tendsto_nhds.mp hglim) (ε / 4) (by positivity)] with i hi hdi hgi
    let := hi
    have h₁ := err n (μ i)
    have h₂ := err n ν
    have htri := dist_triangle4 (∫ y, f y ∂μ i) (∫ y, g n y ∂μ i)
      (∫ y, g n y ∂ν) (∫ y, f y ∂ν)
    rw [dist_comm (∫ y, g n y ∂ν)] at htri
    linarith
  · have hcompl : sᶜ = ∅ := not_nonempty_iff_eq_empty.mp hne
    have huniv : s = univ := by
      simpa only [compl_compl, compl_empty] using congrArg (fun t : Set α => tᶜ) hcompl
    exact hweak f (continuousOn_univ.mp (huniv ▸ hcont)) ⟨B, hB⟩

/-- The weak entrance limit admits every bounded Borel test
continuous on the open strict chamber. -/
theorem NoncollidingSemigroup.entranceLimit_continuousOn_strict
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (t : ℝ≥0) (ht : 0 < t)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x)
    (f : (Fin N → ℝ) → ℝ) (hf : Measurable f)
    (hc : ContinuousOn f {y | strictChamber I y}) (B : ℝ) (hB : ∀ y, ‖f y‖ ≤ B) :
    Tendsto (fun a => ∫ y, f y ∂Q.transition t a)
      (𝓝[{a | strictChamber I a}] x) (𝓝 (∫ y, f y ∂Q.transition t x)) := by
  let := Q.probability t x hx
  apply tendsto_integral_of_weak_of_continuousOn_open _ (Q.entranceLimit t ht x hx)
    (isOpen_strictChamber I N) (Q.positiveTimeSupport t ht x hx) hf hc B
    ((norm_nonneg (f x)).trans (hB x)) hB
  filter_upwards [self_mem_nhdsWithin] with a ha
  let := Q.probability t a ⟨ha.1, ha.2.monotone⟩
  infer_instance

/-- A positive first leg allows the semigroup to use the strict-state
Markov kernel on its second leg. -/
theorem NoncollidingSemigroup.transition_eq_comp_strict
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (s t : ℝ≥0) (hs : 0 < s)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) :
    Q.transition (s+t) x =
      (Q.markovKernel t ∘ₖ Kernel.const Unit (Q.transition s x)) () := by
  ext A hA
  rw [Kernel.comp_apply' _ _ _ hA, Kernel.const_apply, Q.compose s t x hx A hA]
  apply lintegral_congr_ae
  filter_upwards [Q.positiveTimeSupport s hs x hx] with z hz
  rw [Q.markovKernel_apply t z hz]

/-- Positive-time smoothing upgrades the prescribed weak entrance limit to
convergence against every bounded Borel test. -/
theorem NoncollidingSemigroup.entranceLimit_boundedBorel
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (t : ℝ≥0) (ht : 0 < t)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x)
    (f : (Fin N → ℝ) → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ y, ‖f y‖ ≤ B) :
    Tendsto (fun a => ∫ y, f y ∂Q.transition t a)
      (𝓝[{a | strictChamber I a}] x) (𝓝 (∫ y, f y ∂Q.transition t x)) := by
  let s : ℝ≥0 := t/2
  have hs : 0 < s := div_pos ht (by norm_num)
  have hss : s + s = t := add_halves t
  let g (z : Fin N → ℝ) := ∫ y, f y ∂Q.markovKernel s z
  have hg : Measurable g := hf.stronglyMeasurable.integral_kernel.measurable
  have hgB (z : Fin N → ℝ) : ‖g z‖ ≤ B := by
    exact (norm_integral_le_of_norm_le_const (μ := Q.markovKernel s z)
      (ae_of_all _ hB)).trans_eq (by simp)
  have hgc : ContinuousOn g {z | strictChamber I z} := by
    apply (Q.continuousOn_boundedTest s hs f hf B hB).congr
    intro z hz
    change (∫ y, f y ∂Q.markovKernel s z) = _
    rw [Q.markovKernel_apply s z hz]
  have heq (a : Fin N → ℝ) (ha : Direction.up.chamber I a) :
      (∫ y, f y ∂Q.transition t a) = ∫ z, g z ∂Q.transition s a := by
    let := Q.probability s a ha
    rw [← hss, Q.transition_eq_comp_strict s s hs a ha]
    rw [Kernel.integral_comp (Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB))]
    rfl
  rw [heq x hx]
  apply (Q.entranceLimit_continuousOn_strict s hs x hx g hg hgc B hgB).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (heq a ⟨ha.1,ha.2.monotone⟩).symm

/-- The convergence of the actual positive-time entrance measures propagates
through every fixed finite sequence of later observation kernels. Tests may
depend on the entire chronological history. -/
theorem NoncollidingSemigroup.tendsto_entranceHistoryLaw_integral
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (τ : ℕ → ℝ≥0) (hτ₁ : 0 < τ 1)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x)
    (m : ℕ) (f : ChainHistory N m → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : ∀ y, ‖f y‖ ≤ B) :
    Tendsto (fun a => ∫ y, f y ∂Q.entranceHistoryLaw τ a m)
      (𝓝[{a | strictChamber I a}] x) (𝓝 (∫ y, f y ∂Q.entranceHistoryLaw τ x m)) := by
  induction m with
  | zero =>
    exact tendsto_const_nhds
  | succ m ih =>
    cases m with
    | zero =>
      let g (y : Fin N → ℝ) := f ((), y)
      have hg : Measurable g := hf.comp measurable_prodMk_left
      have heq (a : Fin N → ℝ) (ha : Direction.up.chamber I a) :
          (∫ y, f y ∂Q.entranceHistoryLaw τ a 1) = ∫ z, g z ∂Q.transition (τ 1) a := by
        rw [Q.entranceHistoryLaw_one τ a ha]
        exact integral_map measurable_prodMk_left.aemeasurable hf.aestronglyMeasurable
      rw [heq x hx]
      apply (Q.entranceLimit_boundedBorel (τ 1) hτ₁ x hx g hg B (fun y => hB ((), y))).congr'
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact (heq a ⟨ha.1,ha.2.monotone⟩).symm
    | succ m =>
      let κ := Q.entranceHistoryStep τ x (m+1)
      let := Q.isMarkovKernel_entranceHistoryStep τ x hx (m+1)
      let g (h : ChainHistory N (m+1)) := ∫ y, f (h, y) ∂κ h
      have hg : Measurable g := hf.stronglyMeasurable.integral_kernel_prod_right'.measurable
      have hgB (h : ChainHistory N (m+1)) : ‖g h‖ ≤ B := by
        exact (norm_integral_le_of_norm_le_const (μ := κ h)
          (ae_of_all _ (fun y => hB (h, y)))).trans_eq (by simp)
      have heq (a : Fin N → ℝ) (ha : Direction.up.chamber I a) :
          (∫ y, f y ∂Q.entranceHistoryLaw τ a (m+2)) =
            ∫ h, g h ∂Q.entranceHistoryLaw τ a (m+1) := by
        let := Q.isProbabilityMeasure_entranceHistoryLaw τ a ha (m+1)
        change (∫ y, f y ∂(Q.entranceHistoryLaw τ a (m+1) ⊗ₘ κ)) =
          ∫ h, g h ∂Q.entranceHistoryLaw τ a (m+1)
        exact Measure.integral_compProd
          (Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB))
      rw [heq x hx]
      apply (ih g hg hgB).congr'
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact (heq a ⟨ha.1,ha.2.monotone⟩).symm

end
end ExactSolIPS
