module

public import InfiniteDyson.StieltjesFieldLimit

/-! The fixed-spectral-argument common monitor used in the localization of
Proposition 8.23 of Assiotis–Li, arXiv:2609.26386v1. The monitor is defined on
every sample path and is adapted to the original filtration. Its finiteness
and continuity follow on the common locally uniform convergence event. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal Topology

namespace InfiniteDyson

noncomputable section

/-- A locally uniform convergent sequence of continuous real functions has a
continuous pointwise supremum. Convergence supplies the necessary boundedness. -/
theorem continuous_ciSup_of_tendstoLocallyUniformly
    {Q : Type*} [TopologicalSpace Q] [LocallyCompactSpace Q]
    {u : ℕ → Q → ℝ} {v : Q → ℝ}
    (hu : ∀ n, Continuous (u n)) (hv : TendstoLocallyUniformly u v atTop) :
    Continuous (fun t => ⨆ n, u n t) := by
  have hb (t : Q) : BddAbove (range (fun n => u n t)) := (hv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)).bddAbove_range
  have hvc : Continuous v := hv.continuous (.of_forall hu)
  have hvl (t : Q) : v t ≤ ⨆ n, u n t :=
    le_of_tendsto (hv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)) (.of_forall fun n => le_ciSup (hb t) n)
  let g : ℕ → Q → ℝ := fun m t =>
    max (v t) ((Finset.range (m + 1)).sup' (by simp) (fun n => u n t))
  have hg (m : ℕ) : Continuous (g m) :=
    hvc.max (Continuous.finset_sup'_apply (by simp) (fun n _ => hu n))
  have hconv : TendstoLocallyUniformly g (fun t => ⨆ n, u n t) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have huK := (tendstoLocallyUniformly_iff_forall_isCompact.mp hv) K hK
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.mp huK) (ε / 2) hε2)
    filter_upwards [eventually_ge_atTop n₀] with m hm t ht
    have hgle : g m t ≤ ⨆ n, u n t := by
      apply max_le (hvl t)
      exact Finset.sup'_le _ _ (fun n _ => le_ciSup (hb t) n)
    have hleg : (⨆ n, u n t) ≤ g m t + ε / 2 := by
      apply ciSup_le
      intro n
      by_cases hn : n ≤ m
      · have hmem : n ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
        have hnp : u n t ≤ g m t :=
          (Finset.le_sup' (fun n => u n t) hmem).trans (le_max_right _ _)
        linarith
      · have hn' : n₀ ≤ n := by omega
        have hd := hn₀ n hn' t ht
        rw [Real.dist_eq] at hd
        have hnle : u n t < v t + ε / 2 := by
          have := (abs_lt.mp hd).1
          linarith
        have hvg : v t ≤ g m t := le_max_left _ _
        linarith
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgle)]
    linarith
  exact hconv.continuous (.of_forall hg)

/-- Extended-valued common envelope. No exceptional-path modification is used. -/
def stieltjesCommonEnvelope {Ω : Type*} (I : ℕ → Finset ℤ) (XN : ℕ → Particles Ω)
    (z w : ℂ) (t : Time) (ω : Ω) : ℝ≥0∞ :=
  ⨆ N, ENNReal.ofReal (max ‖finiteStieltjesField (I N) (XN N) t ω z‖
    ‖finiteStieltjesField (I N) (XN N) t ω w‖)

/-- Real-valued common monitor; its value is zero on paths where the extended
supremum is infinite. Almost surely that case never occurs at any time. -/
def stieltjesCommonMonitor {Ω : Type*} (I : ℕ → Finset ℤ) (XN : ℕ → Particles Ω)
    (z w : ℂ) (t : Time) (ω : Ω) : ℝ :=
  (stieltjesCommonEnvelope I XN z w t ω).toReal

theorem stieltjesCommonMonitor_eq_ciSup {Ω : Type*}
    (I : ℕ → Finset ℤ) (XN : ℕ → Particles Ω) (z w : ℂ) (t : Time) (ω : Ω) :
    stieltjesCommonMonitor I XN z w t ω =
      ⨆ N, max ‖finiteStieltjesField (I N) (XN N) t ω z‖
        ‖finiteStieltjesField (I N) (XN N) t ω w‖ := by
  simp only [stieltjesCommonMonitor, stieltjesCommonEnvelope,
    ENNReal.toReal_iSup (fun _ => ENNReal.ofReal_ne_top)]
  congr 1
  funext N
  exact ENNReal.toReal_ofReal (le_max_of_le_left (norm_nonneg _))

theorem stieltjesCommonMonitor_nonneg {Ω : Type*}
    (I : ℕ → Finset ℤ) (XN : ℕ → Particles Ω) (z w : ℂ) (t : Time) (ω : Ω) :
    0 ≤ stieltjesCommonMonitor I XN z w t ω := by
  exact ENNReal.toReal_nonneg

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration Time m} {B X : Particles Ω} {β : ℝ}

/-- The countable supremum construction preserves actual measurability in
`F t`, including on the exceptional paths. -/
theorem stronglyAdapted_stieltjesCommonMonitor
    {I : ℕ → Finset ℤ} {x : ℕ → ℤ → ℝ} {XN : ℕ → Particles Ω}
    (hXN : ∀ N, FiniteDysonSolution P F B β (I N) (x N) (XN N))
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    StronglyAdapted F (stieltjesCommonMonitor I XN z w) := by
  intro t
  have hzN (N : ℕ) := (hXN N).stronglyAdapted_finiteStieltjesField hz t
  have hwN (N : ℕ) := (hXN N).stronglyAdapted_finiteStieltjesField hw t
  let : MeasurableSpace Ω := F t
  apply Measurable.stronglyMeasurable
  unfold stieltjesCommonMonitor stieltjesCommonEnvelope
  apply ENNReal.measurable_toReal.comp
  apply Measurable.iSup
  intro N
  exact ENNReal.measurable_ofReal.comp
    ((hzN N).measurable.norm.max (hwN N).measurable.norm)


omit m in
/-- Restrict the joint locally uniform field convergence to a fixed spectral
argument, retaining locally uniform convergence in time. -/
theorem coupledLimit_timeSlice {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω} {γ : ℝ}
    {ω : Ω}
    (hω : TendstoLocallyUniformlyOn
      (fun N (q : Time × ℂ) => finiteStieltjes (a N).labels
        (fun i => XN N i q.1 ω) q.2)
      (fun q : Time × ℂ => shiftedStieltjes X γ q.1 ω q.2) atTop
      (univ ×ˢ upperHalfPlane))
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    TendstoLocallyUniformly
      (fun N t => finiteStieltjesField (a N).labels (XN N) t ω z)
      (fun t => shiftedStieltjes X γ t ω z) atTop := by
  apply tendstoLocallyUniformlyOn_univ.mp
  exact hω.comp (fun t : Time => (t, z)) (fun _ _ => ⟨mem_univ _, hz⟩)
    (continuous_id.prodMk continuous_const).continuousOn

/-- On the common convergence event the exact countable supremum is finite at
every time, continuous, and dominates every member of the finite sequence. -/
theorem ae_stieltjesCommonMonitor_of_coupledLimit
    {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω} {γ : ℝ}
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hlim : CoupledLimit P a XN X γ)
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    ∀ᵐ ω ∂P,
      Continuous (fun t => stieltjesCommonMonitor (fun N => (a N).labels) XN z w t ω) ∧
      (∀ t, stieltjesCommonEnvelope (fun N => (a N).labels) XN z w t ω ≠ ⊤) ∧
      ∀ N t,
        ‖finiteStieltjesField (a N).labels (XN N) t ω z‖ ≤
          stieltjesCommonMonitor (fun N => (a N).labels) XN z w t ω ∧
        ‖finiteStieltjesField (a N).labels (XN N) t ω w‖ ≤
          stieltjesCommonMonitor (fun N => (a N).labels) XN z w t ω := by
  have hc := ae_all_iff.mpr fun N => (hXN N).2
  filter_upwards [hlim, hc] with ω hω hC
  let u : ℕ → Time → ℝ := fun N t =>
    max ‖finiteStieltjesField (a N).labels (XN N) t ω z‖
      ‖finiteStieltjesField (a N).labels (XN N) t ω w‖
  have hslice {v : ℂ} (hv : v ∈ upperHalfPlane) := coupledLimit_timeSlice hω.2.2 hv
  have hu : TendstoLocallyUniformly u
      (fun t => max ‖shiftedStieltjes X γ t ω z‖ ‖shiftedStieltjes X γ t ω w‖) atTop :=
    lipschitzWith_max.uniformContinuous.comp_tendstoLocallyUniformly
      ((uniformContinuous_norm.comp_tendstoLocallyUniformly (hslice hz)).prodMk
        (uniformContinuous_norm.comp_tendstoLocallyUniformly (hslice hw)))
  have huc (N : ℕ) : Continuous (u N) := by
    have hfield {v : ℂ} (hv : v ∈ upperHalfPlane) :
        Continuous (fun t => finiteStieltjesField (a N).labels (XN N) t ω v) := by
      apply continuous_timeSlice_of_continuousOn (z := v) _ hv
      simpa only [Function.iterate_zero, id_eq, finiteStieltjesField] using
        continuousOn_iterated_spectralDerivative_finiteStieltjes (a N).labels
          (fun (s : Time) i => XN N i s ω) (hC N).1 0
    exact (hfield hz).norm.max (hfield hw).norm
  have hb (t : Time) : BddAbove (range (fun N => u N t)) :=
    (hu.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)).bddAbove_range
  refine ⟨?_, ?_, ?_⟩
  · simpa only [stieltjesCommonMonitor_eq_ciSup] using
      continuous_ciSup_of_tendstoLocallyUniformly huc hu
  · intro t
    obtain ⟨C, hC⟩ := hb t
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    apply iSup_le
    intro N
    exact ENNReal.ofReal_le_ofReal (hC (mem_range_self N))
  · intro N t
    rw [stieltjesCommonMonitor_eq_ciSup]
    have h := le_ciSup (hb t) N
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- The common monitor, and therefore every finite Stieltjes field at `z,w`,
is bounded on every bounded time horizon, on one probability-one event. -/
theorem ae_stieltjesCommonMonitor_bounded_prefix
    {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω} {γ : ℝ}
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hlim : CoupledLimit P a XN X γ)
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    ∀ᵐ ω ∂P, ∀ T : Time, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T,
      stieltjesCommonMonitor (fun N => (a N).labels) XN z w t ω ≤ C ∧
      ∀ N, ‖finiteStieltjesField (a N).labels (XN N) t ω z‖ ≤ C ∧
        ‖finiteStieltjesField (a N).labels (XN N) t ω w‖ ≤ C := by
  filter_upwards [ae_stieltjesCommonMonitor_of_coupledLimit hXN hlim hz hw] with ω hω T
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : Time) T) hω.1.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht
  have hb := (le_abs_self _).trans (hC t ⟨bot_le, ht⟩)
  have hbound := hb.trans (le_max_left C 0)
  exact ⟨hbound, fun N => ⟨((hω.2.2 N t).1).trans hbound,
    ((hω.2.2 N t).2).trans hbound⟩⟩

end
end InfiniteDyson
