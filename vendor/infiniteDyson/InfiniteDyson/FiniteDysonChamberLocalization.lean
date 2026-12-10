module

public import InfiniteDyson.FiniteDysonBackwardMartingale
public import InfiniteDyson.OriginalThresholdStop
public import InterlacingDiffusions.Kernel.GaussianSemigroup
public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorMarkovLaw

/-! Every finite Dyson trajectory has compact initial segments inside the
strict chamber. We realize these compact segments by closed-level stops in
the original filtration, for use in the finite transition identity. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions InterlacingDiffusions.Analysis
open scoped NNReal ENNReal Topology BigOperators

namespace InfiniteDyson

/-- The radius and the positive inverse gaps are finite on each strict row. -/
def dysonChamberMonitor {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ‖y‖ + ∑ i, ∑ j, if i < j then (y j - y i)⁻¹ else 0

/-- A closed bounded subchamber, with an explicit lower bound on each gap. -/
def dysonCompactChamber (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) :=
  {y | ‖y‖ ≤ R ∧ ∀ i j : Fin n, i < j → R⁻¹ ≤ y j - y i}

theorem isCompact_dysonCompactChamber (n : ℕ) (R : ℝ) :
    IsCompact (dysonCompactChamber n R) := by
  have he : dysonCompactChamber n R =
      Metric.closedBall (0 : Fin n → ℝ) R ∩
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j, {y : Fin n → ℝ | R⁻¹ ≤ y j - y i} := by
    ext y
    simp [dysonCompactChamber, Metric.mem_closedBall, dist_zero_right]
  rw [he]
  exact (isCompact_closedBall _ _).inter_right
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_apply j).sub (continuous_apply i)))

theorem dysonCompactChamber_subset {n : ℕ} {R : ℝ} (hR : 0 < R) :
    dysonCompactChamber n R ⊆ strictChamber n := by
  intro y hy i j hij
  exact sub_pos.mp ((inv_pos.mpr hR).trans_le (hy.2 i j hij))

theorem measurable_dysonChamberMonitor (n : ℕ) : Measurable (@dysonChamberMonitor n) := by
  unfold dysonChamberMonitor
  apply continuous_norm.measurable.add
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  by_cases h : i < j
  · simp only [ite_eq_left h]
    exact ((measurable_pi_apply j).sub (measurable_pi_apply i)).inv
  · simp only [ite_eq_right h]
    exact measurable_const

theorem continuous_dysonChamberMonitor_of_strict_path {n : ℕ} {T : Type*}
    [TopologicalSpace T] {Y : T → Fin n → ℝ} (hc : Continuous Y)
    (hY : ∀ r, StrictMono (Y r)) :
    Continuous (fun t => dysonChamberMonitor (Y t)) := by
  unfold dysonChamberMonitor
  apply hc.norm.add
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  by_cases hij : i < j
  · simp only [ite_eq_left hij]
    exact ((((continuous_apply j).comp hc).sub ((continuous_apply i).comp hc)).inv₀
      fun r => (sub_pos.mpr (hY r hij)).ne')
  · simp only [ite_eq_right hij]
    exact continuous_const

theorem mem_dysonCompactChamber_of_monitor {n : ℕ} {R : ℝ} (hR : 0 < R)
    {y : Fin n → ℝ} (hy : StrictMono y) (hM : dysonChamberMonitor y ≤ R) :
    y ∈ dysonCompactChamber n R := by
  classical
  let term := fun i j : Fin n => if i < j then (y j - y i)⁻¹ else 0
  have hterm (i j : Fin n) : 0 ≤ term i j := by
    by_cases h : i < j
    · simpa only [term, ite_eq_left h] using (inv_pos.mpr (sub_pos.mpr (hy h))).le
    · simp [term, h]
  change ‖y‖ + (∑ i, ∑ j, term i j) ≤ R at hM
  have hnonneg : 0 ≤ ∑ i, ∑ j, term i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm i j
  refine ⟨(le_add_of_nonneg_right hnonneg).trans hM, fun i j hij => ?_⟩
  have hinv : term i j ≤ R := calc
    term i j ≤ ∑ k, term i k := Finset.single_le_sum
      (f := term i) (fun k _ => hterm i k) (Finset.mem_univ j)
    _ ≤ ∑ a, ∑ k, term a k := Finset.single_le_sum
      (fun a _ => Finset.sum_nonneg fun k _ => hterm a k) (Finset.mem_univ i)
    _ ≤ _ := (le_add_of_nonneg_left (norm_nonneg _)).trans hM
  have hd : 0 < y j - y i := sub_pos.mpr (hy hij)
  apply (inv_le_inv₀ hd (inv_pos.mpr hR)).mp
  simpa only [term, ite_eq_left hij, inv_inv] using hinv

private theorem upperThresholdTime_bound_before {Ω : Type*} (Z : Time → Ω → ℝ)
    {ω : Ω} {R : ℝ} (hc : Continuous (fun t => Z t ω)) (h0 : Z 0 ω ≤ R)
    {s : Time} (hs : (s : WithTop Time) ≤ upperThresholdTime Z R ω) : Z s ω ≤ R := by
  by_cases h : upperThresholdTime Z R ω ≤ (s : WithTop Time)
  · exact (upperThresholdTime_value_eq hc h0 (le_antisymm h hs)).le
  · exact le_of_not_ge fun hR => h ((upperThresholdTime_le_iff hc).mpr ⟨s, le_rfl, hR⟩)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration Time m} {B X : Particles Ω}
    {β : ℝ} {I : Finset ℤ} {x : ℤ → ℝ} {n : ℕ}

omit [IsProbabilityMeasure P] in
/-- The ordered states of any finite solution admit compact stopped
exhaustions on every strictly shorter deterministic time horizon. -/
theorem FiniteDysonSolution.exists_chamber_compact_exhaustion
    (hX : FiniteDysonSolution P ℱ B β I x X) (hB : BrownianFamily P ℱ B)
    (e : Fin n ≃o I) (H : Time) {T : ℝ} (hHT : (H : ℝ) < T) :
    ∃ (τ : ℕ → Ω → WithTop Time) (C : ℕ → Set (ℝ × (Fin n → ℝ))),
      (∀ k, IsStoppingTime ℱ (τ k)) ∧
      (∀ k, IsCompact (C k)) ∧ (∀ k, C k ⊆ Iio T ×ˢ strictChamber n) ∧
      (∀ k, ∀ᵐ ω ∂P, ∀ r ≤ capStoppingTime H (τ k ω),
        ((r : ℝ), fun i => X (e i) r ω) ∈ C k) ∧
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop, (H : WithTop Time) ≤ τ k ω := by
  let Y (t : Time) (ω : Ω) (i : Fin n) := X (e i) t ω
  let Z (t : Time) (ω : Ω) := dysonChamberMonitor (Y t ω)
  let y (i : Fin n) := x (e i)
  let R (k : ℕ) := max (dysonChamberMonitor y) 0 + 1 + (k : ℝ)
  let τ (k : ℕ) := originalUpperThresholdTime Z (R k)
  have hR (k : ℕ) : 0 < R k := by
    dsimp only [R]
    have := le_max_right (dysonChamberMonitor y) (0 : ℝ)
    positivity
  have hR₀ (k : ℕ) : dysonChamberMonitor y ≤ R k := by
    dsimp only [R]
    linarith [le_max_left (dysonChamberMonitor y) (0 : ℝ), Nat.cast_nonneg (α := ℝ) k]
  let C (k : ℕ) := Icc (0 : ℝ) (H : ℝ) ×ˢ dysonCompactChamber n (R k)
  have hYa : Adapted ℱ Y := by
    intro t
    have hi (i : Fin n) := hX.1 _ (e i).property t
    let : MeasurableSpace Ω := ℱ t
    exact Measurable.of_eval hi
  have hZa : Adapted ℱ Z := fun t => (measurable_dysonChamberMonitor n).comp (hYa t)
  have hvalid : ∀ᵐ ω ∂P, Continuous (fun r => Y r ω) ∧ (∀ r, StrictMono (Y r ω)) ∧
      Y 0 ω = y := by
    filter_upwards [hX.2, ae_all_iff.mpr (fun i : Fin n =>
      (hB.1 (e i)).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)] with ω hω hzero
    refine ⟨continuous_pi (fun i => hω.1 _ (e i).property),
      fun r i j hij => hω.2.1 r _ _ (e i).property (e j).property (e.strictMono hij), ?_⟩
    funext i
    have hx := (hω.2.2 (e i) (e i).property 0).2
    simpa [Y, y, hzero i] using hx
  refine ⟨τ, C, fun k => originalUpperThresholdTime_isStoppingTime hZa (R k),
    fun k => isCompact_Icc.prod (isCompact_dysonCompactChamber n (R k)), ?_, ?_, ?_⟩
  · intro k p hp
    exact ⟨lt_of_le_of_lt hp.1.2 hHT, dysonCompactChamber_subset (hR k) hp.2⟩
  · intro k
    filter_upwards [hvalid] with ω hv r hr
    have hZc : Continuous (fun t => Z t ω) :=
      continuous_dysonChamberMonitor_of_strict_path hv.1 hv.2.1
    have h0 : Z 0 ω ≤ R k := by
      change dysonChamberMonitor (Y 0 ω) ≤ _
      rw [hv.2.2]
      exact hR₀ k
    have hstop : (r : WithTop Time) ≤ upperThresholdTime Z (R k) ω := by
      rw [← originalUpperThresholdTime_eq_of_continuous hZc]
      exact (WithTop.coe_le_coe.mpr hr).trans (coe_capStoppingTime_le _ _)
    have hb := upperThresholdTime_bound_before Z hZc h0 hstop
    exact ⟨⟨r.coe_nonneg, by exact_mod_cast hr.trans (capStoppingTime_le _ _)⟩,
      mem_dysonCompactChamber_of_monitor (hR k) (hv.2.1 r) hb⟩
  · filter_upwards [hvalid] with ω hv
    have hZc : Continuous (fun t => Z t ω) :=
      continuous_dysonChamberMonitor_of_strict_path hv.1 hv.2.1
    obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : Time) H)).exists_bound_of_continuousOn
      hZc.continuousOn
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (D : ℝ)
    filter_upwards [eventually_ge_atTop k₀] with k hk
    rw [show τ k ω = upperThresholdTime Z (R k) ω from
      originalUpperThresholdTime_eq_of_continuous hZc (R k)]
    apply le_of_lt
    by_contra! hc
    obtain ⟨r, hr, hhit⟩ := (upperThresholdTime_le_iff hZc).mp hc
    have hz : Z r ω ≤ D := (le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using hD r ⟨bot_le, hr⟩)
    have hRgt : D < R k := by
      dsimp only [R]
      have hkk : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
      linarith [le_max_right (dysonChamberMonitor y) (0 : ℝ)]
    exact (not_le_of_gt hRgt) (hhit.trans hz)

/-- A bounded local backward test is a true martingale on every compact
prefix strictly before the terminal time. -/
theorem FiniteDysonSolution.martingale_chamber_backward_before
    (hX : FiniteDysonSolution P ℱ B β I x X) (hB : BrownianFamily P ℱ B)
    (e : Fin n ≃o I) {T : ℝ} {f : ℝ → (Fin n → ℝ) → ℝ}
    (J : C12JetsOn (Iio T ×ˢ strictChamber n) f) (hf : Measurable (uncurry f))
    (hgen : ∀ r y, (r, y) ∈ Iio T ×ˢ strictChamber n →
      finiteDysonBackwardGenerator J β r y = 0)
    (D : ℝ≥0) (hb : ∀ p ∈ Iio T ×ˢ strictChamber n, ‖uncurry f p‖ ≤ (D : ℝ))
    (H : Time) (hHT : (H : ℝ) < T) :
    Martingale (fun t ω => f (min t H : Time) (fun i => X (e i) (min t H) ω) -
      f 0 (fun i => X (e i) 0 ω)) ℱ P := by
  obtain ⟨τ, C, hτ, hC, hCU, htrace, hstay⟩ := hX.exists_chamber_compact_exhaustion hB e H hHT
  exact hX.martingale_c12_of_compact_exhaustion hB e.toEquiv (isOpen_Iio.prod (isOpen_strictChamber n))
    J hf hgen H D hb τ hτ C hC hCU htrace hstay

end InfiniteDyson
