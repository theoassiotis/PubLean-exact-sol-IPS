module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSideCDF
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallScalarGraphEstimate
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! As the terminal threshold varies in the interior, the exact compact
side indicators vary continuously in the original speed L². -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology symmDiff
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open OneWallLifetimeKernelFamily

private theorem regularWallCDFSide_symmDiff_subset_uIcc (isLower : Bool) (wall y z : ℝ) :
    regularWallCDFSide isLower wall y ∆ regularWallCDFSide isLower wall z ⊆ uIcc y z := by
  intro x hx
  rw [mem_uIcc]
  by_contra h
  have hn : ¬ (min y z ≤ x ∧ x ≤ max y z) := by
    intro hI
    exact h (by
      rcases le_total y z with hyz | hzy
      · exact Or.inl ⟨by simpa [min_eq_left hyz] using hI.1,
          by simpa [max_eq_right hyz] using hI.2⟩
      · exact Or.inr ⟨by simpa [min_eq_right hzy] using hI.1,
          by simpa [max_eq_left hzy] using hI.2⟩)
  push Not at hn
  have hb : x < min y z ∨ max y z < x := by
    rcases lt_or_ge x (min y z) with hlt | hle
    · exact Or.inl hlt
    · exact Or.inr (hn hle)
  have hEq : x ∈ regularWallCDFSide isLower wall y ↔ x ∈ regularWallCDFSide isLower wall z := by
    cases isLower
    · rcases hb with hlt | hgt
      · obtain ⟨hy,hz⟩ := lt_min_iff.mp hlt
        simp [regularWallCDFSide,not_lt.mpr hy.le,not_lt.mpr hz.le]
      · obtain ⟨hy,hz⟩ := max_lt_iff.mp hgt
        simp [regularWallCDFSide,hy,hz]
    · rcases hb with hlt | hgt
      · obtain ⟨hy,hz⟩ := lt_min_iff.mp hlt
        simp [regularWallCDFSide,hy.le,hz.le]
      · obtain ⟨hy,hz⟩ := max_lt_iff.mp hgt
        simp [regularWallCDFSide,not_le.mpr hy,not_le.mpr hz]
  exact (mem_symmDiff.mp hx).elim (fun h' => h'.2 (hEq.mp h'.1)) (fun h' => h'.2 (hEq.mpr h'.1))

variable {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c k : ℝ}
  (W : ScalarOneWallExhaustion I isLower wall)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hc : c ∈ I) (hk : 0 < k)

include W R D hc hk in
theorem regularWallCDFSide_speedMeasure_lt_top (z : I) :
    scalarSpeedMeasure a b I c k (regularWallCDFSide isLower wall z.val) < ∞ := by
  obtain ⟨n,hn⟩ := W.covers z.val z.property
  obtain ⟨m,hm⟩ := W.covers c hc
  have hz := W.strict_side_of_mem R.ordConnected D.endpoint_outside z.property
  have hcSide := W.strict_side_of_mem R.ordConnected D.endpoint_outside hc
  have hzJ : z.val ∈ Icc (W.lower n) (W.upper n) := by
    cases isLower
    · exact ⟨hn.le,hz.le⟩
    · exact ⟨hz.le,hn.le⟩
  have hcJ : c ∈ Icc (W.lower m) (W.upper m) := by
    cases isLower
    · exact ⟨hm.le,hcSide.le⟩
    · exact ⟨hcSide.le,hm.le⟩
  let j := max n m
  have hWall : wall ∈ Icc (W.lower j) (W.upper j) := by
    have hg := W.wall_gap j
    cases isLower
    · exact ⟨hg.le,le_rfl⟩
    · exact ⟨le_rfl,hg.le⟩
  have hSide : regularWallCDFSide isLower wall z.val ⊆ Icc (W.lower j) (W.upper j) :=
    (regularWallCDFSide_subset_uIcc _ _ _).trans (uIcc_subset_Icc hWall
      (W.chart_mono (le_max_left _ _) hzJ))
  exact (measure_mono hSide).trans_lt (oneWall_scalarSpeedMeasure_lt_top R D
    (W.chart_subset j) (W.lower_lt_upper j).le (W.chart_mono (le_max_right _ _) hcJ) hk)

include W R D hc hk in
/-- The actual compact-side test, as a speed-square-integrable vector. -/
def regularWallCDFSideIndicator (z : I) : Lp ℂ 2 (scalarSpeedMeasure a b I c k) :=
  indicatorConstLp 2 (measurableSet_regularWallCDFSide isLower wall z.val)
    (regularWallCDFSide_speedMeasure_lt_top W R D hc hk z).ne (1 : ℂ)

include W R D hc hk in
theorem regularWallCDFSideIndicator_continuous :
    Continuous (regularWallCDFSideIndicator W R D hc hk) := by
  let ν := scalarSpeedMeasure a b I c k
  unfold regularWallCDFSideIndicator
  apply continuous_indicatorConstLp_set (by norm_num)
  intro z
  obtain ⟨l,r,hl,hr,hI⟩ := scalar_open_interval_margin R.isOpen z.property
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((R.speedDensity_continuousOn hc hk).mono hI)
  have hNear : ∀ᶠ y : I in 𝓝 z, y.val ∈ Icc l r :=
    continuous_subtype_val.continuousAt.tendsto.eventually (Icc_mem_nhds hl hr)
  have hMass (y : I) (hy : y.val ∈ Icc l r) :
      ν (regularWallCDFSide isLower wall y.val ∆ regularWallCDFSide isLower wall z.val) ≤
        ENNReal.ofReal M * ENNReal.ofReal |y.val-z.val| := by
    refine (measure_mono (regularWallCDFSide_symmDiff_subset_uIcc _ _ _ _)).trans ?_
    have hWithin : uIcc y.val z.val ⊆ Icc l r := uIcc_subset_Icc hy ⟨hl.le,hr.le⟩
    rw [show ν = volume.withDensity (fun x => ENNReal.ofReal (scalarSpeedWeight a b I c k x)) from rfl,
      withDensity_apply _ measurableSet_uIcc]
    calc
      _ ≤ ∫⁻ _ in uIcc y.val z.val, ENNReal.ofReal M := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_uIcc] with x hx
        rw [scalarSpeedWeight, indicator_of_mem (hI (hWithin hx))]
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM x (hWithin hx)))
      _ = _ := by rw [setLIntegral_const, uIcc, Real.volume_Icc, max_sub_min_eq_abs, abs_sub_comm]
  have hDiff : Tendsto (fun y : I => ENNReal.ofReal |y.val-z.val|) (𝓝 z) (𝓝 0) := by
    have ht : Continuous (fun y : I => ENNReal.ofReal |y.val-z.val|) :=
      ENNReal.continuous_ofReal.comp ((continuous_subtype_val.sub continuous_const).abs)
    simpa only [sub_self,abs_zero,ENNReal.ofReal_zero] using (ht.continuousAt (x := z)).tendsto
  have hLim : Tendsto (fun y : I => ENNReal.ofReal M * ENNReal.ofReal |y.val-z.val|) (𝓝 z) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hDiff (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ => bot_le) (hNear.mono hMass)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
