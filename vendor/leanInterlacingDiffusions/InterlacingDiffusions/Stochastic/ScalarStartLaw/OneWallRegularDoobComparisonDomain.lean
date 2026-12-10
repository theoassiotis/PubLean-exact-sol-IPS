module

public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalHorizon
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBorelBlockKernel

/-! An open comparison interval beyond a regular wall. The clamp preserves
the original coefficients on the entire physical half-closed interval.
Only the stochastic equation comparison uses the extension. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped NNReal Topology

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

/-- Extend the open interval beyond the fixed reflecting wall on its side. -/
def oneWallComparisonDomain (I : Set ℝ) (isLower : Bool) : Set ℝ :=
  if isLower then ⋃ r : I, Iio r.val else ⋃ r : I, Ioi r.val

/-- Clamp fictitious spatial points to the original regular endpoint. -/
def oneWallComparisonClamp (isLower : Bool) (wall r : ℝ) : ℝ :=
  if isLower then max wall r else min wall r

variable {I : Set ℝ} {isLower : Bool} {wall : ℝ}

theorem isOpen_oneWallComparisonDomain : IsOpen (oneWallComparisonDomain I isLower) := by
  cases isLower
  · exact isOpen_iUnion fun _ => isOpen_Ioi
  · exact isOpen_iUnion fun _ => isOpen_Iio

theorem ordConnected_oneWallComparisonDomain : OrdConnected (oneWallComparisonDomain I isLower) := by
  cases isLower with
  | false =>
      refine ⟨fun x hx y _ z hz => ?_⟩
      obtain ⟨r,hr⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨r,hr.trans_le hz.1⟩
  | true =>
      refine ⟨fun x _ y hy z hz => ?_⟩
      obtain ⟨r,hr⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨r,hz.2.trans_lt hr⟩

variable (W : ScalarOneWallExhaustion I isLower wall)

include W in
theorem insertWall_subset_oneWallComparisonDomain :
    insert wall I ⊆ oneWallComparisonDomain I isLower := by
  intro r hr
  rcases mem_insert_iff.mp hr with rfl | hr
  · cases isLower
    · exact mem_iUnion.mpr ⟨⟨W.cutoff 0,W.cutoff_mem 0⟩,W.wall_gap 0⟩
    · exact mem_iUnion.mpr ⟨⟨W.cutoff 0,W.cutoff_mem 0⟩,W.wall_gap 0⟩
  · obtain ⟨n,hn⟩ := W.covers r hr
    cases isLower
    · exact mem_iUnion.mpr ⟨⟨W.cutoff n,W.cutoff_mem n⟩,hn⟩
    · exact mem_iUnion.mpr ⟨⟨W.cutoff n,W.cutoff_mem n⟩,hn⟩

include W in
theorem mapsTo_oneWallComparisonClamp :
    MapsTo (oneWallComparisonClamp isLower wall) (oneWallComparisonDomain I isLower) (insert wall I) := by
  intro r hr
  cases isLower with
  | false =>
      change r ∈ ⋃ s : I, Ioi s.val at hr
      obtain ⟨s,hs⟩ := mem_iUnion.mp hr
      obtain ⟨n,hn⟩ := W.covers s.val s.property
      by_cases h : r < wall
      · have hin := W.inside n (show r ∈ Ico (W.cutoff n) wall from ⟨(hn.trans hs).le,h⟩)
        simpa only [oneWallComparisonClamp,Bool.false_eq_true,ite_false,min_eq_right h.le]
          using mem_insert_of_mem wall hin
      · simp [oneWallComparisonClamp,min_eq_left (le_of_not_gt h)]
  | true =>
      change r ∈ ⋃ s : I, Iio s.val at hr
      obtain ⟨s,hs⟩ := mem_iUnion.mp hr
      obtain ⟨n,hn⟩ := W.covers s.val s.property
      by_cases h : wall < r
      · have hin := W.inside n (show r ∈ Ioc wall (W.cutoff n) from ⟨h,(hs.trans hn).le⟩)
        simpa only [oneWallComparisonClamp,ite_true,max_eq_right h.le] using mem_insert_of_mem wall hin
      · simp [oneWallComparisonClamp,max_eq_left (le_of_not_gt h)]

theorem oneWallComparisonClamp_eq_of_mem
    {r : ℝ} (hr : r ∈ insert wall I)
    (hSide : ∀ z ∈ I, if isLower then wall < z else z < wall) :
    oneWallComparisonClamp isLower wall r = r := by
  rcases mem_insert_iff.mp hr with rfl | hr
  · cases isLower <;> simp [oneWallComparisonClamp]
  · cases isLower
    · exact min_eq_right (hSide r hr).le
    · exact max_eq_right (hSide r hr).le

theorem oneWallComparisonClamp_lipschitz :
    LipschitzWith 1 (oneWallComparisonClamp isLower wall) := by
  cases isLower
  · exact LipschitzWith.id.const_min wall
  · exact LipschitzWith.id.const_max wall

private theorem mem_some_oneWallChart
    (hSide : ∀ z ∈ I, if isLower then wall < z else z < wall)
    {x : ℝ} (hx : x ∈ insert wall I) : ∃ j, x ∈ Icc (W.lower j) (W.upper j) := by
  rcases mem_insert_iff.mp hx with rfl | hx
  · use 0
    have h := W.wall_gap 0
    cases isLower
    · exact ⟨h.le,le_rfl⟩
    · exact ⟨le_rfl,h.le⟩
  · obtain ⟨n,hn⟩ := W.covers x hx
    have hs := hSide x hx
    use n
    cases isLower
    · exact ⟨hn.le,hs.le⟩
    · exact ⟨hs.le,hn.le⟩

include W in
/-- Continuous extended noise and the original Yamada--Watanabe modulus
on an open interval containing the whole physical state space. -/
theorem oneWallComparison_coefficients
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ}
    (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r → (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|) :
    let J := oneWallComparisonDomain I isLower
    let clamp := oneWallComparisonClamp isLower wall
    let σ := fun r => Real.sqrt (2*a (clamp r))
    ContinuousOn σ J ∧ LipschitzOnWith L (b ∘ clamp) J ∧
      ∀ s ∈ J, ∀ r ∈ J, s ≠ r → (σ s-σ r)^2 ≤ (2 : ℝ≥0) * ρ |s-r| := by
  intro J clamp σ
  let σ₀ := fun r => Real.sqrt (2*a r)
  have hSide (r : ℝ) (hr : r ∈ I) := W.strict_side_of_mem R.ordConnected D.endpoint_outside hr
  have hCl : LipschitzWith 1 clamp := oneWallComparisonClamp_lipschitz
  have hMaps : MapsTo clamp J (insert wall I) := mapsTo_oneWallComparisonClamp W
  have hc : ContinuousOn σ₀ (insert wall I) := (continuousOn_const.mul (D.continuousOn_insertWall R).1).sqrt
  have hBoth (s : ℝ) (hs : s ∈ J) (r : ℝ) (hr : r ∈ J) :
      ∃ j, clamp s ∈ Icc (W.lower j) (W.upper j) ∧ clamp r ∈ Icc (W.lower j) (W.upper j) := by
    obtain ⟨j,hj⟩ := mem_some_oneWallChart W hSide (hMaps hs)
    obtain ⟨k,hk⟩ := mem_some_oneWallChart W hSide (hMaps hr)
    exact ⟨max j k,W.chart_mono (le_max_left _ _) hj,W.chart_mono (le_max_right _ _) hk⟩
  have hChart (j : ℕ) := (show ScalarRegularEndpointLimits a b I
      (if isLower then W.lower j else W.upper j) from (W.physical_wall j).symm ▸ D).compact_coefficients
    R isLower (W.lower_lt_upper j) (by
      rw [W.physical_wall]
      exact W.chart_subset j) L hb hρ hnoise
  refine ⟨hc.comp hCl.continuous.continuousOn hMaps,?_,?_⟩
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro s hs r hr
    obtain ⟨j,hj,hk⟩ := hBoth s hs r hr
    exact ((lipschitzOnWith_iff_dist_le_mul.mp (hChart j).1) _ hj _ hk).trans
      (mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one,one_mul] using
        (lipschitzWith_iff_dist_le_mul.mp hCl) s r) L.coe_nonneg)
  · intro s hs r hr hsr
    obtain ⟨j,hj,hk⟩ := hBoth s hs r hr
    by_cases h : clamp s = clamp r
    · change (σ₀ (clamp s)-σ₀ (clamp r))^2 ≤ _
      rw [h,sub_self,zero_pow (by decide)]
      exact mul_nonneg (by norm_num) (hρ.positive _ (abs_pos.mpr (sub_ne_zero.mpr hsr))).le
    · have hh := (hChart j).2.2 _ hj _ hk h
      have he : |clamp s-clamp r| ≤ |s-r| := by
        simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using
          (lipschitzWith_iff_dist_le_mul.mp hCl) s r
      exact hh.trans (mul_le_mul_of_nonneg_left
        (hρ.monotone (abs_pos.mpr (sub_ne_zero.mpr h)) (abs_pos.mpr (sub_ne_zero.mpr hsr)) he)
        (by norm_num))

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
