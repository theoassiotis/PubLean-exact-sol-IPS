module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensitySmallTime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelRieszBounds
import Mathlib.Tactic

/-! An all-positive-time off-diagonal envelope for the actual killed
density, on compact interior sets and over a local terminal neighborhood. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology InnerProductSpace
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "m" => scalarSpeedDensity a b c k
local notation "Q" => actualKernelL2Riesz F R hNull hc hk
local notation "S" => actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk

/-- The checked separated small-time estimate and a fixed half-unit
Riesz anchor give a single envelope at every positive time. -/
theorem exists_actualDensity_envelope_separated_on_Icc
    {l v w r ε : ℝ} (hlv : l < v) (hvw : v ≤ w) (hwr : w < r)
    (hJ : Icc l r ⊆ I) (hε : 0 < ε) :
    ∃ M : ℝ≥0, ∀ (t : ℝ≥0), 0 < t → ∀ x y : I, x.val ∈ Icc v w → y.val ∈ Icc v w →
      ε ≤ |y.val-x.val| → |p t x.val y.val| ≤ (M : ℝ) := by
  have hw : v < (v+r)/2 := by linarith
  have hr : (v+r)/2 < r := by linarith
  obtain ⟨C,hC,hRiesz,_⟩ := actualKernelL2Riesz_local_inv_time_bounds F R hNull hc hk hlv hw hr hJ
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((R.speedDensity_continuousOn hc hk).mono hJ)
  obtain ⟨_,_,A,hA,hSmall⟩ := actualLifetimeRegularDensity_local_separated_small_time_bounds
    F R hNull hc hk hlv hvw hwr hJ hε
  let q : ℝ≥0 := 1/2
  have hq : 0 < q := by norm_num [q]
  have hq₁ : q ≤ 1 := by norm_num [q]
  let C₀ := C/(q:ℝ)
  let D₀ := max D 0
  have hC₀ : 0 ≤ C₀ := div_nonneg hC q.coe_nonneg
  have hD₀ : 0 ≤ D₀ := le_max_right _ _
  let M : ℝ≥0 := ⟨max (A 0) (D₀*(C₀*C₀)), (hA 0).trans (le_max_left _ _)⟩
  refine ⟨M,?_⟩
  intro t ht x y hx hy hSep
  by_cases ht₁ : t ≤ 1
  · have h := ((hSmall t ht ht₁ x y hx hy).2.2 hSep 0).1
    rw [pow_zero,mul_one] at h
    exact h.trans (le_max_left _ _)
  · have hqt : q ≤ t/2 := by
      dsimp [q]
      gcongr
      exact le_of_lt (lt_of_not_ge ht₁)
    have hxJ := Icc_subset_Icc hlv.le hwr.le hx
    have hyJ := Icc_subset_Icc hlv.le hwr.le hy
    have hO : ‖S (t-2*q) (Q q y)‖ ≤ C₀ := calc
      _ ≤ ‖S (t-2*q)‖ * ‖Q q y‖ := (S (t-2*q)).le_opNorm _
      _ ≤ 1 * C₀ := mul_le_mul
        (actualLifetimeL2Operator_opNorm_le F R (fun N _ hN => hNull N hN) hc hk _)
        (hRiesz q hq hq₁ y hyJ) (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
    rw [actualLifetimeRegularDensity_eq_anchor F R hNull hc hk hq hqt,abs_mul]
    have hInner : |(inner ℂ (Q q x) (S (t-2*q) (Q q y))).re| ≤ C₀*C₀ :=
      (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul (hRiesz q hq hq₁ x hxJ) hO (norm_nonneg _) hC₀))
    have hm : |m y.val| ≤ D₀ :=
      ((by simpa only [Real.norm_eq_abs] using hD y.val hyJ : |m y.val| ≤ D)).trans
        (le_max_left _ _)
    exact (mul_le_mul hm hInner (abs_nonneg _) hD₀).trans (le_max_right _ _)

include R in
private theorem exists_interior_rectangle
    (x y : I) : ∃ l v w r : ℝ, l < v ∧ v ≤ w ∧ w < r ∧ Icc l r ⊆ I ∧
      x.val ∈ Ioo v w ∧ y.val ∈ Ioo v w := by
  let u := min x.val y.val
  let z := max x.val y.val
  have hu : u ∈ I := by
    rcases le_total x.val y.val with h | h
    · simpa only [u,min_eq_left h] using x.property
    · simpa only [u,min_eq_right h] using y.property
  have hz : z ∈ I := by
    rcases le_total x.val y.val with h | h
    · simpa only [z,max_eq_right h] using y.property
    · simpa only [z,max_eq_left h] using x.property
  obtain ⟨l,l',hl,hl',hL⟩ := scalar_open_interval_margin R.isOpen hu
  obtain ⟨r',r,hr',hr,hR⟩ := scalar_open_interval_margin R.isOpen hz
  have hlI : l ∈ I := hL ⟨le_rfl,(hl.trans hl').le⟩
  have hrI : r ∈ I := hR ⟨(hr'.trans hr).le,le_rfl⟩
  let v := (l+u)/2
  let w := (z+r)/2
  have hv : v < u := by dsimp [v]; linarith
  have hw : z < w := by dsimp [w]; linarith
  have hvw : v ≤ w := hv.le.trans ((min_le_left _ _).trans ((le_max_left _ _).trans hw.le))
  refine ⟨l,v,w,r,?_,hvw,?_,R.ordConnected.out hlI hrI,?_⟩
  · dsimp [v]; linarith
  · dsimp [w]; linarith
  · exact ⟨⟨hv.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt hw⟩,
      ⟨hv.trans_le (min_le_right _ _),(le_max_right _ _).trans_lt hw⟩⟩

/-- Every interior anchor has an all-positive-time envelope on an open
terminal neighborhood of any strictly larger interior point. -/
theorem exists_actualDensity_upperEnvelope (q y : I) (hqy : q.val < y.val) :
    ∃ (U : Set ℝ) (M : ℝ≥0), IsOpen U ∧ U ⊆ Ioi q.val ∧ y.val ∈ U ∧
      ∀ (t : ℝ≥0), 0 < t → ∀ z ∈ U, p t q.val z ≤ (M : ℝ) := by
  obtain ⟨l,v,w,r,hlv,hvw,hwr,hJ,hq,hy⟩ := exists_interior_rectangle R q y
  let ε := (y.val-q.val)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hqy)
  obtain ⟨M,hM⟩ := exists_actualDensity_envelope_separated_on_Icc F R hNull hc hk hlv hvw hwr hJ hε
  let U := Ioo v w ∩ Ioi (q.val+ε)
  refine ⟨U,M,isOpen_Ioo.inter isOpen_Ioi,fun z hz => ?_,⟨hy,?_⟩,fun t ht z hz => ?_⟩
  · exact (lt_add_of_pos_right _ hε).trans hz.2
  · change q.val+ε < y.val
    dsimp [ε]
    linarith
  · have hzq : q.val+ε < z := hz.2
    have hzI := hJ (Icc_subset_Icc hlv.le hwr.le (Ioo_subset_Icc_self hz.1))
    have hSep : ε ≤ |z-q.val| := by
      rw [abs_of_pos (sub_pos.mpr ((lt_add_of_pos_right _ hε).trans hzq))]
      linarith
    exact (le_abs_self _).trans (hM t ht q ⟨z,hzI⟩
      (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self hz.1) hSep)

/-- The corresponding envelope below an interior anchor. -/
theorem exists_actualDensity_lowerEnvelope (q y : I) (hyq : y.val < q.val) :
    ∃ (U : Set ℝ) (M : ℝ≥0), IsOpen U ∧ U ⊆ Iio q.val ∧ y.val ∈ U ∧
      ∀ (t : ℝ≥0), 0 < t → ∀ z ∈ U, p t q.val z ≤ (M : ℝ) := by
  obtain ⟨l,v,w,r,hlv,hvw,hwr,hJ,hq,hy⟩ := exists_interior_rectangle R q y
  let ε := (q.val-y.val)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hyq)
  obtain ⟨M,hM⟩ := exists_actualDensity_envelope_separated_on_Icc F R hNull hc hk hlv hvw hwr hJ hε
  let U := Ioo v w ∩ Iio (q.val-ε)
  refine ⟨U,M,isOpen_Ioo.inter isOpen_Iio,fun z hz => ?_,⟨hy,?_⟩,fun t ht z hz => ?_⟩
  · exact hz.2.trans (sub_lt_self _ hε)
  · change y.val < q.val-ε
    dsimp [ε]
    linarith
  · have hzq : z < q.val-ε := hz.2
    have hzI := hJ (Icc_subset_Icc hlv.le hwr.le (Ioo_subset_Icc_self hz.1))
    have hSep : ε ≤ |z-q.val| := by
      rw [abs_of_neg (sub_neg.mpr (hzq.trans (sub_lt_self _ hε)))]
      linarith
    exact (le_abs_self _).trans (hM t ht q ⟨z,hzI⟩
      (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self hz.1) hSep)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
