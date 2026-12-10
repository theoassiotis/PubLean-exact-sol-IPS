module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarPrimitiveSmallTime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarHigherSource
import Mathlib.Tactic

/-! Actual entrywise inputs for the strict edge initial-trace expansion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  {A B₀ : ℝ} (hA : 0≤A) (hB₀ : 0≤B₀)
  (ha : ∀z∈I,a z≤A*(1+z^2)) (hb : ∀z∈I,|b z|≤B₀*(1+|z|))

  (haS : ContDiffOn ℝ ∞ a I) (hbS : ContDiffOn ℝ ∞ b I)
  (hNull : ∀N : Set Ω,P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c∈I) {k : ℝ} (hk : 0<k)

local notation "p" => (fun r : ℝ => actualLifetimeRegularDensity F R hNull hc hk (Real.toNNReal r))

include hA hB₀ ha hb haS hbS

theorem actualEdge_scalar_entry_uniform_bounds
    {l v w u M : ℝ} (hlv : l<v) (hvw : v<w) (hwu : w<u) (hJ : Icc l u⊆I)
    (hM : 0≤M) (hchartM : ∀z∈Icc v w,|z|≤M) (m : ℤ) :
    ∃ C : ℝ,0≤C ∧ ∃ d : ℕ,∀t : ℝ≥0,0<t → t≤1 → ∀x y : I,
      x.val∈Icc v w → y.val∈Icc v w →
      |edgeLowerScalarEntry I p m t x.val y.val|≤C/(t:ℝ)^d ∧
      |edgeUpperScalarEntry I p m t x.val y.val|≤C/(t:ℝ)^d := by
  by_cases hm : m≤0
  · exact actualDensity_edge_nonpositive_local_invPower_bound F R hNull hc hk haS hbS hlv hvw hwu hJ m hm
  · let d := (m-1).toNat
    have hd : (d:ℤ)+1=m := by dsimp [d]; omega
    have hfac := edgeEvenMomentCoeff_nonneg hA hB₀ d
    let C := (M+1)^d*((1+M^(2*(d+1)))*Real.exp (edgeEvenMomentCoeff A B₀ d))
    refine ⟨C,by dsimp [C]; positivity,0,?_⟩
    intro t ht ht1 x y hx hy
    rw [pow_zero,div_one,←hd]
    exact ⟨F.actualDensity_edgeLower_positive_uniform_bound R hA hB₀ ha hb hNull hc hk d M hM x
      (hchartM _ hx) y.val (hchartM _ hy) t ht ht1,
      F.actualDensity_edgeUpper_positive_uniform_bound R hA hB₀ ha hb hNull hc hk d M hM x
      (hchartM _ hx) y.val (hchartM _ hy) t ht ht1⟩

theorem actualEdge_scalar_entry_separated_bounds
    {l v w u M δ : ℝ} (hlv : l<v) (hvw : v<w) (hwu : w<u) (hJ : Icc l u⊆I)
    (hM : 0≤M) (hchartM : ∀z∈Icc v w,|z|≤M) (hδ : 0<δ) (m : ℤ) :
    ∃ C : ℕ → ℝ,(∀N,0≤C N) ∧ ∀N (t : ℝ≥0),0<t → t≤1 → ∀x y : I,
      x.val∈Icc v w → y.val∈Icc v w →
      ((if m≤0 then δ≤|y.val-x.val| else y.val≤x.val-δ) →
        |edgeLowerScalarEntry I p m t x.val y.val|≤C N*(t:ℝ)^N) ∧
      ((if m≤0 then δ≤|y.val-x.val| else x.val+δ≤y.val) →
        |edgeUpperScalarEntry I p m t x.val y.val|≤C N*(t:ℝ)^N) := by
  by_cases hm : m≤0
  · obtain ⟨C,hC,hbnd⟩ := actualDensity_edge_nonpositive_offDiagonal_le_pow F R hNull hc hk
      haS hbS hlv hvw hwu hJ hδ m hm
    refine ⟨C,hC,?_⟩
    intro N t ht ht1 x y hx hy
    simp only [ite_eq_left hm]
    exact ⟨fun hsep => (hbnd N t ht ht1 x y hx hy hsep).1,
      fun hsep => (hbnd N t ht ht1 x y hx hy hsep).2⟩
  · let d := (m-1).toNat
    have hd : (d:ℤ)+1=m := by dsimp [d]; omega
    have hKI : Icc v w⊆I := (Icc_subset_Icc hlv.le hwu.le).trans hJ
    obtain ⟨C,hC,hL⟩ := F.actualDensity_edgeLower_positive_offDiagonal_le_pow R hA hB₀ ha hb
      hNull hc hk d hvw.le hKI hδ hM hchartM
    obtain ⟨D,hD,hU⟩ := F.actualDensity_edgeUpper_positive_offDiagonal_le_pow R hA hB₀ ha hb
      hNull hc hk d hvw.le hKI hδ hM hchartM
    refine ⟨fun N => C N+D N,fun N => add_nonneg (hC _) (hD _),?_⟩
    intro N t ht ht1 x y hx hy
    rw [ite_eq_right hm,ite_eq_right hm,←hd]
    exact ⟨fun hsep => (hL x hx y.val (hchartM _ hy) hsep N t ht ht1).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hD _)) (by positivity)),
      fun hsep => (hU x hx y.val (hchartM _ hy) hsep N t ht ht1).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hC _)) (by positivity))⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
