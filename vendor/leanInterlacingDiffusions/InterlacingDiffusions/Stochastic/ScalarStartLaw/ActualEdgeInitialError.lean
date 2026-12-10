module

public import InterlacingDiffusions.Kernel.EdgeStrictInitialError
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeInitialEntries
import Mathlib.Tactic

/-! Actual uniform O(t) nonidentity-permutation error for the lower edge. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff BigOperators
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open Analysis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t,s≤t → Indep
    (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {n : ℕ} (b : Fin (n+1) → ℝ → ℝ)
  (families : ∀i,LifetimeScalarKernelFamily a (b i) E hB ℱ hBa hind)
  (regular : ∀i,ScalarDiffusionRegularOn a (b i) I)
  (hNull : ∀N : Set Ω,P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c∈I) {k : ℝ} (hk : 0<k)
  (A D : Fin (n+1) → ℝ) (hA : ∀i,0≤A i) (hD : ∀i,0≤D i)
  (ha : ∀i z,z∈I → a z≤A i*(1+z^2))
  (hb : ∀i z,z∈I → |b i z|≤D i*(1+|z|))
  (haS : ContDiffOn ℝ ∞ a I) (hbS : ∀i,ContDiffOn ℝ ∞ (b i) I)

local notation "p" => (fun i r => actualLifetimeRegularDensity (families i) (regular i) hNull hc hk (Real.toNNReal r))

include hA hD ha hb haS hbS

/-- Actual lower edge determinant-minus-product error is uniformly O(t)
for starts of positive prescribed gap and weakly increasing terminal states. -/
theorem actualEdgeLower_compact_initial_error_of_gap
    {l v w u M δ : ℝ} (hlv : l<v) (hvw : v<w) (hwu : w<u) (hJ : Icc l u⊆I)
    (hM : 0≤M) (hchartM : ∀z∈Icc v w,|z|≤M) (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀t : ℝ≥0,0<t → t≤1 → ∀x y : Fin (n+1) → ℝ,
      (∀i,x i∈Icc v w) → (∀i,y i∈Icc v w) →
      (∀i j,i < j → 2*δ<x j-x i) → Monotone y →
      |edgeDeterminant (fun i => edgeLowerScalarEntry I (p i)) t x y-
        ∏i,actualLifetimeRegularDensity (families i) (regular i) hNull hc hk t (x i) (y i)|≤C*(t:ℝ) := by
  let K := Icc v w
  have hKI : K⊆I := (Icc_subset_Icc hlv.le hwu.le).trans hJ
  let S (i j : Fin (n+1)) (t : ℝ≥0) (x y : ℝ) :=
    edgeLowerScalarEntry I (p i) ((i.val:ℤ)-j.val) t x y
  have hInv (i j : Fin (n+1)) : EdgeHigherInvPowerBound K (fun t (x : K) z => S i j t x.val z) := by
    obtain ⟨C,hC,d,hbnd⟩ := actualEdge_scalar_entry_uniform_bounds (families i) (regular i)
      (hA i) (hD i) (ha i) (hb i) haS (hbS i) hNull hc hk hlv hvw hwu hJ hM hchartM ((i.val:ℤ)-j.val)
    refine ⟨C,hC,d,?_⟩
    intro t ht ht1 x z hz
    simpa only [S,Real.norm_eq_abs] using
      (hbnd t ht ht1 ⟨x.val,hKI x.property⟩ ⟨z,hKI hz⟩ x.property hz).1
  have hSep (i j : Fin (n+1)) : ∃ C : ℕ → ℝ,(∀N,0≤C N) ∧
      ∀ (N : ℕ) (t : ℝ≥0),0<t → t≤1 → ∀ (x : ℝ),x∈K → ∀ (y : ℝ),y∈K →
        ((i < j ∧ x+δ<y) ∨ (j < i ∧ y<x-δ)) → |S i j t x y|≤C N*(t:ℝ)^N := by
    obtain ⟨C,hC,hbnd⟩ := actualEdge_scalar_entry_separated_bounds (families i) (regular i)
      (hA i) (hD i) (ha i) (hb i) haS (hbS i) hNull hc hk hlv hvw hwu hJ hM hchartM hδ ((i.val:ℤ)-j.val)
    refine ⟨C,hC,?_⟩
    intro N t ht ht1 x hx y hy hside
    apply (hbnd N t ht ht1 ⟨x,hKI hx⟩ ⟨y,hKI hy⟩ hx hy).1
    by_cases hm : (i.val:ℤ)-j.val≤0
    · rw [ite_eq_left hm]
      rcases hside with h|h
      · dsimp only
        linarith [le_abs_self (y-x)]
      · have hij : j.val < i.val := h.1
        omega
    · rw [ite_eq_right hm]
      rcases hside with h|h
      · have hij : i.val < j.val := h.1
        omega
      · exact h.2.le
  obtain ⟨C,hC,hbnd⟩ := edgeStrict_det_initial_error_of_entry_bounds S hInv hδ hSep
  refine ⟨C,hC,?_⟩
  intro t ht ht1 x y hx hy hg hm
  have hh := hbnd t ht ht1 x y hx hy hg hm
  have hmat : Matrix.of (fun i j => S i j t (x i) (y j))=(fun i j => S i j t (x i) (y j)) := by
    ext i j
    rfl
  rw [hmat] at hh
  simpa [S,edgeDeterminant,rowKernelDet,edgeKernelRow,edgeLowerScalarEntry,Real.toNNReal_coe] using hh

theorem actualEdgeUpper_compact_initial_error_of_gap
    {l v w u M δ : ℝ} (hlv : l<v) (hvw : v<w) (hwu : w<u) (hJ : Icc l u⊆I)
    (hM : 0≤M) (hchartM : ∀z∈Icc v w,|z|≤M) (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀t : ℝ≥0,0<t → t≤1 → ∀x y : Fin (n+1) → ℝ,
      (∀i,x i∈Icc v w) → (∀i,y i∈Icc v w) →
      (∀i j,i < j → 2*δ<x i-x j) → Antitone y →
      |edgeDeterminant (fun i => edgeUpperScalarEntry I (p i)) t x y-
        ∏i,actualLifetimeRegularDensity (families i) (regular i) hNull hc hk t (x i) (y i)|≤C*(t:ℝ) := by
  letI : Fintype ((Fin (n+1))ᵒᵈ) := inferInstanceAs (Fintype (Fin (n+1)))
  letI : DecidableEq ((Fin (n+1))ᵒᵈ) := inferInstanceAs (DecidableEq (Fin (n+1)))
  let K := Icc v w
  have hKI : K⊆I := (Icc_subset_Icc hlv.le hwu.le).trans hJ
  let S (i j : (Fin (n+1))ᵒᵈ) (t : ℝ≥0) (x y : ℝ) :=
    edgeUpperScalarEntry I (p i) ((i.val:ℤ)-j.val) t x y
  have hInv (i j : (Fin (n+1))ᵒᵈ) : EdgeHigherInvPowerBound K (fun t (x : K) z => S i j t x.val z) := by
    obtain ⟨C,hC,d,hbnd⟩ := actualEdge_scalar_entry_uniform_bounds (families i) (regular i)
      (hA i) (hD i) (ha i) (hb i) haS (hbS i) hNull hc hk hlv hvw hwu hJ hM hchartM ((i.val:ℤ)-j.val)
    refine ⟨C,hC,d,?_⟩
    intro t ht ht1 x z hz
    simpa only [S,Real.norm_eq_abs] using
      (hbnd t ht ht1 ⟨x.val,hKI x.property⟩ ⟨z,hKI hz⟩ x.property hz).2
  have hSep (i j : (Fin (n+1))ᵒᵈ) : ∃ C : ℕ → ℝ,(∀N,0≤C N) ∧
      ∀ (N : ℕ) (t : ℝ≥0),0<t → t≤1 → ∀ (x : ℝ),x∈K → ∀ (y : ℝ),y∈K →
        ((i < j ∧ x+δ<y) ∨ (j < i ∧ y<x-δ)) → |S i j t x y|≤C N*(t:ℝ)^N := by
    obtain ⟨C,hC,hbnd⟩ := actualEdge_scalar_entry_separated_bounds (families i) (regular i)
      (hA i) (hD i) (ha i) (hb i) haS (hbS i) hNull hc hk hlv hvw hwu hJ hM hchartM hδ ((i.val:ℤ)-j.val)
    refine ⟨C,hC,?_⟩
    intro N t ht ht1 x hx y hy hside
    apply (hbnd N t ht ht1 ⟨x,hKI hx⟩ ⟨y,hKI hy⟩ hx hy).2
    by_cases hm : (i.val:ℤ)-j.val≤0
    · rw [ite_eq_left hm]
      rcases hside with h|h
      · have hij : j.val < i.val := h.1
        omega
      · dsimp only
        linarith [neg_le_abs (y-x)]
    · rw [ite_eq_right hm]
      rcases hside with h|h
      · exact h.2.le
      · have hij : i.val < j.val := h.1
        omega
  obtain ⟨C,hC,hbnd⟩ := edgeStrict_det_initial_error_of_entry_bounds (κ := (Fin (n+1))ᵒᵈ) S hInv hδ hSep
  refine ⟨C,hC,?_⟩
  intro t ht ht1 x y hx hy hg hm
  have hgd : ∀ i j : (Fin (n+1))ᵒᵈ, i < j → 2*δ<x j-x i := fun i j hij => hg j i hij
  have hmd : @Monotone (Fin (n+1))ᵒᵈ ℝ (inferInstanceAs (Preorder (Fin (n+1))ᵒᵈ)) inferInstance y :=
    fun i j hij => hm hij
  have hh := hbnd t ht ht1 x y hx hy hgd hmd
  have hmat : Matrix.of (fun i j => S i j t (x i) (y j))=(fun i j => S i j t (x i) (y j)) := by
    ext i j
    rfl
  rw [hmat] at hh
  convert hh using 1 <;> simp [S,edgeDeterminant,rowKernelDet,edgeKernelRow,edgeUpperScalarEntry,Real.toNNReal_coe] <;> congr! <;> first | rfl | apply Subsingleton.elim

end InterlacingDiffusions.Stochastic.ScalarStartLaw
