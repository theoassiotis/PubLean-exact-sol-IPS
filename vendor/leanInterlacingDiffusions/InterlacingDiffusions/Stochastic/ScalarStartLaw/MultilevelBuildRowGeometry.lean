module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowLower

/-! Nested compact carriers for an upper row. A regular side is
retained at its physical endpoint; an artificial side is strictly
padded beyond the inner exit boundary. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The lower strip is interior even when the upper row has one or two
genuine regular reflecting endpoints. -/
structure MultilevelBuildRowGeometry (I D : Set ℝ) (c : ℝ) (n : ℕ)
    (eL eU : Option ℝ) where
  lower : MultilevelBuildRowLower I c n
  inner : ScalarInteriorExhaustion I c
  outer : ScalarInteriorExhaustion I c
  lower_padding : ∀ j, inner.lower j < lower.charts.lower j ∧ lower.charts.upper j < inner.upper j
  outer_padding : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j
  left_endpoint : ∀ e, eL = some e → ∀ z ∈ I, e < z
  right_endpoint : ∀ e, eU = some e → ∀ z ∈ I, z < e
  inside : ∀ j, Icc (eL.getD (outer.lower j)) (eU.getD (outer.upper j)) ⊆ D
  domain_cases : ∀ z ∈ D, z ∈ I ∨ eL = some z ∨ eU = some z

namespace MultilevelBuildRowGeometry

variable {I D : Set ℝ} {c : ℝ} {n : ℕ} {eL eU : Option ℝ}

theorem exists_of_exhaustion (E : ScalarInteriorExhaustion I c)
    (hL : ∀ e, eL = some e → ∀ z ∈ I, e < z)
    (hU : ∀ e, eU = some e → ∀ z ∈ I, z < e)
    (hIn : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → Icc (eL.getD a) (eU.getD b) ⊆ D)
    (hD : ∀ z ∈ D, z ∈ I ∨ eL = some z ∨ eU = some z) :
    Nonempty (MultilevelBuildRowGeometry I D c n eL eU) := by
  obtain ⟨L,hL'⟩ := MultilevelBuildRowLower.exists_of_exhaustion (n := n) E
  obtain ⟨M,hM⟩ := L.charts.exists_strictly_padded
  obtain ⟨N,hN⟩ := M.exists_strictly_padded
  refine ⟨⟨L,M,N,hM,hN,hL,hU,fun j => ?_,hD⟩⟩
  have h := ((N.lower_initial j).trans (N.upper_initial j)).le
  exact hIn _ (N.inside j ⟨le_rfl,h⟩) _ (N.inside j ⟨h,le_rfl⟩) h

variable (G : MultilevelBuildRowGeometry I D c n eL eU)

def innerLower (j : ℕ) : ℝ := eL.getD (G.inner.lower j)
def innerUpper (j : ℕ) : ℝ := eU.getD (G.inner.upper j)
def outerLower (j : ℕ) : ℝ := eL.getD (G.outer.lower j)
def outerUpper (j : ℕ) : ℝ := eU.getD (G.outer.upper j)

theorem innerLower_antitone : Antitone G.innerLower := by
  intro j m hjm
  unfold innerLower
  cases eL
  · exact G.inner.lower_antitone hjm
  · exact le_rfl

theorem innerUpper_monotone : Monotone G.innerUpper := by
  intro j m hjm
  unfold innerUpper
  cases eU
  · exact G.inner.upper_monotone hjm
  · exact le_rfl

theorem outerLower_antitone : Antitone G.outerLower := by
  intro j m hjm
  unfold outerLower
  cases eL
  · exact G.outer.lower_antitone hjm
  · exact le_rfl

theorem outerUpper_monotone : Monotone G.outerUpper := by
  intro j m hjm
  unfold outerUpper
  cases eU
  · exact G.outer.upper_monotone hjm
  · exact le_rfl

theorem outer_mem (j : ℕ) : Icc (G.outerLower j) (G.outerUpper j) ⊆ D :=
  G.inside j

theorem inner_mem_outer (j : ℕ) : Icc (G.innerLower j) (G.innerUpper j) ⊆
    Icc (G.outerLower j) (G.outerUpper j) := by
  apply Icc_subset_Icc
  · unfold outerLower innerLower
    cases eL
    · exact (G.outer_padding j).1.le
    · exact le_rfl
  · unfold outerUpper innerUpper
    cases eU
    · exact (G.outer_padding j).2.le
    · exact le_rfl

theorem outerLower_lt_innerLower (j : ℕ) (h : eL = none) :
    G.outerLower j < G.innerLower j := by
  simpa only [outerLower,innerLower,h,Option.getD_none] using (G.outer_padding j).1

theorem innerUpper_lt_outerUpper (j : ℕ) (h : eU = none) :
    G.innerUpper j < G.outerUpper j := by
  simpa only [outerUpper,innerUpper,h,Option.getD_none] using (G.outer_padding j).2

theorem lower_strip_mem_inner (j : ℕ) :
    Icc (G.lower.charts.lower j) (G.lower.charts.upper j) ⊆
      Ioo (G.innerLower j) (G.innerUpper j) := by
  intro z hz
  constructor
  · rcases eL.eq_none_or_eq_some with h | ⟨e,h⟩
    ·
      simp only [innerLower,h,Option.getD_none]
      exact (G.lower_padding j).1.trans_le hz.1
    ·
      simp only [innerLower,h,Option.getD_some]
      exact G.left_endpoint e h z (G.lower.charts.inside j hz)
  · rcases eU.eq_none_or_eq_some with h | ⟨e,h⟩
    ·
      simp only [innerUpper,h,Option.getD_none]
      exact hz.2.trans_lt (G.lower_padding j).2
    ·
      simp only [innerUpper,h,Option.getD_some]
      exact G.right_endpoint e h z (G.lower.charts.inside j hz)

theorem lower_strip_mem_outer (j : ℕ) :
    Icc (G.lower.charts.lower j) (G.lower.charts.upper j) ⊆
      Ioo (G.outerLower j) (G.outerUpper j) := by
  intro z hz
  have h := G.lower_strip_mem_inner j hz
  have h' := G.inner_mem_outer j (left_mem_Icc.mpr (h.1.trans h.2).le)
  have h'' := G.inner_mem_outer j (right_mem_Icc.mpr (h.1.trans h.2).le)
  exact ⟨h'.1.trans_lt h.1,h.2.trans_le h''.2⟩

theorem outer_order (j : ℕ) : G.outerLower j < G.outerUpper j := by
  have h := G.lower_strip_mem_outer j
    ⟨(G.lower.charts.lower_initial j).le,(G.lower.charts.upper_initial j).le⟩
  exact h.1.trans h.2

include G in
theorem domain_lower (e : ℝ) (h : eL = some e) : ∀ z ∈ D, e ≤ z := by
  intro z hz
  rcases G.domain_cases z hz with hI | hZ | hZ
  · exact (G.left_endpoint e h z hI).le
  · exact (Option.some.inj (h.symm.trans hZ)).le
  · have hc : c ∈ I := G.lower.charts.inside 0
      ⟨(G.lower.charts.lower_initial 0).le,(G.lower.charts.upper_initial 0).le⟩
    exact ((G.left_endpoint e h c hc).trans (G.right_endpoint z hZ c hc)).le

include G in
theorem domain_upper (e : ℝ) (h : eU = some e) : ∀ z ∈ D, z ≤ e := by
  intro z hz
  rcases G.domain_cases z hz with hI | hZ | hZ
  · exact (G.right_endpoint e h z hI).le
  · have hc : c ∈ I := G.lower.charts.inside 0
      ⟨(G.lower.charts.lower_initial 0).le,(G.lower.charts.upper_initial 0).le⟩
    exact ((G.left_endpoint z hZ c hc).trans (G.right_endpoint e h c hc)).le
  · exact (Option.some.inj (hZ.symm.trans h)).le

theorem eventually_strict_artificial (z : ℝ) (hz : z ∈ D) :
    ∀ᶠ j : ℕ in atTop,
      (eL = none → G.innerLower j < z) ∧ (eU = none → z < G.innerUpper j) := by
  rcases G.domain_cases z hz with hI | hL | hU
  · obtain ⟨j,hj⟩ := G.inner.covers z hI
    refine eventually_atTop.mpr ⟨j,fun m hjm => ⟨?_,?_⟩⟩
    · intro h
      simp only [innerLower,h,Option.getD_none]
      exact (G.inner.lower_antitone hjm).trans_lt hj.1
    · intro h
      simp only [innerUpper,h,Option.getD_none]
      exact hj.2.trans_le (G.inner.upper_monotone hjm)
  · refine Eventually.of_forall fun j => ⟨fun h => (Option.some_ne_none _ (hL.symm.trans h)).elim,?_⟩
    intro h
    simp only [innerUpper,h,Option.getD_none]
    exact G.left_endpoint z hL _ (G.inner.inside j
      ⟨((G.inner.lower_initial j).trans (G.inner.upper_initial j)).le,le_rfl⟩)
  · refine Eventually.of_forall fun j => ⟨?_,fun h => (Option.some_ne_none _ (hU.symm.trans h)).elim⟩
    intro h
    simp only [innerLower,h,Option.getD_none]
    exact G.right_endpoint z hU _ (G.inner.inside j
      ⟨le_rfl,((G.inner.lower_initial j).trans (G.inner.upper_initial j)).le⟩)

end MultilevelBuildRowGeometry

end InterlacingDiffusions.Stochastic.ScalarStartLaw
