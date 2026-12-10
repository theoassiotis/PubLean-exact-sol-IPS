module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceCoefficients
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobSourceReference

/-! The source endpoint data determine the physical state interval
needed by each of the existing adjacent-row constructions. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false

open Set Filter
open scoped ENNReal Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.GTSourceRowRegularity

variable {I : Set ℝ} {C : MultilevelUpperCoefficients} (R : GTSourceRowRegularity I C)

include R in
theorem domain_eq_of_no_walls (hL : C.eL = none) (hU : C.eU = none) :
    C.domain = I := by
  rw [R.domain_eq]
  ext x
  change (x ∈ I ∨ C.eL = some x ∨ C.eU = some x) ↔ x ∈ I
  simp only [hL,hU,reduceCtorEq,or_false]

include R in
theorem domain_eq_of_one_wall (side : Bool) (wall : ℝ)
    (hL : C.eL = if side then some wall else none)
    (hU : C.eU = if side then none else some wall) :
    C.domain = insert wall I := by
  rw [R.domain_eq]
  ext x
  change (x ∈ I ∨ C.eL = some x ∨ C.eU = some x) ↔ x ∈ insert wall I
  cases side <;> simp [hL,hU,mem_insert_iff,or_comm,eq_comm]

theorem exists_interiorExhaustion : Nonempty (ScalarInteriorExhaustion I R.c) :=
  exists_scalarInteriorExhaustion R.regular.isOpen R.regular.ordConnected R.c_mem

/-- The one reflecting side is kept at the physical endpoint. The
opposite Feller hypothesis is exactly the inaccessible side's test. -/
theorem oneWall_package (side : Bool) (wall : ℝ)
    (hL : C.eL = if side then some wall else none)
    (hU : C.eU = if side then none else some wall) :
    ∃ _W : ScalarOneWallExhaustion I side wall, C.domain = insert wall I ∧
      IsLocallyClosed (insert wall I) ∧
      (∀ y ∈ I, if side then wall < y else y < wall) ∧
      ScalarRegularEndpointLimits R.a C.b I wall ∧
      (if side then scalarFellerUpperSigma R.a C.b I R.c R.k R.v = ⊤
      else scalarFellerLowerSigma R.a C.b I R.c R.k R.v = ⊤) := by
  have hWall : wall ∈ closure I ∧ ScalarRegularEndpointLimits R.a C.b I wall := by
    cases side
    · exact R.right_wall wall (by simpa only [Bool.false_eq_true,ite_false] using hU)
    · exact R.left_wall wall (by simpa only [ite_true] using hL)
  have hSide (y : ℝ) (hy : y ∈ I) : if side then wall < y else y < wall := by
    cases side
    · exact R.right_of_interior wall (by simpa only [Bool.false_eq_true,ite_false] using hU) y hy
    · exact R.left_of_interior wall (by simpa only [ite_true] using hL) y hy
  obtain ⟨E⟩ := R.exists_interiorExhaustion
  let W := ScalarOneWallExhaustion.ofInterior (isLower := side) E R.regular.ordConnected hWall.1 hSide
  refine ⟨W,R.domain_eq_of_one_wall side wall hL hU,
    OneWallRegularTwoLevelStage.isLocallyClosed_oneWall_physicalSpace W hSide,hSide,hWall.2,?_⟩
  cases side
  · exact R.lower_inaccessible (by simpa only [Bool.false_eq_true,ite_false] using hL)
  · exact R.upper_inaccessible (by simpa only [ite_true] using hU)

include R in
/-- The two ordered regular endpoints fill the bounded open interval
and are both retained in its closed physical carrier. -/
theorem twoWall_shape {l u : ℝ} (hL : C.eL = some l) (hU : C.eU = some u) :
    l < u ∧ I = Ioo l u ∧ C.domain = Icc l u := by
  have hlu := (R.left_of_interior l hL R.c R.c_mem).trans (R.right_of_interior u hU R.c R.c_mem)
  have hC : Icc l u ⊆ C.domain := by
    simpa only [hL,hU,Option.getD_some] using R.chart_subset_domain R.c_mem R.c_mem
  have hOpen : I ⊆ Ioo l u := fun x hx =>
    ⟨R.left_of_interior l hL x hx,R.right_of_interior u hU x hx⟩
  refine ⟨hlu,Subset.antisymm hOpen ?_,Subset.antisymm ?_ hC⟩
  · intro x hx
    have hxD := hC (Ioo_subset_Icc_self hx)
    rw [R.domain_eq] at hxD
    rcases hxD with hxI | hl | hu
    · exact hxI
    · exact ((ne_of_lt hx.1) (Option.some.inj (hL.symm.trans hl))).elim
    · exact ((ne_of_gt hx.2) (Option.some.inj (hU.symm.trans hu))).elim
  · intro x hx
    rw [R.domain_eq] at hx
    rcases hx with hxI | hl | hu
    · exact Ioo_subset_Icc_self (hOpen hxI)
    · rw [← Option.some.inj (hL.symm.trans hl)]
      exact ⟨le_rfl,hlu.le⟩
    · rw [← Option.some.inj (hU.symm.trans hu)]
      exact ⟨hlu.le,le_rfl⟩

include R in
/-- Openness of the original scalar state supplies genuine interior
test levels on both sides of any prescribed interior point. -/
theorem exists_source_bracket (x : I) :
    ∃ p q : I, p.val < x.val ∧ x.val < q.val := by
  obtain ⟨l,u,hl,hu,hI⟩ := scalar_open_interval_margin R.regular.isOpen x.property
  have hlu := (hl.trans hu).le
  exact ⟨⟨l,hI ⟨le_rfl,hlu⟩⟩,⟨u,hI ⟨hlu,le_rfl⟩⟩,hl,hu⟩

include R in
theorem exists_source_aperture : ∃ p q : I, p.val < q.val := by
  obtain ⟨p,q,hp,hq⟩ := R.exists_source_bracket ⟨R.v,R.v_mem⟩
  exact ⟨p,q,hp.trans hq⟩

include R in
theorem nonempty_source_strictChamber (n : ℕ) :
    Nonempty (interiorStrictChamber I n) := by
  obtain ⟨l,u,hl,hu,hI⟩ := scalar_open_interval_margin R.regular.isOpen R.c_mem
  obtain ⟨x,hx,hxI⟩ := exists_orderedLower_in_Ioo (hl.trans hu) n
  exact ⟨⟨x,hx,fun i => hI (Ioo_subset_Icc_self (hxI i))⟩⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.GTSourceRowRegularity
