module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPredeathArray
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowGeometry
public import InterlacingDiffusions.Analysis.ScalarRegularEndpointLimits
public import InterlacingDiffusions.Stochastic.FellerReflectedCutoffNonarrival
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalHorizon

/-! Actual diffusion and physical endpoint hypotheses for an upper row
of Proposition 3.1. Only a reflecting endpoint belongs to its physical
carrier. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The open scalar state and any regular reflecting endpoints. -/
def gtPhysicalInterval (I : Set ℝ) (l u : Option ℝ) : Set ℝ :=
  {x | x ∈ I ∨ l = some x ∨ u = some x}

/-- The part of (R), (BC+) and (YW) used by the upper-row construction.
The infinite Feller tests are present exactly for inaccessible sides. -/
structure GTSourceRowRegularity (I : Set ℝ) (C : MultilevelUpperCoefficients) where
  a : ℝ → ℝ
  diffusion_eq : C.σ = fun r => Real.sqrt (2*a r)
  regular : ScalarDiffusionRegularOn a C.b I
  domain_eq : C.domain = gtPhysicalInterval I C.eL C.eU
  left_wall : ∀ e, C.eL = some e → e ∈ closure I ∧ ScalarRegularEndpointLimits a C.b I e
  right_wall : ∀ e, C.eU = some e → e ∈ closure I ∧ ScalarRegularEndpointLimits a C.b I e
  left_of_interior : ∀ e, C.eL = some e → ∀ r ∈ I, e < r
  right_of_interior : ∀ e, C.eU = some e → ∀ r ∈ I, r < e
  c : ℝ
  c_mem : c ∈ I
  k : ℝ
  k_pos : 0 < k
  v : ℝ
  v_mem : v ∈ I
  lower_inaccessible : C.eL = none → scalarFellerLowerSigma a C.b I c k v = ⊤
  upper_inaccessible : C.eU = none → scalarFellerUpperSigma a C.b I c k v = ⊤

namespace GTSourceRowRegularity

variable {I : Set ℝ} {C : MultilevelUpperCoefficients} (R : GTSourceRowRegularity I C)

include R in
theorem interior_subset : I ⊆ C.domain := by
  rw [R.domain_eq]
  exact fun r hr => Or.inl hr

private theorem mem_of_between_closure {I : Set ℝ} (hI : OrdConnected I)
    {l r u : ℝ} (hl : l ∈ closure I) (hu : u ∈ closure I) (hlr : l < r) (hru : r < u) :
    r ∈ I := by
  have hf := mem_closure_iff_frequently.mp hl
  have hg := mem_closure_iff_frequently.mp hu
  obtain ⟨x,hx,hxr⟩ := (hf.and_eventually (Iio_mem_nhds hlr)).exists
  obtain ⟨y,hy,hry⟩ := (hg.and_eventually (Ioi_mem_nhds hru)).exists
  exact hI.out hx hy ⟨hxr.le,hry.le⟩

include R in
theorem chart_subset_domain {l u : ℝ} (hl : l ∈ I) (hu : u ∈ I) :
    Icc (C.eL.getD l) (C.eU.getD u) ⊆ C.domain := by
  have hEndL : C.eL.getD l ∈ C.domain ∧ C.eL.getD l ∈ closure I := by
    rcases C.eL.eq_none_or_eq_some with he | ⟨v,he⟩
    · rw [he,Option.getD_none]
      exact ⟨R.interior_subset hl,subset_closure hl⟩
    · refine ⟨?_,?_⟩
      · rw [R.domain_eq]
        exact Or.inr (Or.inl (by simp [he]))
      · simpa only [he,Option.getD_some] using (R.left_wall v he).1
  have hEndU : C.eU.getD u ∈ C.domain ∧ C.eU.getD u ∈ closure I := by
    rcases C.eU.eq_none_or_eq_some with he | ⟨v,he⟩
    · rw [he,Option.getD_none]
      exact ⟨R.interior_subset hu,subset_closure hu⟩
    · refine ⟨?_,?_⟩
      · rw [R.domain_eq]
        exact Or.inr (Or.inr (by simp [he]))
      · simpa only [he,Option.getD_some] using (R.right_wall v he).1
  intro x hx
  rcases hx.1.eq_or_lt with hL | hL
  · exact hL ▸ hEndL.1
  rcases hx.2.eq_or_lt with hU | hU
  · exact hU.symm ▸ hEndU.1
  exact R.interior_subset (mem_of_between_closure R.regular.ordConnected hEndL.2 hEndU.2 hL hU)

include R in
/-- The diffusion coefficient is continuous on the full physical state
space, with the prescribed extended value at each reflecting endpoint. -/
theorem continuousOn_noise : ContinuousOn C.σ C.domain := by
  have hInt : ContinuousOn C.σ I := by
    rw [R.diffusion_eq]
    exact (continuousOn_const.mul R.regular.diffusion.continuousOn).sqrt
  have hWall (e : ℝ) (h : ScalarRegularEndpointLimits R.a C.b I e) :
      ContinuousWithinAt C.σ (insert e I) e := by
    rw [R.diffusion_eq]
    exact ((continuousOn_const.mul (h.continuousOn_insertWall R.regular).1).sqrt) e (mem_insert _ _)
  intro x hx
  rw [R.domain_eq] at hx ⊢
  rcases hx with h | hl | hu
  · exact ((hInt x h).continuousAt (R.regular.isOpen.mem_nhds h)).continuousWithinAt
  · apply (hWall x (R.left_wall x hl).2).mono_of_mem_nhdsWithin
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    rcases C.eU.eq_none_or_eq_some with he | ⟨u,he⟩
    · refine ⟨univ,univ_mem,?_⟩
      rintro y ⟨_,hy | hy | hy⟩
      · exact Or.inr hy
      · exact Or.inl (Option.some.inj (hy.symm.trans hl))
      · simp [he] at hy
    · have hxU := (R.left_of_interior x hl R.c R.c_mem).trans (R.right_of_interior u he R.c R.c_mem)
      refine ⟨Iio u,Iio_mem_nhds hxU,?_⟩
      rintro y ⟨hyU,hy | hy | hy⟩
      · exact Or.inr hy
      · exact Or.inl (Option.some.inj (hy.symm.trans hl))
      · exact (ne_of_lt hyU (Option.some.inj (hy.symm.trans he))).elim
  · apply (hWall x (R.right_wall x hu).2).mono_of_mem_nhdsWithin
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    rcases C.eL.eq_none_or_eq_some with he | ⟨l,he⟩
    · refine ⟨univ,univ_mem,?_⟩
      rintro y ⟨_,hy | hy | hy⟩
      · exact Or.inr hy
      · simp [he] at hy
      · exact Or.inl (Option.some.inj (hy.symm.trans hu))
    · have hLx := (R.left_of_interior l he R.c R.c_mem).trans (R.right_of_interior x hu R.c R.c_mem)
      refine ⟨Ioi l,Ioi_mem_nhds hLx,?_⟩
      rintro y ⟨hyL,hy | hy | hy⟩
      · exact Or.inr hy
      · exact (ne_of_gt hyL (Option.some.inj (hy.symm.trans he))).elim
      · exact Or.inl (Option.some.inj (hy.symm.trans hu))

theorem exists_buildGeometry (E : ScalarInteriorExhaustion I R.c) (n : ℕ) :
    Nonempty (MultilevelBuildRowGeometry I C.domain R.c n C.eL C.eU) := by
  apply MultilevelBuildRowGeometry.exists_of_exhaustion E R.left_of_interior R.right_of_interior
  · exact fun _ hl _ hu _ => R.chart_subset_domain hl hu
  · rw [R.domain_eq]
    exact fun _ h => h

end GTSourceRowRegularity

end InterlacingDiffusions.Stochastic.ScalarStartLaw
