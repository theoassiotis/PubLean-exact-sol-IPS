module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeInitialTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeTransitionTests
public import InterlacingDiffusions.Kernel.SmoothProductBoxIdentification

/-! The fixed-start edge trace used at the observation of a reflected path.
Product tests may vanish around the observed vector. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The strict chamber with the printed rank convention for each edge. -/
def edgeStrictInterior {n : ℕ} (side : Bool) (I : Set ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ I) ∧ if side then StrictAnti x else StrictMono x}

theorem isOpen_edgeStrictInterior {n : ℕ} (side : Bool) {I : Set ℝ} (hI : IsOpen I) :
    IsOpen (edgeStrictInterior (n := n) side I) := by
  let J := {ij : Fin n × Fin n // ij.1 < ij.2}
  have hI' : IsOpen {x : Fin n → ℝ | ∀ i, x i ∈ I} := by
    rw [show {x : Fin n → ℝ | ∀ i, x i ∈ I} = ⋂ i, (fun x => x i) ⁻¹' I by ext x; simp]
    exact isOpen_iInter_of_finite fun i => hI.preimage (continuous_apply i)
  cases side
  · have he : edgeStrictInterior (n := n) false I =
        {x : Fin n → ℝ | ∀ i, x i ∈ I} ∩ ⋂ j : J, {x | x j.val.1 < x j.val.2} := by
      ext x
      simp [edgeStrictInterior,StrictMono,J]
    rw [he]
    exact hI'.inter (isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_apply j.val.1) (continuous_apply j.val.2))
  · have he : edgeStrictInterior (n := n) true I =
        {x : Fin n → ℝ | ∀ i, x i ∈ I} ∩ ⋂ j : J, {x | x j.val.2 < x j.val.1} := by
      ext x
      simp [edgeStrictInterior,StrictAnti,J]
    rw [he]
    exact hI'.inter (isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_apply j.val.2) (continuous_apply j.val.1))

/-- The coordinate product is zero off the box containing all its
individual supports. -/
theorem edgeProductTest_eq_zero_off_box {n : ℕ} (l u : Fin n → ℝ)
    (f : Fin n → ℝ → ℝ) (hSupport : ∀ j, tsupport (f j) ⊆ Icc (l j) (u j))
    {y : Fin n → ℝ} (hy : y ∉ Icc l u) :
    (∏ j, f j (y j)) = 0 := by
  classical
  have he : ∃ j, y j ∉ Icc (l j) (u j) := by
    by_contra! h
    exact hy ⟨fun j => (h j).1,fun j => (h j).2⟩
  obtain ⟨j,hj⟩ := he
  exact Finset.prod_eq_zero (Finset.mem_univ j)
    (image_eq_zero_of_notMem_tsupport (fun h => hj (hSupport j h)))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {n : ℕ} (d : Fin (n+1) → ℝ → ℝ)
  (families : ∀ i, LifetimeScalarKernelFamily a (d i) E hB ℱ hBa hind)
  (regular : ∀ i, ScalarDiffusionRegularOn a (d i) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
  (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
  (hb : ∀ i, ∀ z ∈ I, d i z = b₁ i*z+b₀ i)

local notation "p" => actualEdgeRankDensity d families regular hNull hc hk
local notation "S" => (fun side (i : Fin (n+1)) => edgeScalarEntryBySide side I (p i))

include a₂ a₁ a₀ b₁ b₀ ha hb in
set_option maxHeartbeats 1250000 in
theorem tendsto_actualEdgeDeterminant_productTest_trace
    (side : Bool) (x : Fin (n+1) → ℝ) (hx : x ∈ edgeStrictInterior side I)
    (l u : Fin (n+1) → ℝ) (hlu : l ≤ u) (hBox : Icc l u ⊆ edgeStrictInterior side I)
    (f : Fin (n+1) → ℝ → ℝ) (hf : ∀ j, Continuous (f j))
    (hSupport : ∀ j, tsupport (f j) ⊆ Icc (l j) (u j)) :
    Tendsto (fun t : ℝ≥0 => ∫ y in Icc l u, (∏ j, f j (y j)) * edgeDeterminant (S side) t x y)
      (𝓝[Ioi 0] 0) (𝓝 (∏ j, f j (x j))) := by
  classical
  let D := range x ∪ ⋃ j, Icc (l j) (u j)
  have hD : IsCompact D := (finite_range x).isCompact.union (isCompact_iUnion fun _ => isCompact_Icc)
  have hDI : D ⊆ I := by
    rintro z (⟨j,rfl⟩ | hz)
    · exact hx.1 j
    · obtain ⟨j,hz⟩ := mem_iUnion.mp hz
      let y := update l j z
      have hy : y ∈ Icc l u := by
        refine ⟨fun i => ?_,fun i => ?_⟩
        · by_cases h : i = j
          · subst i; simpa [y] using hz.1
          · simp [y,update_of_ne h]
        · by_cases h : i = j
          · subst i; simpa [y] using hz.2
          · simpa [y,update_of_ne h] using hlu i
      simpa [y] using (hBox hy).1 j
  obtain ⟨j,hj⟩ := E.eventually_contains_compact hD hDI
  have hvw : E.lower j < E.upper j := (E.lower_initial j).trans (E.upper_initial j)
  obtain ⟨r,hr⟩ := E.eventually_contains_compact (K := Icc (E.lower j) (E.upper j)) isCompact_Icc (E.inside j)
  have hL := (hr r le_rfl ⟨le_rfl,hvw.le⟩).1
  have hU := (hr r le_rfl ⟨hvw.le,le_rfl⟩).2
  let M := max |E.lower j| |E.upper j|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hChart (z : ℝ) (hz : z ∈ Icc (E.lower j) (E.upper j)) : |z| ≤ M :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hz.1),
      hz.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  let X (i : Fin (n+1)) : I := ⟨x i,hx.1 i⟩
  have hX (i : Fin (n+1)) : (X i).val ∈ Icc (E.lower j) (E.upper j) :=
    Ioo_subset_Icc_self (hj j le_rfl (Or.inl (mem_range_self i)))
  have hW (y : Fin (n+1) → ℝ) (hy : y ∈ Icc l u) (i : Fin (n+1)) :
      y i ∈ Icc (E.lower j) (E.upper j) :=
    Ioo_subset_Icc_self (hj j le_rfl (Or.inr (mem_iUnion.mpr ⟨i,hy.1 i,hy.2 i⟩)))
  let w (y : Fin (n+1) → ℝ) := ∏ j, f j (y j)
  have hw : Continuous w := continuous_finsetProd _ fun j _ => (hf j).comp (continuous_apply j)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf := hw.continuousOn)
  have hBound (y : Fin (n+1) → ℝ) : |w y| ≤ max C 0 := by
    by_cases hy : y ∈ Icc l u
    · exact (hC y hy).trans (le_max_left _ _)
    · change |∏ j, f j (y j)| ≤ _
      rw [edgeProductTest_eq_zero_off_box l u f hSupport hy,abs_zero]
      exact le_max_right _ _
  choose A B₀ hA hB₀ hGa hGb using fun i : Fin (n+1) =>
    exists_edge_growth_of_quadratic_affine a₂ a₁ a₀ (b₁ i) (b₀ i) ha (hb i)
  have haS : ContDiffOn ℝ ∞ a I :=
    (show ContDiff ℝ ∞ (fun z : ℝ => a₂*z^2+a₁*z+a₀) by fun_prop).contDiffOn.congr ha
  have hbS (i : Fin (n+1)) : ContDiffOn ℝ ∞ (d i) I :=
    (show ContDiff ℝ ∞ (fun z : ℝ => b₁ i*z+b₀ i) by fun_prop).contDiffOn.congr (hb i)
  have hW' : Icc l u ⊆ univ.pi (fun _ : Fin (n+1) => Icc (E.lower j) (E.upper j)) :=
    fun z hz => mem_univ_pi.mpr (hW z hz)
  have hp (i : Fin (n+1)) : (fun t : ℝ => actualLifetimeRegularDensity (families i)
      (regular i) hNull hc hk t.toNNReal) = p i := rfl
  cases side
  · have h := tendsto_actualEdgeLower_initial_trace_of_support d families regular hNull hc hk
      A B₀ hA hB₀ hGa hGb haS hbS hL hvw hU (E.inside r) hM hChart X hX
      (show StrictMono x from hx.2) (Icc l u) measurableSet_Icc hW'
      (fun y hy => (show StrictMono y from (hBox hy).2).monotone)
      w hw (le_max_right _ _) hBound (fun _ hy => edgeProductTest_eq_zero_off_box l u f hSupport hy)
    simpa only [w,X,hp,edgeScalarEntryBySide,Bool.false_eq_true,ite_false,volume_pi] using h
  · have h := tendsto_actualEdgeUpper_initial_trace_of_support d families regular hNull hc hk
      A B₀ hA hB₀ hGa hGb haS hbS hL hvw hU (E.inside r) hM hChart X hX
      (show StrictAnti x from hx.2) (Icc l u) measurableSet_Icc hW'
      (fun y hy => (show StrictAnti y from (hBox hy).2).antitone)
      w hw (le_max_right _ _) hBound (fun _ hy => edgeProductTest_eq_zero_off_box l u f hSupport hy)
    simpa only [w,X,hp,edgeScalarEntryBySide,ite_true,volume_pi] using h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
