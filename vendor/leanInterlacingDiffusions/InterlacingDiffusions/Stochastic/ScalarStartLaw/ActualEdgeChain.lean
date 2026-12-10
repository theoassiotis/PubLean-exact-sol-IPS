module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeCoordinate

/-! Recursively assemble the two oriented edge SDERs from the scalar
one-wall construction, with the actual predecessor as the moving wall.
Weak order at time zero includes repeated interior coordinates. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {I : Set ℝ} {a : ℝ → ℝ} {b : Fin (n+1) → ℝ → ℝ}

/-- A finite restriction of the original edge equations on the specified
Brownian basis. Its only possible wall contacts are with the preceding
coordinate, using the orientation of (53) or (56). -/
structure ActualEdgeChainPrefix (hB : ∀ i, IsBrownianReal (B i) P)
    (hBa : ∀ i, StronglyAdapted ℱ (B i)) (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (a : ℝ → ℝ) (b : Fin (n+1) → ℝ → ℝ) (side : Bool)
    (X LP UP : ℝ≥0 → Ω → Fin (n+1) → ℝ) (r : Ω → ℝ≥0) where
  lower : Fin (n+1) → Ω → C(ℝ≥0, ℝ)
  upper : Fin (n+1) → Ω → C(ℝ≥0, ℝ)
  equation : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    (fun z => Real.sqrt (2 * a z)) (b i) (lower i) (upper i) r
  lower_adapted : ∀ i, StronglyAdapted ℱ (fun t ω => (equation i).lowerPush ω t)
  upper_adapted : ∀ i, StronglyAdapted ℱ (fun t ω => (equation i).upperPush ω t)
  path_eq : ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (equation i).path t ω = X t ω i
  push_eq : ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i,
    (equation i).lowerPush ω t = LP t ω i ∧ (equation i).upperPush ω t = UP t ω i
  base_walls : ∀ᵐ ω ∂P, ∀ t ≤ r ω,
    lower 0 ω t = X t ω 0 - 1 ∧ upper 0 ω t = X t ω 0 + 1
  successor_walls : ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i : Fin n,
    (if side then upper i.succ ω t else lower i.succ ω t) = X t ω i.castSucc ∧
    if side then lower i.succ ω t = X t ω i.succ - 1 else upper i.succ ω t = X t ω i.succ + 1

/-- A global interior solution of the edge SDER. Finite-prefix equations
keep the original Brownian drivers and the actual contact regulators. -/
structure ActualEdgeChain (hB : ∀ i, IsBrownianReal (B i) P)
    (hBa : ∀ i, StronglyAdapted ℱ (B i)) (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (I : Set ℝ) (a : ℝ → ℝ) (b : Fin (n+1) → ℝ → ℝ) (side : Bool)
    (ξ : Ω → Fin (n+1) → ℝ) where
  path : ℝ≥0 → Ω → Fin (n+1) → ℝ
  adapted : StronglyAdapted ℱ path
  continuous : ∀ᵐ ω ∂P, Continuous (fun t => path t ω)
  initial : ∀ᵐ ω ∂P, path 0 ω = ξ ω
  interior : ∀ᵐ ω ∂P, ∀ t i, path t ω i ∈ I
  lowerPush : ℝ≥0 → Ω → Fin (n+1) → ℝ
  upperPush : ℝ≥0 → Ω → Fin (n+1) → ℝ
  lowerPush_adapted : StronglyAdapted ℱ lowerPush
  upperPush_adapted : StronglyAdapted ℱ upperPush
  push_regular : ∀ᵐ ω ∂P, ∀ i,
    (Continuous (fun t => lowerPush t ω i) ∧ Monotone (fun t => lowerPush t ω i) ∧ lowerPush 0 ω i = 0) ∧
    (Continuous (fun t => upperPush t ω i) ∧ Monotone (fun t => upperPush t ω i) ∧ upperPush 0 ω i = 0)
  finitePrefix : ∀ r : Ω → ℝ≥0,
    Nonempty (ActualEdgeChainPrefix hB hBa hind a b side path lowerPush upperPush r)

namespace ActualEdgeChainPrefix

variable {side : Bool} {X LP UP : ℝ≥0 → Ω → Fin (n+1) → ℝ} {r : Ω → ℝ≥0}
  (Q : ActualEdgeChainPrefix hB hBa hind a b side X LP UP r)

/-- Every possible wall contact belongs to the pushed coordinate of an
adjacent pair, as needed for the determinant reflecting conditions. -/
theorem predecessor_contact : ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i,
    (Q.equation i).path t ω = Q.lower i ω t ∨ (Q.equation i).path t ω = Q.upper i ω t →
    ∃ j : Fin n, i = j.succ ∧ (Q.equation i).path t ω = (Q.equation j.castSucc).path t ω := by
  filter_upwards [Q.path_eq,Q.base_walls,Q.successor_walls] with ω hp hb hs t ht i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [hp t ht 0,(hb t ht).1,(hb t ht).2]
    rintro (h | h) <;> linarith
  · rw [hp t ht]
    have h := hs t ht j
    by_cases hside : side = false
    · simp only [hside,Bool.false_eq_true,ite_false] at h
      rw [h.1,h.2]
      rintro (hc | hc)
      · exact ⟨j,rfl,hc.trans (hp t ht _).symm⟩
      · linarith
    · have hside' : side = true := Bool.eq_true_of_not_eq_false hside
      simp only [hside',ite_true] at h
      rw [h.1,h.2]
      rintro (hc | hc)
      · linarith
      · exact ⟨j,rfl,hc.trans (hp t ht _).symm⟩

private theorem push_eq_zero_of_no_contact (k : StieltjesFunction ℝ≥0) (hzero : k 0 = 0)
    {T : ℝ≥0} (h : ∀ᵐ _ ∂k.measure.restrict (Iic T), False) {t : ℝ≥0} (ht : t ≤ T) : k t = 0 := by
  have hT : k.measure (Iic T) = 0 := by
    simpa only [ae_iff,not_false_eq_true,Set.ofPred_true,Measure.restrict_apply_univ] using h
  have hμ := measure_mono_null (Iic_subset_Iic.mpr ht) hT
  rw [Reflection.stieltjes_measure_Iic_nnreal,hzero,sub_zero,ENNReal.ofReal_eq_zero] at hμ
  exact hμ.antisymm (hzero ▸ k.mono (show 0 ≤ t from bot_le))

include Q in
/-- The fictitious exterior bounds have zero regulators. Consequently
the free coordinate has no push and each successor has exactly the
one signed push in the edge equations. -/
theorem inactive_pushes : ∀ᵐ ω ∂P, ∀ t ≤ r ω,
    LP t ω 0 = 0 ∧ UP t ω 0 = 0 ∧
    ∀ j : Fin n, if side then LP t ω j.succ = 0 else UP t ω j.succ = 0 := by
  filter_upwards [Q.path_eq,Q.push_eq,Q.base_walls,Q.successor_walls,
    ae_all_iff.mpr (fun i => (Q.equation i).lower_contact),
    ae_all_iff.mpr (fun i => (Q.equation i).upper_contact),
    ae_all_iff.mpr (fun i => (Q.equation i).lower_zero),
    ae_all_iff.mpr (fun i => (Q.equation i).upper_zero)] with ω hp hpush hb hs hl hu hL0 hU0 t ht
  have hL : ∀ i, (∀ u ≤ r ω, Q.lower i ω u = X u ω i - 1) → LP t ω i = 0 := by
    intro i hi
    rw [← (hpush t ht i).1]
    refine push_eq_zero_of_no_contact _ (hL0 i) ?_ ht
    filter_upwards [hl i,ae_restrict_mem measurableSet_Iic] with u hc htime
    rw [hp u htime i,hi u htime] at hc
    linarith
  have hU : ∀ i, (∀ u ≤ r ω, Q.upper i ω u = X u ω i + 1) → UP t ω i = 0 := by
    intro i hi
    rw [← (hpush t ht i).2]
    refine push_eq_zero_of_no_contact _ (hU0 i) ?_ ht
    filter_upwards [hu i,ae_restrict_mem measurableSet_Iic] with u hc htime
    rw [hp u htime i,hi u htime] at hc
    linarith
  refine ⟨hL 0 (fun u hu => (hb u hu).1),hU 0 (fun u hu => (hb u hu).2),?_⟩
  intro i
  by_cases hside : side = false
  · simpa only [hside,Bool.false_eq_true,ite_false] using
      hU i.succ (fun u hu => by simpa only [hside,Bool.false_eq_true,ite_false] using (hs u hu i).2)
  · have hside' := Bool.eq_true_of_not_eq_false hside
    simpa only [hside',ite_true] using
      hL i.succ (fun u hu => by simpa only [hside',ite_true] using (hs u hu i).2)

end ActualEdgeChainPrefix

set_option maxHeartbeats 1900000 in
/-- Original-driver construction with coefficients locally regular inside
the source interval and Feller divergence at both ends, including initial
contacts and arbitrary initial distributions on the weak edge chamber. -/
theorem exists_actualEdgeChain (regular : ∀ i, ScalarDiffusionRegularOn a (b i) I)
    {v : ℝ} (hv : v ∈ I) (c k : Fin (n+1) → ℝ)
    (hc : ∀ i, c i ∈ I) (hk : ∀ i, 0 < k i)
    (hSigmaL : ∀ i, scalarFellerLowerSigma a (b i) I (c i) (k i) v = ⊤)
    (hSigmaU : ∀ i, scalarFellerUpperSigma a (b i) I (c i) (k i) v = ⊤)
    (L : Fin (n+1) → ℝ≥0) (hb : ∀ i, LipschitzOnWith (L i) (b i) I)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (side : Bool) (ξ : Ω → Fin (n+1) → ℝ) (hξ : StronglyMeasurable[ℱ 0] ξ)
    (hInit : ∀ᵐ ω ∂P, (∀ i, ξ ω i ∈ I) ∧ ∀ i : Fin n,
      if side then ξ ω i.succ ≤ ξ ω i.castSucc else ξ ω i.castSucc ≤ ξ ω i.succ) :
    Nonempty (ActualEdgeChain hB hBa hind I a b side ξ) := by
  classical
  let kind : Fin (n+1) → Option Bool := Fin.cases none (fun _ => some side)
  let K (i : Fin (n+1)) := Σ Y : ℝ≥0 → Ω → ℝ,
    ActualEdgeCoordinate (hB i) (hBa i) (hind i) I a (b i) (kind i) Y (fun ω => ξ ω i)
  let Y₀ (_ : ℝ≥0) (_ : Ω) := v
  let zero : K 0 := ⟨Y₀, Classical.choice <| exists_actualEdgeCoordinate (regular 0)
    (hc 0) (hk 0) hv (hSigmaL 0) (hSigmaU 0) (L 0) (hb 0) hNull
    (kind 0) Y₀ (fun _ => stronglyMeasurable_const) (.of_forall fun _ => continuous_const)
    (.of_forall fun _ _ => hv) (fun ω => ξ ω 0) ((continuous_apply 0).comp_stronglyMeasurable hξ)
    (hInit.mono fun _ h => ⟨h.1 0,by simp [kind],by simp [kind]⟩)⟩
  let step (i : Fin n) (previous : K i.castSucc) : K i.succ := ⟨previous.2.path,
    Classical.choice <| exists_actualEdgeCoordinate (regular i.succ)
      (hc i.succ) (hk i.succ) hv (hSigmaL i.succ) (hSigmaU i.succ) (L i.succ) (hb i.succ) hNull
      (kind i.succ) previous.2.path previous.2.adapted previous.2.continuous previous.2.interior
      (fun ω => ξ ω i.succ) ((continuous_apply i.succ).comp_stronglyMeasurable hξ)
      (by
        filter_upwards [hInit,previous.2.initial] with ω h hi
        refine ⟨h.1 i.succ,?_,?_⟩
        · intro hside
          rw [hi]
          have hs : side = false := by simpa [kind] using hside
          simpa [hs] using h.2 i
        · intro hside
          rw [hi]
          have hs : side = true := by simpa [kind] using hside
          simpa [hs] using h.2 i)⟩
  let coordinates : ∀ i, K i := Fin.induction zero step
  let X (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (coordinates i).2.path t ω
  have hPred (i : Fin n) : (coordinates i.succ).1 = fun t ω => X t ω i.castSucc := by
    simp only [coordinates,Fin.induction_succ,step,X]
  have hA : StronglyAdapted ℱ X := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => ((coordinates i).2.adapted t).measurable).stronglyMeasurable
  have hC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    (ae_all_iff.mpr fun i => (coordinates i).2.continuous).mono fun _ h => continuous_pi h
  have h0 : ∀ᵐ ω ∂P, X 0 ω = ξ ω :=
    (ae_all_iff.mpr fun i => (coordinates i).2.initial).mono fun _ h => funext h
  have hI : ∀ᵐ ω ∂P, ∀ t i, X t ω i ∈ I :=
    (ae_all_iff.mpr fun i => (coordinates i).2.interior).mono fun _ h t i => h i t
  let LP (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (coordinates i).2.lowerPush t ω
  let UP (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (coordinates i).2.upperPush t ω
  have hLA : StronglyAdapted ℱ LP := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => ((coordinates i).2.lowerPush_adapted t).measurable).stronglyMeasurable
  have hUA : StronglyAdapted ℱ UP := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => ((coordinates i).2.upperPush_adapted t).measurable).stronglyMeasurable
  refine ⟨⟨X,hA,hC,h0,hI,LP,UP,hLA,hUA,ae_all_iff.mpr (fun i => (coordinates i).2.push_regular),?_⟩⟩
  intro r
  choose lower upper S hS hLa hUa using fun i => (coordinates i).2.equation r
  refine ⟨⟨lower,upper,S,hLa,hUa,?_,?_,?_,?_⟩⟩
  · exact (ae_all_iff.mpr hS).mono fun _ h t ht i => (h i t ht).1
  · exact (ae_all_iff.mpr hS).mono fun _ h t ht i => (h i t ht).2.2.2
  · filter_upwards [hS 0] with ω h t ht
    exact ⟨by simpa [kind,X] using (h t ht).2.1,by simpa [kind,X] using (h t ht).2.2.1⟩
  · filter_upwards [ae_all_iff.mpr hS] with ω h t ht i
    have hw := And.intro (h i.succ t ht).2.1 (h i.succ t ht).2.2.1
    have he := congrFun (congrFun (hPred i) t) ω
    by_cases hs : side = false
    · have hw' : lower i.succ ω t = (coordinates i.succ).1 t ω ∧
          upper i.succ ω t = X t ω i.succ + 1 := by simpa [kind,hs,X] using hw
      simpa [hs] using And.intro (hw'.1.trans he) hw'.2
    · have hs' : side = true := Bool.eq_true_of_not_eq_false hs
      have hw' : lower i.succ ω t = X t ω i.succ - 1 ∧
          upper i.succ ω t = (coordinates i.succ).1 t ω := by simpa [kind,hs',X] using hw
      simpa [hs'] using And.intro (hw'.2.trans he) hw'.1

end InterlacingDiffusions.Stochastic.ScalarStartLaw
