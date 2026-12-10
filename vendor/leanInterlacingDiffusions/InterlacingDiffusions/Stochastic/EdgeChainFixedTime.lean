module

public import InterlacingDiffusions.Stochastic.MovingWallContactAtomlessness

/-! Deterministic-time strict order for localized reflected edge chains. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

private theorem measure_null_adjacent_contact_of_first
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (contact : Fin n → Ω → Prop) (live : Ω → Prop)
    (hFirst : ∀ i : Fin n, P {ω | live ω ∧ contact i ω ∧
      ∀ j : Fin n, j < i → ¬ contact j ω} = 0) :
    P {ω | live ω ∧ ∃ i, contact i ω} = 0 := by
  classical
  apply measure_mono_null
    (t := ⋃ i : Fin n, {ω | live ω ∧ contact i ω ∧ ∀ j : Fin n, j < i → ¬ contact j ω})
  · intro ω hω
    obtain ⟨hLive,i,hi⟩ := hω
    let C := Finset.univ.filter (fun j => contact j ω)
    have hC : C.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    let k := C.min' hC
    refine mem_iUnion.mpr ⟨k,hLive,(Finset.mem_filter.mp (C.min'_mem hC)).2,?_⟩
    intro j hj hc
    have hjC : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
    exact (not_le_of_gt hj) (C.min'_le j hjC)
  · exact measure_iUnion_null hFirst

private theorem fin_castSucc_eq_zero_or_succ {n : ℕ} (i : Fin n) :
    i.castSucc = 0 ∨ ∃ j : Fin n, j < i ∧ j.succ = i.castSucc := by
  by_cases h : i.val = 0
  · exact Or.inl (Fin.ext h)
  · let j : Fin n := ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
    refine Or.inr ⟨j, ?_, Fin.ext ?_⟩
    · change i.val - 1 < i.val
      omega
    · change i.val - 1 + 1 = i.val
      omega

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {ℱ : Filtration ℝ≥0 m}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {b : Fin (n+1) → ℝ → ℝ}
  {lower upper : Fin (n+1) → Ω → C(ℝ≥0, ℝ)}
  {τ : Fin (n+1) → Ω → ℝ≥0}
  (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    σ (b i) (lower i) (upper i) (τ i))

/-- At a positive deterministic time, any live localized edge chain
has distinct neighboring coordinates. For a right edge each successor
uses its predecessor as its lower wall, and for a left edge as its
upper wall. A compact prefix may include auxiliary opposite walls,
which are assumed inactive at the observation time. -/
theorem measure_null_edgeChain_adjacent_contact
    (reflectAbove : Bool) {l u : ℝ} (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hb : ∀ i, ContinuousOn (b i) (Icc l u))
    (hσ : ContinuousOn σ (Icc l u)) (hσpos : ∀ z ∈ Icc l u, 0 < σ z)
    (hN : ∀ z ∈ Icc l u, deriv f z * σ z = 1)
    (hRange : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ τ i ω, (S i).path s ω ∈ Icc l u)
    (hInd : ∀ i : Fin n, IndepFun (fun ω t => B i.succ t ω)
      (fun ω t => B i.castSucc t ω) P)
    (hWall : ∀ i : Fin n, ∀ᵐ ω ∂P, ∀ s, s ≤ τ i.succ ω → s ≤ τ i.castSucc ω →
      (if reflectAbove then lower i.succ ω s else upper i.succ ω s) = (S i.castSucc).path s ω)
    {t : ℝ≥0} (ht : 0 < t) (live : Ω → Prop)
    (hLive : ∀ᵐ ω ∂P, live ω → ∀ i, t ≤ τ i ω)
    (hBase : ∀ᵐ ω ∂P, live ω → (S 0).path t ω ∈ Ioo (lower 0 ω t) (upper 0 ω t))
    (hOpposite : ∀ i : Fin n, ∀ᵐ ω ∂P, live ω →
      if reflectAbove then (S i.succ).path t ω < upper i.succ ω t
      else lower i.succ ω t < (S i.succ).path t ω) :
    P {ω | live ω ∧ ∃ i : Fin n, (S i.succ).path t ω = (S i.castSucc).path t ω} = 0 := by
  apply measure_null_adjacent_contact_of_first P
    (fun i ω => (S i.succ).path t ω = (S i.castSucc).path t ω) live
  intro i
  have hWallAll := ae_all_iff.mpr hWall
  have hOppAll := ae_all_iff.mpr hOpposite
  have hLoAll := ae_all_iff.mpr (fun i => (S i).lower_bound)
  have hUpAll := ae_all_iff.mpr (fun i => (S i).upper_bound)
  have hNull := (S i.succ).fixedTime_movingReflectedWallContact_null_of_C2 (S i.castSucc) (hInd i)
    f hf (hb _) (hb _) hσ hσpos hN (hRange _) (hRange _) ht
  have hNull' : P {ω | t ≤ τ i.succ ω ∧ t ≤ τ i.castSucc ω ∧
      lower i.succ ω t < upper i.succ ω t ∧ (S i.succ).path t ω = (S i.castSucc).path t ω ∧
      (S i.castSucc).path t ω ∈ Ioo (lower i.castSucc ω t) (upper i.castSucc ω t)} = 0 := by
    cases reflectAbove
    · exact hNull.2 (hWall i)
    · exact hNull.1 (hWall i)
  refine measure_mono_null_ae ?_ hNull'
  filter_upwards [hLive,hBase,hWallAll,hOppAll,hLoAll,hUpAll]
    with ω hL h0 hW hO hLo hUp hA
  obtain ⟨hLive',hEq,hEarlier⟩ := hA
  have hCut := hL hLive'
  refine ⟨hCut _,hCut _,?_,hEq,?_⟩
  · have h := hO i hLive'
    cases reflectAbove
    · exact h.trans_le (hUp _ t (hCut _))
    · exact (hLo _ t (hCut _)).trans_lt h
  · rcases fin_castSucc_eq_zero_or_succ i with hZero | ⟨j,hji,hj⟩
    · rw [hZero]
      exact h0 hLive'
    · rw [← hj]
      have hwall := hW j t (hCut _) (hCut _)
      have hopp := hO j hLive'
      cases reflectAbove
      · refine ⟨hopp,(hUp j.succ t (hCut _)).lt_of_ne ?_⟩
        intro he
        exact hEarlier j hji (he.trans hwall)
      · refine ⟨(hLo j.succ t (hCut _)).lt_of_ne ?_,hopp⟩
        intro he
        exact hEarlier j hji (he.symm.trans hwall)

/-- For the source diffusion coefficient, the unit-noise change of
coordinate on the compact prefix is produced by the existing Lamperti
primitive. The coefficients of the compact prefixes may be extended
arbitrarily away from the prescribed compact interval. -/
theorem measure_null_edgeChain_adjacent_contact_of_regular
    (reflectAbove : Bool) {a b₀ : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b₀ I) {c l u : ℝ} (hc : c ∈ I)
    (hlu : l ≤ u) (hI : Icc l u ⊆ I)
    (hb : ∀ i, ContinuousOn (b i) (Icc l u))
    (hσEq : ∀ z ∈ Icc l u, σ z = Real.sqrt (2*a z))
    (hRange : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ τ i ω, (S i).path s ω ∈ Icc l u)
    (hInd : ∀ i : Fin n, IndepFun (fun ω t => B i.succ t ω)
      (fun ω t => B i.castSucc t ω) P)
    (hWall : ∀ i : Fin n, ∀ᵐ ω ∂P, ∀ s, s ≤ τ i.succ ω → s ≤ τ i.castSucc ω →
      (if reflectAbove then lower i.succ ω s else upper i.succ ω s) = (S i.castSucc).path s ω)
    {t : ℝ≥0} (ht : 0 < t) (live : Ω → Prop)
    (hLive : ∀ᵐ ω ∂P, live ω → ∀ i, t ≤ τ i ω)
    (hBase : ∀ᵐ ω ∂P, live ω → (S 0).path t ω ∈ Ioo (lower 0 ω t) (upper 0 ω t))
    (hOpposite : ∀ i : Fin n, ∀ᵐ ω ∂P, live ω →
      if reflectAbove then (S i.succ).path t ω < upper i.succ ω t
      else lower i.succ ω t < (S i.succ).path t ω) :
    P {ω | live ω ∧ ∃ i : Fin n, (S i.succ).path t ω = (S i.castSucc).path t ω} = 0 := by
  obtain ⟨f,hf,_,_,hF⟩ := exists_scalar_C2_segment_extension R.isOpen
    (R.lampertiPrimitive_contDiffOn hc) hlu hI
  have hσ : ContinuousOn σ (Icc l u) :=
    (Real.continuous_sqrt.comp_continuousOn
      ((continuousOn_const.mul R.diffusion.continuousOn).mono hI)).congr hσEq
  have hσpos (z : ℝ) (hz : z ∈ Icc l u) : 0 < σ z := by
    rw [hσEq z hz]
    exact Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive z (hI hz)))
  have hN (z : ℝ) (hz : z ∈ Icc l u) : deriv f z * σ z = 1 := by
    rw [(hF z hz).deriv_eq,hσEq z hz]
    exact R.lampertiPrimitive_normalizes_noise hc (hI hz)
  exact measure_null_edgeChain_adjacent_contact S reflectAbove f hf hb hσ hσpos hN
    hRange hInd hWall ht live hLive hBase hOpposite

end InterlacingDiffusions.Stochastic
