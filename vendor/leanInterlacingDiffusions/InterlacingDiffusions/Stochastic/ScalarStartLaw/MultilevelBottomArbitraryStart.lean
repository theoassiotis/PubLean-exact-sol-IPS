module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomLifetime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomComparison

/-! Countable time-zero localization for an arbitrary strict interior
scalar initial value in (32). Each selected branch uses the original
driver, cutoff and actual restart kernel. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

/-- A scalar original-coefficient lifetime from a genuinely arbitrary
initial state. Its restart and all overlap statements refer to the
actual selected physical path and lifetime. -/
structure RandomInitialBottomLifetime
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (ξ : Ω → I) where
  path : ℝ≥0 → Ω → ℝ
  adapted : StronglyAdapted ℱ path
  initial : ∀ ω, path 0 ω = (ξ ω).val
  lifetime : Ω → WithTop ℝ≥0
  stopping : IsStoppingTime ℱ lifetime
  positive : ∀ ω, 0 < lifetime ω
  clock : ℕ → Ω → ℝ≥0
  cover : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) < lifetime ω → ∃ j, t < clock j ω
  equation : ∀ j, UnreflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b (clock j)
  equation_path : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock j ω → (equation j).path t ω = path t ω
  interior : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω → path t ω ∈ I
  continuousAt_before : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    ContinuousAt (fun s => path s ω) t
  restart : ∀ s t : ℝ≥0, ∀ D : Set Ω, MeasurableSet[ℱ s] D →
    Measure.map (path (s+t)) (P.restrict (D ∩ {ω | ((s+t : ℝ≥0) : WithTop ℝ≥0) < lifetime ω})) =
      (Measure.map (path s) (P.restrict (D ∩ {ω | (s : WithTop ℝ≥0) < lifetime ω}))).bind
        (fun y => F.realStartKernel R (y,t))
  supplied_agreement : ∀ q : ℝ≥0 → Ω → ℝ, ∀ T : ℝ≥0,
    StronglyAdapted ℱ q → (∀ᵐ ω ∂P, Continuous (fun t => q t ω)) →
    ∀ U : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b
        (boundedClosedExitTime q T), U.path 0 =ᵐ[P] (fun ω => (ξ ω).val) →
      ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω,
        (t : WithTop ℝ≥0) < lifetime ω → U.path t ω = path t ω

/-- Start selection and pasting of the actual scalar paths and restart
laws on the original Brownian basis, without a bounded-start condition. -/
theorem exists_randomInitialBottomLifetime
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (ξ : Ω → I) (hξ : Measurable[ℱ 0] ξ) :
    Nonempty (RandomInitialBottomLifetime F R ξ) := by
  classical
  let Fits (ω : Ω) (n : ℕ) := (ξ ω).val ∈ Ioo (E.lower n) (E.upper n)
  have hFits (ω : Ω) : ∃ n, Fits ω n := E.covers _ (ξ ω).property
  have hmFits (n : ℕ) : MeasurableSet[ℱ 0] {ω | Fits ω n} :=
    (measurable_subtype_coe.comp hξ) measurableSet_Ioo
  let i (ω : Ω) := Nat.find (hFits ω)
  have hi : Measurable[ℱ 0] i := measurable_find hFits hmFits
  have hAnchor (n : ℕ) : c ∈ Ioo (E.lower n) (E.upper n) :=
    ⟨E.lower_initial n,E.upper_initial n⟩
  have hc : c ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  let C (n : ℕ) := exhaustionAtStart E n (hAnchor n)
  let x (n : ℕ) (ω : Ω) := if Fits ω n then (ξ ω).val else c
  have hx (n : ℕ) : StronglyMeasurable[ℱ 0] (x n) :=
    ((measurable_subtype_coe.comp hξ).piecewise (hmFits n) measurable_const).stronglyMeasurable
  have hIn (n : ℕ) (ω : Ω) : x n ω ∈ Ioo ((C n).lower 0) ((C n).upper 0) := by
    change x n ω ∈ Ioo (E.lower (max 0 n)) (E.upper (max 0 n))
    rw [zero_max]
    by_cases h : Fits ω n
    · simpa only [x,ite_eq_left h] using h
    · simpa only [x,ite_eq_right h] using hAnchor n
  have hStart (ω : Ω) : x (i ω) ω = (ξ ω).val :=
    ite_eq_left (Nat.find_spec (hFits ω))
  let G (n : ℕ) : LifetimeScalarKernelFamily a b (C n) hB ℱ hBa hind :=
    (exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind hnull R hc (C n)).some
  have hK (n : ℕ) : (G n).realStartKernel R = F.realStartKernel R := by
    ext1 q
    by_cases hz : q.1 ∈ I
    · rw [(G n).realStartKernel_apply_of_mem R q hz,F.realStartKernel_apply_of_mem R q hz]
      exact ((G n).interior ⟨q.1,hz⟩).killedLaw_eq_on_same_basis R (F.interior ⟨q.1,hz⟩) q.2
    · rw [(G n).realStartKernel_apply_of_notMem R q hz,F.realStartKernel_apply_of_notMem R q hz]
  choose S hS using fun n => exists_randomInitialInteriorFamily_restart (G n) R hnull
    (x n) (hx n) (hIn n)
  let X := fun t ω => (S (i ω)).path t ω
  let τ := fun ω => (S (i ω)).lifetime ω
  have hτ : IsStoppingTime ℱ τ :=
    isStoppingTime_initial_nat_select i hi (fun n => (S n).lifetime) (fun n => (S n).lifetime_isStoppingTime)
  have hXa : StronglyAdapted ℱ X :=
    stronglyAdapted_initial_nat_select ℱ i hi (fun n => (S n).path) (fun n => (S n).path_adapted)
  refine ⟨{
    path := X
    adapted := hXa
    initial := fun ω => ((S (i ω)).path_initial ω).trans (hStart ω)
    lifetime := τ
    stopping := hτ
    positive := fun ω => (S (i ω)).lifetime_pos ω
    clock := fun n ω => (S (i ω)).clock n ω
    cover := fun ω t h => ((S (i ω)).clock_lt_lifetime_coverage ω t).mp h
    equation := fun j => UnreflectedPrefixEquation.pasteInitialNat i hi (fun n => ((S n).prefix_data j).equation)
    equation_path := ?_
    interior := ae_select_initial_nat i (fun n => (S n).path_mem_before_lifetime)
    continuousAt_before := ae_select_initial_nat i (fun n => (S n).path_continuousAt_before_lifetime)
    restart := ?_
    supplied_agreement := ?_ }⟩
  · filter_upwards [ae_select_initial_nat i (fun n => (S n).path_prefix)] with ω he j t ht
    change ((S (i ω)).prefix_data j).equation.path t ω = (S (i ω)).path t ω
    rw [((S (i ω)).prefix_data j).equation_path]
    exact (he j t ht).symm
  · intro s t D hD
    let A (n : ℕ) := D ∩ {ω | i ω = n}
    have hA (n : ℕ) : MeasurableSet[ℱ s] (A n) :=
      hD.inter ((hi.mono (ℱ.mono bot_le) le_rfl) (measurableSet_singleton n))
    have hX (r : ℝ≥0) : Measurable (X r) := ((hXa r).mono (ℱ.le r)).measurable
    let L (r : ℝ≥0) : Set Ω := {ω | (r : WithTop ℝ≥0) < τ ω}
    let M (n : ℕ) (r : ℝ≥0) : Set Ω := {ω | (r : WithTop ℝ≥0) < (S n).lifetime ω}
    have hMm (n : ℕ) (r : ℝ≥0) : MeasurableSet (M n r) :=
      measurableSet_lt measurable_const (S n).lifetime_isStoppingTime.measurable'
    have hUnion (r : ℝ≥0) : D ∩ L r = ⋃ n, A n ∩ M n r := by
      ext ω
      simp only [A,L,M,τ,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
      exact ⟨fun h => ⟨i ω,⟨h.1,rfl⟩,h.2⟩,
        fun ⟨n,⟨hD,hn⟩,hL⟩ => ⟨hD,by rw [show i ω = n from hn]; exact hL⟩⟩
    have hDisj (r : ℝ≥0) : Pairwise (Disjoint on fun n => A n ∩ M n r) := by
      intro j k hjk
      refine disjoint_left.mpr fun ω h₁ h₂ => hjk ?_
      exact h₁.1.2.symm.trans h₂.1.2
    have hRestr (r : ℝ≥0) :
        P.restrict (D ∩ L r) = Measure.sum (fun n => P.restrict (A n ∩ M n r)) := by
      rw [hUnion r, Measure.restrict_iUnion (hDisj r) (fun n => (ℱ.le s _ (hA n)).inter (hMm n r))]
    have hEq (n : ℕ) (r : ℝ≥0) :
        X r =ᵐ[P.restrict (A n ∩ M n r)] (S n).path r :=
      (ae_restrict_mem ((ℱ.le s _ (hA n)).inter (hMm n r))).mono fun ω h => by
        change (S (i ω)).path r ω = (S n).path r ω
        rw [h.1.2]
    change Measure.map (X (s+t)) (P.restrict (D ∩ L (s+t))) =
      (Measure.map (X s) (P.restrict (D ∩ L s))).bind (fun y => F.realStartKernel R (y,t))
    have hKm : Measurable (fun y : ℝ => F.realStartKernel R (y,t)) :=
      (F.realStartKernel R).measurable.comp (measurable_id.prodMk measurable_const)
    rw [hRestr (s+t),hRestr s,Measure.map_sum (hX (s+t)).aemeasurable,Measure.map_sum (hX s).aemeasurable,
      Measure.bind_sum _ _ hKm.aemeasurable]
    congr 1
    funext n
    rw [Measure.map_congr (hEq n (s+t)),Measure.map_congr (hEq n s)]
    rw [← hK n]
    exact hS n s t (A n) (hA n)
  · intro q T hqa hqc U hU
    have he (n : ℕ) := (S n).agrees_on_initialEvent_closed_prefix_of_regular R q T hqa hqc U
      {ω | i ω = n} (hi (measurableSet_singleton n))
      (hU.mono fun ω hω hn => by
        change i ω = n at hn
        rw [← hn]
        exact hω.trans (hStart ω).symm)
    filter_upwards [ae_all_iff.mpr he] with ω he t ht hl
    exact he (i ω) rfl t ht hl

end InterlacingDiffusions.Stochastic.ScalarStartLaw
