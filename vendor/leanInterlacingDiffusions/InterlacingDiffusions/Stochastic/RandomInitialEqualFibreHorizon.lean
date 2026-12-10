module

public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibreConstruction
public import InterlacingDiffusions.Stochastic.ReflectedCouplingHorizon

/-! Finite observation horizons of the actual equal-size system. Under
an absolutely continuous law preserving the upper Brownian basis, the
canonical compact equations still describe the original reflected path. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.EqualInitialReflectedSolution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
  {B : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {ℱL : Filtration ℝ≥0 mΩ} {a b : ℝ → ℝ} {I : Set ℝ}
  {x : interiorStrictChamber I (n+1)} {y : Ω → StrictEqualInitialFibre x}
  {z₀ : EqualInitialLive I (n+1)}
  {K : ℝ≥0 → Kernel (EqualInitialLive I (n+1)) (EqualInitialLive I (n+1))}
  (C : EqualInitialReflectedSolution P B hB ℱ hBa hind ℱL a b x y z₀ K)

theorem measurableSet_lt_lifetime (t : ℝ≥0) :
    MeasurableSet {ω | (t : WithTop ℝ≥0) < C.lifetime ω} := by
  simpa only [compl_ofPred, not_le] using (ℱ.le t _ (C.lifetime_isStoppingTime t)).compl

theorem liveObservation_adapted (hI : IsOpen I) (t : ℝ≥0) :
    Measurable[ℱ t] (liveCarrierPath z₀ C.observation t) := by
  classical
  let : MeasurableSpace Ω := ℱ t
  let S := interlacingLiveSet (equalInitialWeak (n+1)) I I
  have hS : MeasurableSet S := interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
    hI.isLocallyClosed hI.isLocallyClosed
  apply (MeasurableEmbedding.subtype_coe hS).measurable_comp_iff.mp
  have hZ : Measurable (C.observation t) := (C.observation_adapted t).measurable
  have hEq : (fun ω => (liveCarrierPath z₀ C.observation t ω).val) =
      fun ω => if C.observation t ω ∈ S then C.observation t ω else z₀.val := by
    funext ω
    by_cases h : C.observation t ω ∈ S
    · have h' : C.observation (t : ℝ).toNNReal ω ∈ S := by simpa only [Real.toNNReal_coe] using h
      rw [liveCarrierPath_coe_of_mem _ _ _ _ h', Real.toNNReal_coe, ite_eq_left h]
    · have h' : C.observation (t : ℝ).toNNReal ω ∉ S := by simpa only [Real.toNNReal_coe] using h
      unfold liveCarrierPath
      rw [dite_eq_right h', ite_eq_right h]
  change Measurable (fun ω => (liveCarrierPath z₀ C.observation t ω).val)
  rw [hEq]
  exact Measurable.ite (hZ hS) hZ measurable_const

theorem upper_mem_strictChamber (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < C.lifetime ω →
      (C.observation t ω).1 ∈ interiorStrictChamber I (n+1) := by
  let e := equalFlowRankEquiv (n+1)
  filter_upwards [C.live,C.strict_rank_live t] with ω hLive hRank ht
  refine ⟨?_,(hLive t ht).2.2.1⟩
  intro i j hij
  have hlt : e.symm (.inl i) < e.symm (.inl j) := by
    change (e.symm (.inl i)).val < (e.symm (.inl j)).val
    simp only [e,equalFlowRankEquiv_symm_val,equalFlowRank]
    omega
  simpa only [e,Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inl] using hRank ht hlt

theorem physicalUpperProjection_at_live_observation (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < C.lifetime ω →
      (physicalUpperProjection x (liveCarrierPath z₀ C.observation t ω)).val =
        (C.observation t ω).1 := by
  filter_upwards [C.live,C.upper_mem_strictChamber t] with ω hLive hX ht
  have hMem : C.observation (t : ℝ).toNNReal ω ∈ interlacingLiveSet (equalInitialWeak (n+1)) I I := by
    simpa only [Real.toNNReal_coe] using hLive t ht
  have hEq : (liveCarrierPath z₀ C.observation t ω).val = C.observation t ω := by
    simpa only [Real.toNNReal_coe] using liveCarrierPath_coe_of_mem z₀ C.observation t ω hMem
  rw [physicalUpperProjection_eq_of_mem]
  · rw [hEq]
  · rw [hEq]
    exact hX ht

theorem lt_lifetime_iff (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < C.lifetime ω ↔ ∃ j, t < C.clock j ω := by
  rw [C.lifetime_eq_iSup ω]
  simp only [lt_iSup_iff,WithTop.coe_lt_coe]

variable {Q : Measure Ω} [IsProbabilityMeasure Q]
  (hBQ : ∀ i, IsBrownianReal (B (.inl i)) Q)
  (hindQ : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B (.inl i) t ω-B (.inl i) s ω) inferInstance) (ℱ s) Q)
  (hac : Q ≪ P) (T : ℝ≥0)

def tiltedPrefixEquation (j : ℕ) (i : Fin (n+1)) :
    ReflectedPrefixEquation Q (B (.inl i)) (hBQ i) ℱ (hBa (.inl i)) (hindQ i)
      (fun r => Real.sqrt (2*a r)) b (C.lowerWall j i) (C.upperWall j i)
      (fun ω => min T (C.clock j ω)) :=
  ((C.reflectedPrefix j i).changeMeasure (hBQ i) (hindQ i) hac).restrictPrefix
    (fun ω => min T (C.clock j ω)) (Eventually.of_forall fun _ => min_le_right _ _)
    (C.lowerWall j i) (C.upperWall j i)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

/-- The actual tilted X equations, their two regulators and the genuine
moving-wall contact measures cover the finite surviving horizon. -/
def reflectedCouplingHorizon
    (hSurvive : ∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < C.lifetime ω) :
    ReflectedCouplingHorizon Q hBQ ℱ (fun i => hBa (.inl i)) hindQ a b
      (InterlacingWallIndices.equal (n+1)) C.observation T where
  lowerPush := C.lowerPush
  upperPush := C.upperPush
  lowerPush_adapted := C.lowerPush_adapted
  upperPush_adapted := C.upperPush_adapted
  cutoff := fun j ω => min T (C.clock j ω)
  lo := C.lowerWall
  hi := C.upperWall
  equation := C.tiltedPrefixEquation hBQ hindQ hac T
  covers := by
    filter_upwards [hSurvive,hac.ae_le C.patch] with ω hs hp
    obtain ⟨j,hj⟩ := (C.lt_lifetime_iff ω T).mp hs
    refine ⟨j,fun t ht => le_min ht (ht.trans hj.le),fun t ht i => ?_⟩
    obtain ⟨hX,_,hL,hU⟩ := hp j t (ht.trans hj.le) i
    exact ⟨hX,hL,hU⟩
  genuine_contacts := fun i => by
    filter_upwards [hac.ae_le C.regulator_contacts] with ω h j
    have hs : Iic (min T (C.clock j ω)) ⊆ Iic (C.clock j ω) :=
      Iic_subset_Iic.mpr (min_le_right _ _)
    exact ⟨ae_restrict_of_ae_restrict_of_subset hs (h j i).1,
      ae_restrict_of_ae_restrict_of_subset hs (h j i).2⟩
  physical_equation := fun i => by
    let S := fun j => C.tiltedPrefixEquation hBQ hindQ hac T j i
    filter_upwards [hac.ae_le C.patch,ae_all_iff.mpr (fun j => (S j).integral_equation),
      ae_all_iff.mpr (fun j => (S j).noise_prefix),ae_all_iff.mpr (fun j => (S j).drift_prefix)]
      with ω hp he hn hd j t ht
    have hPath (s : ℝ≥0) (hs : s ≤ min T (C.clock j ω)) :
        (S j).path s ω = (C.observation s ω).1 i :=
      (hp j s (hs.trans (min_le_right _ _)) i).1
    have hPush := hp j t (ht.trans (min_le_right _ _)) i
    refine ⟨(hn j t ht).trans (congrArg (fun r => Real.sqrt (2*a r)) (hPath t ht)),?_⟩
    have hD : (∫ r in Ioc (0 : ℝ) (t : ℝ), (S j).drift r.toNNReal ω) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), b ((C.observation r.toNNReal ω).1 i) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hrt : r.toNNReal ≤ min T (C.clock j ω) := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
      exact (hd j _ hrt).trans (congrArg b (hPath _ hrt))
    have hh := he j t ht
    rw [hD,hPath t ht,hPath 0 bot_le] at hh
    have hL : (S j).lowerPush ω t = C.lowerPush t ω i := hPush.2.2.1
    have hU : (S j).upperPush ω t = C.upperPush t ω i := hPush.2.2.2
    exact hL ▸ hU ▸ hh

end InterlacingDiffusions.Stochastic.EqualInitialReflectedSolution
