module

public import InterlacingDiffusions.Stochastic.OneWallLifetimeTest
public import InterlacingDiffusions.Analysis.ScalarDiffusionBoundedTest
public import InterlacingDiffusions.Analysis.ScalarDiffusionNonoscillation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedLifetimeThreshold
public import InterlacingDiffusions.Stochastic.ScalarOneWallAtomlessness

/-! The actual scalar one-wall path has the correct physical trace at every
finite opposite lifetime. Coercion to EReal handles both unbounded ends and
finite opposite exit endpoints in the source convention. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions

namespace ScalarOneWallExhaustion

open Stochastic

variable {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  (E : ScalarOneWallExhaustion I isLower wall)

/-- The end opposite the actual reflecting wall, in the physical EReal state space. -/
def oppositeEndpoint (_ : ScalarOneWallExhaustion I isLower wall) : EReal :=
  if isLower then scalarAbsorbingUpper I else scalarAbsorbingLower I

theorem coe_ne_oppositeEndpoint_of_mem {y : ℝ} (hy : y ∈ insert wall I) :
    (y : EReal) ≠ E.oppositeEndpoint := by
  rw [mem_insert_iff] at hy
  cases isLower
  · have h : scalarAbsorbingLower I < (y : EReal) := by
      rcases hy with rfl | hy
      · exact (coe_mem_scalarAbsorbingBounds (E.cutoff_mem 0)).1.trans_lt
          (EReal.coe_lt_coe (E.wall_gap 0))
      · obtain ⟨n,hn⟩ := E.covers y hy
        exact (coe_mem_scalarAbsorbingBounds (E.cutoff_mem n)).1.trans_lt (EReal.coe_lt_coe hn)
    exact h.ne'
  · have h : (y : EReal) < scalarAbsorbingUpper I := by
      rcases hy with rfl | hy
      · exact (EReal.coe_lt_coe (E.wall_gap 0)).trans_le
          (coe_mem_scalarAbsorbingBounds (E.cutoff_mem 0)).2
      · obtain ⟨n,hn⟩ := E.covers y hy
        exact (EReal.coe_lt_coe hn).trans_le (coe_mem_scalarAbsorbingBounds (E.cutoff_mem n)).2
    exact h.ne

theorem cutoff_tendsto_oppositeEndpoint :
    Tendsto (fun n => (E.cutoff n : EReal)) atTop (𝓝 E.oppositeEndpoint) := by
  cases isLower
  · change Tendsto (fun n => (E.cutoff n : EReal)) atTop (𝓝 (scalarAbsorbingLower I))
    have hEq : (⨅ n, (E.cutoff n : EReal)) = scalarAbsorbingLower I := by
      apply le_antisymm
      · apply le_sInf
        rintro _ ⟨y,hy,rfl⟩
        obtain ⟨n,hn⟩ := E.covers y hy
        exact (iInf_le _ n).trans (EReal.coe_le_coe hn.le)
      · exact le_iInf fun n => (coe_mem_scalarAbsorbingBounds (E.cutoff_mem n)).1
    rw [← hEq]
    exact tendsto_atTop_iInf fun _ _ h => EReal.coe_le_coe (E.ordered _ _ h)
  · change Tendsto (fun n => (E.cutoff n : EReal)) atTop (𝓝 (scalarAbsorbingUpper I))
    have hEq : (⨆ n, (E.cutoff n : EReal)) = scalarAbsorbingUpper I := by
      apply le_antisymm
      · exact iSup_le fun n => (coe_mem_scalarAbsorbingBounds (E.cutoff_mem n)).2
      · apply sSup_le
        rintro _ ⟨y,hy,rfl⟩
        obtain ⟨n,hn⟩ := E.covers y hy
        exact (EReal.coe_le_coe hn.le).trans (le_iSup (fun m => (E.cutoff m : EReal)) n)
    rw [← hEq]
    exact tendsto_atTop_iSup fun _ _ h => EReal.coe_le_coe (E.ordered _ _ h)

end ScalarOneWallExhaustion

namespace Stochastic.ScalarOneWallFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ} {ξ : Ω → ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E ξ)

private theorem finite_lifetime_nonoscillation_at_levels
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    {p q : ℝ} (hpq : p < q) (hI : Icc p q ⊆ I) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0, L ≤ T → F.lifetime ω = (L : WithTop ℝ≥0) →
      (∀ᶠ t in 𝓝[<] L, F.path t ω < q) ∨ (∀ᶠ t in 𝓝[<] L, p < F.path t ω) := by
  let f := scalarSmoothStep p q
  have hf := scalarSmoothStep_contDiff p q
  have hJets y (hy : y ∉ Icc p q) := scalarSmoothStep_jets_zero_off_segment hpq hy
  have hwall : deriv f wall = 0 := (hJets wall (fun hw => D.endpoint_outside (hI hw))).1
  obtain ⟨_,_,_,_,H,G,hH,hG,CH,CG,hHb,hGb,hHe,hGe⟩ :=
    R.exists_global_bounded_generator_test p q hpq.le hI f hf
      (fun y hy => (hJets y hy).1) (fun y hy => (hJets y hy).2)
  obtain ⟨M,_,_,hMc,_,_,hRep⟩ :=
    F.exists_neumann_test_representation R D f hf hwall H G hH CH hHb hHe hGe T
  filter_upwards [hMc,hRep] with ω hMc hRep L hLT hL
  let Y (t : ℝ≥0) : ℝ := f (ξ ω) + (∫ r in Ioc (0 : ℝ) (t : ℝ),
    scalarLifetimeCutoff F.lifetime F.path G r.toNNReal ω) + M t ω
  have hY : Continuous Y := (continuous_const.add (F.cutoff_primitive_continuous G hG CG hGb ω)).add hMc
  apply scalarSmoothStep_nonoscillation (z := Y L) hpq
  apply (hY.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (t : WithTop ℝ≥0) < F.lifetime ω := hL ▸ WithTop.coe_lt_coe.mpr ht
  exact (hRep t (ht.le.trans hLT) ht').symm

private theorem finite_lifetime_nonoscillation (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) →
      ∀ p q : ℝ, p < q → Icc p q ⊆ I →
        (∀ᶠ t in 𝓝[<] L, F.path t ω < q) ∨ (∀ᶠ t in 𝓝[<] L, p < F.path t ω) := by
  have hTest (n : ℕ) (p q : ℚ) : ∀ᵐ ω ∂P,
      (p : ℝ) < q → Icc (p : ℝ) (q : ℝ) ⊆ I →
      ∀ L : ℝ≥0, L ≤ scalarInteriorHorizon n → F.lifetime ω = (L : WithTop ℝ≥0) →
        (∀ᶠ t in 𝓝[<] L, F.path t ω < (q : ℝ)) ∨ (∀ᶠ t in 𝓝[<] L, (p : ℝ) < F.path t ω) := by
    by_cases hpq : (p : ℝ) < q
    · by_cases hI : Icc (p : ℝ) (q : ℝ) ⊆ I
      · exact (F.finite_lifetime_nonoscillation_at_levels R D hpq hI
          (scalarInteriorHorizon n)).mono fun _ h _ _ => h
      · exact Eventually.of_forall fun _ _ h => False.elim (hI h)
    · exact Eventually.of_forall fun _ h => False.elim (hpq h)
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => hTest n p q]
    with ω hTest L hL p q hpq hI
  obtain ⟨n,hn⟩ := scalarInteriorHorizon_covers L
  obtain ⟨r,hpr,hrq⟩ := exists_rat_btwn hpq
  obtain ⟨s,hrs,hsq⟩ := exists_rat_btwn hrq
  have hIrs : Icc (r : ℝ) (s : ℝ) ⊆ I := (Icc_subset_Icc hpr.le hsq.le).trans hI
  rcases hTest n r s hrs hIrs L hn.le hL with h | h
  · exact Or.inl (h.mono fun _ ht => ht.trans hsq)
  · exact Or.inr (h.mono fun _ ht => hpr.trans ht)

/-- Every finite opposite lifetime of the actual reflecting path ends
at the exact physical EReal endpoint opposite its fixed wall. -/
theorem finite_lifetime_tendsto_oppositeEndpoint (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) →
      Tendsto (fun t => (F.path t ω : EReal)) (𝓝[<] L) (𝓝 E.oppositeEndpoint) := by
  filter_upwards [F.finite_lifetime_nonoscillation R D,F.path_mem_before_lifetime,
    F.clock_tendsto_finite_lifetime,F.finite_lifetime_compact_escape]
    with ω hNon hMem hClock hEscape L hL
  have hInt : ∀ᶠ t in 𝓝[<] L, F.path t ω ∈ insert wall I := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hMem t (hL ▸ WithTop.coe_lt_coe.mpr ht)
  have hSnap := (hEscape L hL ∅ isCompact_empty (empty_subset _)).mono fun _ hn => hn.2.1
  cases isLower
  · change Tendsto _ _ (𝓝 (scalarAbsorbingLower I))
    apply tendsto_order.mpr
    refine ⟨?_,?_⟩
    · intro a ha
      filter_upwards [hInt] with t ht
      have he : scalarAbsorbingLower I ≤ (F.path t ω : EReal) := by
        rcases ht with he | hm
        · exact (coe_mem_scalarAbsorbingBounds (E.cutoff_mem 0)).1.trans
            (EReal.coe_le_coe (E.wall_gap 0).le) |>.trans_eq (congrArg Real.toEReal he).symm
        · exact (coe_mem_scalarAbsorbingBounds hm).1
      exact ha.trans_le he
    · intro v hv
      obtain ⟨_,⟨q,hq,rfl⟩,hqv⟩ := sInf_lt_iff.mp hv
      obtain ⟨j,hj⟩ := E.covers q hq
      let p := E.cutoff j
      have hp : p ∈ I := E.cutoff_mem j
      rcases hNon L hL p q hj (R.ordConnected.out hp hq) with hLow | hHigh
      · exact hLow.mono fun _ h => (EReal.coe_lt_coe h).trans hqv
      · have hLate := (hClock L hL).eventually hHigh
        obtain ⟨k,hk,hv⟩ := ((eventually_ge_atTop j).and (hLate.and hSnap)).exists
        have hp' : p < F.path (F.clock k ω) ω := hv.1
        rw [hv.2] at hp'
        exact False.elim ((not_lt_of_ge (E.ordered j k hk)) hp')
  · change Tendsto _ _ (𝓝 (scalarAbsorbingUpper I))
    apply tendsto_order.mpr
    refine ⟨?_,?_⟩
    · intro v hv
      obtain ⟨_,⟨p,hp,rfl⟩,hvp⟩ := lt_sSup_iff.mp hv
      obtain ⟨j,hj⟩ := E.covers p hp
      let q := E.cutoff j
      have hq : q ∈ I := E.cutoff_mem j
      rcases hNon L hL p q hj (R.ordConnected.out hp hq) with hLow | hHigh
      · have hLate := (hClock L hL).eventually hLow
        obtain ⟨k,hk,hv⟩ := ((eventually_ge_atTop j).and (hLate.and hSnap)).exists
        have hq' : F.path (F.clock k ω) ω < q := hv.1
        rw [hv.2] at hq'
        exact False.elim ((not_lt_of_ge (E.ordered j k hk)) hq')
      · exact hHigh.mono fun _ h => hvp.trans (EReal.coe_lt_coe h)
    · intro a ha
      filter_upwards [hInt] with t ht
      have he : (F.path t ω : EReal) ≤ scalarAbsorbingUpper I := by
        rcases ht with he | hm
        · exact (congrArg Real.toEReal he).le.trans ((EReal.coe_le_coe (E.wall_gap 0).le).trans
            (coe_mem_scalarAbsorbingBounds (E.cutoff_mem 0)).2)
        · exact (coe_mem_scalarAbsorbingBounds hm).2
      exact he.trans_lt ha

end Stochastic.ScalarOneWallFamily
end InterlacingDiffusions
