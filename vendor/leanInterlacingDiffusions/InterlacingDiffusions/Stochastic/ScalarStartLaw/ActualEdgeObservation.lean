module

public import InterlacingDiffusions.Stochastic.EdgeChainFixedTime
public import InterlacingDiffusions.Stochastic.CompactEdgeClock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeProductTrace

/-! Strict deterministic-time observation on the live edge prefix. The
compact fixed-time contact estimate is applied to the actual spatial
exhaustion clocks. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- An interior prefix with the genuine predecessor walls has a strict
edge observation at every positive deterministic horizon. -/
theorem ae_edgeStrictInterior_at_positive_time_of_compactStart
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
    {hB : ∀ i, IsBrownianReal (B i) P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun sample => B i t sample - B i s sample) inferInstance) (ℱ s) P}
    {a : ℝ → ℝ} {d : Fin (n+1) → ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    (E : ScalarInteriorExhaustion I c) (regular : ∀ i, ScalarDiffusionRegularOn a (d i) I) (hc : c ∈ I)
    (side : Bool) {lower upper : Fin (n+1) → Ω → C(ℝ≥0, ℝ)}
    {T : ℝ≥0} (hT : 0 < T)
    (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2*a z)) (d i) (lower i) (upper i) (fun _ => T))
    (startSet : Set ℝ) (hCompact : IsCompact startSet) (hInside : startSet ⊆ I)
    (hStart : ∀ᵐ sample ∂P, ∀ i, (S i).path 0 sample ∈ startSet)
    (hRange : ∀ᵐ sample ∂P, ∀ r ≤ T, ∀ i, (S i).path r sample ∈ I)
    (hInd : ∀ i : Fin n, IndepFun (fun sample r => B i.succ r sample)
      (fun sample r => B i.castSucc r sample) P)
    (hWall : ∀ i : Fin n, ∀ᵐ sample ∂P, ∀ r ≤ T,
      (if side then upper i.succ sample r else lower i.succ sample r) = (S i.castSucc).path r sample)
    (hBase : ∀ᵐ sample ∂P, (S 0).path T sample ∈ Ioo (lower 0 sample T) (upper 0 sample T))
    (hOther : ∀ i : Fin n, ∀ᵐ sample ∂P,
      if side then lower i.succ sample T < (S i.succ).path T sample
      else (S i.succ).path T sample < upper i.succ sample T) :
    ∀ᵐ sample ∂P, (fun i => (S i).path T sample) ∈ edgeStrictInterior side I := by
  let X (t : ℝ≥0) (sample : Ω) (i : Fin (n+1)) := (S i).path t sample
  have hXc : ∀ᵐ sample ∂P, Continuous (fun t => X t sample) := by
    filter_upwards [ae_all_iff.mpr (fun i => (S i).continuous_path)] with sample hh
    exact continuous_pi hh
  obtain ⟨N,hN⟩ := E.eventually_contains_compact hCompact hInside
  let j (k : ℕ) := N+k
  let q (k : ℕ) (r : ℝ≥0) (sample : Ω) :=
    compactVectorSensor (E.lower (j k)) (E.upper (j k)) (X r sample)
  let ρ (k : ℕ) := boundedClosedExitTime (q k) T
  have hρT (k : ℕ) (sample : Ω) : ρ k sample ≤ T := boundedClosedExitTime_le _ _ _
  have hEq : ∀ᵐ sample ∂P, ∃ k, ρ k sample = T := by
    filter_upwards [hXc,hRange] with sample hcx hRange'
    obtain ⟨M,hM⟩ := eventually_atTop.mp (compactVectorExit_eventually_eq_horizon E X T sample hcx hRange')
    exact ⟨M,hM (j M) (Nat.le_add_left M N)⟩
  have hStage (k : ℕ) : P {sample | ρ k sample = T ∧
      ∃ i : Fin n, X T sample i.succ = X T sample i.castSucc} = 0 := by
    let U (i : Fin (n+1)) := (S i).restrictClock (κ₁ := ρ k) (Eventually.of_forall (hρT k))
    have hU (i : Fin (n+1)) : ∀ᵐ sample ∂P, ∀ r ≤ ρ k sample,
        (U i).path r sample ∈ Icc (E.lower (j k)) (E.upper (j k)) := by
      filter_upwards [hStart,hXc] with sample hh hxc r hr
      have hInit : 0 ≤ q k 0 sample := by
        apply compactVectorSensor_nonneg_iff.mpr
        exact fun l => Ioo_subset_Icc_self (hN _ (Nat.le_add_right _ _) (hh l))
      exact compactVectorSensor_nonneg_iff.mp (closedExit_sensor_nonneg_through (q k) T sample
        ((compactVectorSensor_continuous _ _).comp hxc) hInit r hr) i
    have hW (i : Fin n) : ∀ᵐ sample ∂P, ∀ r, r ≤ ρ k sample → r ≤ ρ k sample →
        (if !side then lower i.succ sample r else upper i.succ sample r) = (U i.castSucc).path r sample := by
      filter_upwards [hWall i] with sample hh r hr _
      have he := hh r (hr.trans (hρT k sample))
      cases side <;> exact he
    have hO (i : Fin n) : ∀ᵐ sample ∂P, ρ k sample = T →
        if !side then (U i.succ).path T sample < upper i.succ sample T
        else lower i.succ sample T < (U i.succ).path T sample := by
      filter_upwards [hOther i] with sample hh _
      cases side <;> exact hh
    exact measure_null_edgeChain_adjacent_contact_of_regular U (!side) (regular 0) hc
      ((E.lower_initial _).trans (E.upper_initial _)).le (E.inside _)
      (fun i => (regular i).drift.mono (E.inside _)) (fun _ _ => rfl) hU hInd hW hT
      (fun sample => ρ k sample = T)
      (Eventually.of_forall fun sample h _ => h.symm.le)
      (hBase.mono fun _ h _ => h) hO
  have hNoContact : ∀ᵐ sample ∂P, ¬ ∃ i : Fin n, X T sample i.succ = X T sample i.castSucc := by
    have hAvoid (k : ℕ) : ∀ᵐ sample ∂P, ¬ (ρ k sample = T ∧
        ∃ i : Fin n, X T sample i.succ = X T sample i.castSucc) :=
      ae_iff.mpr (by simpa only [not_not] using hStage k)
    filter_upwards [hEq,ae_all_iff.mpr hAvoid] with sample hCov hRow
    obtain ⟨k,hk⟩ := hCov
    exact fun h => hRow k ⟨hk,h⟩
  filter_upwards [hNoContact,hRange,ae_all_iff.mpr hWall,
    ae_all_iff.mpr (fun i : Fin (n+1) => (S i).lower_bound),
    ae_all_iff.mpr (fun i : Fin (n+1) => (S i).upper_bound)] with sample hNo hL hW hLo hHi
  refine ⟨hL T le_rfl,?_⟩
  cases side
  · change StrictMono (X T sample)
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hw : lower i.succ sample T = X T sample i.castSucc := hW i T le_rfl
    exact (hw.symm.trans_le (hLo i.succ T le_rfl)).lt_of_ne
      (fun h => hNo ⟨i,h.symm⟩)
  · change StrictAnti (X T sample)
    have hh : StrictMono (fun i => - X T sample i) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have hw : upper i.succ sample T = X T sample i.castSucc := hW i T le_rfl
      exact neg_lt_neg (((hHi i.succ T le_rfl).trans_eq hw).lt_of_ne (fun h => hNo ⟨i,h⟩))
    exact fun _ _ hij => neg_lt_neg_iff.mp (hh hij)

theorem ae_edgeStrictInterior_at_positive_time
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
    {hB : ∀ i, IsBrownianReal (B i) P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun sample => B i t sample - B i s sample) inferInstance) (ℱ s) P}
    {a : ℝ → ℝ} {d : Fin (n+1) → ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    (E : ScalarInteriorExhaustion I c) (regular : ∀ i, ScalarDiffusionRegularOn a (d i) I) (hc : c ∈ I)
    (side : Bool) {lower upper : Fin (n+1) → Ω → C(ℝ≥0, ℝ)}
    {T : ℝ≥0} (hT : 0 < T)
    (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2*a z)) (d i) (lower i) (upper i) (fun _ => T))
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ I)
    (hStart : ∀ᵐ sample ∂P, ∀ i, (S i).path 0 sample = x i)
    (hRange : ∀ᵐ sample ∂P, ∀ r ≤ T, ∀ i, (S i).path r sample ∈ I)
    (hInd : ∀ i : Fin n, IndepFun (fun sample r => B i.succ r sample)
      (fun sample r => B i.castSucc r sample) P)
    (hWall : ∀ i : Fin n, ∀ᵐ sample ∂P, ∀ r ≤ T,
      (if side then upper i.succ sample r else lower i.succ sample r) = (S i.castSucc).path r sample)
    (hBase : ∀ᵐ sample ∂P, (S 0).path T sample ∈ Ioo (lower 0 sample T) (upper 0 sample T))
    (hOther : ∀ i : Fin n, ∀ᵐ sample ∂P,
      if side then lower i.succ sample T < (S i.succ).path T sample
      else (S i.succ).path T sample < upper i.succ sample T) :
    ∀ᵐ sample ∂P, (fun i => (S i).path T sample) ∈ edgeStrictInterior side I := by
  exact ae_edgeStrictInterior_at_positive_time_of_compactStart E regular hc side hT S
    (range x) (finite_range x).isCompact (range_subset_iff.mpr hx)
    (hStart.mono fun _ h i => ⟨i,(h i).symm⟩) hRange hInd hWall hBase hOther

end InterlacingDiffusions.Stochastic.ScalarStartLaw
