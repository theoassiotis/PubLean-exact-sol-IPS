module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeStoppedSource
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeTerminalEnvelope
public import InterlacingDiffusions.Stochastic.CompactEdgeClock
public import InterlacingDiffusions.Stochastic.C12KilledBackwardExhaustion
public import InterlacingDiffusions.Stochastic.ConditionalCutoffLimit

/-! The positive-epsilon backward identity after removing compact spatial
stops from a genuine interior reflected edge prefix. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators ContDiff
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open Analysis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B₀ : ℝ≥0 → Ω → ℝ} {hB₀ : IsBrownianReal B₀ P}
  {ℱ : Filtration ℝ≥0 mΩ} {hB₀a : StronglyAdapted ℱ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B₀ t sample - B₀ s sample) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  (d : Fin (n+1) → ℝ → ℝ)
  (families : ∀ i, LifetimeScalarKernelFamily a (d i) E hB₀ ℱ hB₀a hind₀)
  (dual : ∀ i : Fin n,
    LifetimeScalarKernelFamily a (fun z => deriv a z - d i.succ z) E hB₀ ℱ hB₀a hind₀)
  (regular : ∀ i, ScalarDiffusionRegularOn a (d i) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)
  (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
  (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
  (hb : ∀ i, ∀ z ∈ I, d i z = b₁ i*z+b₀ i)
  (hAdj : ∀ i : Fin n, d i.castSucc = fun z => deriv a z + d i.succ z)
  (v : I)
  (hL : ∀ i : Fin n, scalarFellerLowerSigma a (d i.succ) I anchor scale v.val = ⊤)
  (hU : ∀ i : Fin n, scalarFellerUpperSigma a (d i.succ) I anchor scale v.val = ⊤)

local notation "p" => actualEdgeRankDensity d families regular hNull hanchor hscale
local notation "E₁" => fun upper (i : Fin (n+1)) => edgeScalarEntryBySide upper I (p i)

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
set_option maxHeartbeats 1500000 in
/-- Remove the compact spatial stops at fixed positive remaining time.
The required moment is the supply of an integrable bound for the actual
finite-horizon coordinate paths; it is independent of the determinant. -/
theorem actualEdgeDeterminant_productTest_positiveEpsilon_on_event_of_compactStart (side : Bool)
    (B : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun sample => B i t sample-B i s sample) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun sample => B i t sample - B i s sample) (fun sample => B j t sample - B j s sample) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun sample =>
        (B i t sample - B i s sample,B j t sample - B j s sample)) inferInstance) (ℱ s) P)
    {lower upper : Fin (n+1) → Ω → C(ℝ≥0, ℝ)}
    (T : ℝ≥0)
    (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun x => Real.sqrt (2*a x)) (d i) (lower i) (upper i) (fun _ => T))
    (startSet : Set ℝ) (hCompact : IsCompact startSet) (hInside : startSet ⊆ I)
    (hStart : ∀ᵐ sample ∂P, ∀ i, (S i).path 0 sample ∈ startSet)
    (hLive : ∀ᵐ sample ∂P, ∀ r ≤ T, ∀ i, (S i).path r sample ∈ I)
    (hcontact : ∀ᵐ sample ∂P, ∀ r ≤ T, ∀ i,
      (S i).path r sample = lower i sample r ∨ (S i).path r sample = upper i sample r →
      ∃ j : Fin n, i = j.succ ∧ (S i).path r sample = (S j.castSucc).path r sample)
    (bound : Ω → ℝ) (hbound : Integrable bound P)
    (hMoment : ∀ᵐ sample ∂P, ∀ r ≤ T,
      (∏ i, edgeEvenMomentTest n ((S i).path r sample)) ≤ bound sample)
    (s : ℝ≥0) (hs : s ≤ T) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀)
    (ε : ℝ) (hε : 0 < ε) (l u : Fin (n+1) → ℝ)
    (hlu : ∀ j, l j ≤ u j) (hbox : ∀ j, Icc (l j) (u j) ⊆ I)
    (f : Fin (n+1) → ℝ → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hsupp : ∀ j, tsupport (f j) ⊆ Ioo (l j) (u j)) :
    let Q (r : ℝ) (w : Fin (n+1) → ℝ) :=
      ∫ y in univ.pi (fun j => Icc (l j) (u j)),
        (∏ j, f j (y j)) * edgeDeterminant (E₁ side) r w y
    let Δ (sample : Ω) := Q ε (fun i => (S i).path T sample) -
      Q ((T : ℝ) + ε - (s : ℝ)) (fun i => (S i).path s sample)
    Integrable Δ P ∧ (∫ sample in A₀, Δ sample ∂P) = 0 := by
  classical
  let K := univ.pi (fun j => Icc (l j) (u j))
  let μ : Measure K := (volume : Measure (Fin (n+1) → ℝ)).comap Subtype.val
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure μ := by
    constructor
    rw [Measure.comap_apply _ Subtype.coe_injective
      (MeasurableEmbedding.subtype_coe hKm).measurableSet_image' _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_coe_subtype]
    exact hK.measure_lt_top
  let y (z : K) (j : Fin (n+1)) : I := ⟨z.val j,hbox j (z.prop j (mem_univ _))⟩
  have hy (j : Fin (n+1)) : Continuous (fun z => y z j) :=
    ((continuous_apply j).comp continuous_subtype_val).subtype_mk _
  let w (z : K) := ∏ j, f j (z.val j)
  have hw : Continuous w :=
    continuous_finsetProd _ fun j _ => (hf j).continuous.comp ((continuous_apply j).comp continuous_subtype_val)
  let Q (r : ℝ) (w₀ : Fin (n+1) → ℝ) :=
    ∫ z in K, (∏ j, f j (z j)) * edgeDeterminant (E₁ side) r w₀ z
  have hQ (r : ℝ) (w₀ : Fin (n+1) → ℝ) :
      (∫ z, w z * edgeDeterminant (E₁ side) r w₀ (fun j => (y z j).val) ∂μ) = Q r w₀ := by
    have he (z : K) : (fun j => (y z j).val) = z.val := rfl
    simp_rw [he,w]
    exact integral_subtype_comap (μ := (volume : Measure (Fin (n+1) → ℝ))) hKm
      (fun z => (∏ j, f j (z j)) * edgeDeterminant (E₁ side) r w₀ z)
  let X (r : ℝ≥0) (sample : Ω) (i : Fin (n+1)) := (S i).path r sample
  have hXa : StronglyAdapted ℱ X := by
    intro r
    let : MeasurableSpace Ω := ℱ r
    exact (Measurable.of_eval (fun i => ((S i).adapted r).measurable)).stronglyMeasurable
  have hXc : ∀ᵐ sample ∂P, Continuous (fun r => X r sample) := by
    filter_upwards [ae_all_iff.mpr (fun i => (S i).continuous_path)] with sample hh
    exact continuous_pi hh
  obtain ⟨N,hN⟩ := E.eventually_contains_compact hCompact hInside
  let j (k : ℕ) := N+k
  let q (k : ℕ) (r : ℝ≥0) (sample : Ω) :=
    compactVectorSensor (E.lower (j k)) (E.upper (j k)) (X r sample)
  let ρ (k : ℕ) := boundedClosedExitTime (q k) T
  have hρT (k : ℕ) (sample : Ω) : ρ k sample ≤ T := boundedClosedExitTime_le _ _ _
  have hqa (k : ℕ) : StronglyAdapted ℱ (q k) := fun r =>
    (compactVectorSensor_continuous _ _).comp_stronglyMeasurable (hXa r)
  have hqc (k : ℕ) : ∀ᵐ sample ∂P, Continuous (fun r => q k r sample) :=
    hXc.mono fun _ h => (compactVectorSensor_continuous _ _).comp h
  have hEq : ∀ᵐ sample ∂P, ∀ᶠ k in atTop, ρ k sample = T := by
    filter_upwards [hXc,hLive] with sample hcx hLive'
    obtain ⟨M,hM⟩ := eventually_atTop.mp (compactVectorExit_eventually_eq_horizon E X T sample hcx hLive')
    filter_upwards [eventually_ge_atTop M] with k hk
    exact hM (j k) (hk.trans (Nat.le_add_left k N))
  let θ : ℝ := (T : ℝ)+ε
  have hθ (r : ℝ) (hr : r ≤ (T : ℝ)) : 0 < θ-r := by dsimp [θ]; linarith
  let V (k : ℕ) (r : ℝ≥0) (sample : Ω) :=
    Q (θ - min r (ρ k sample)) (X (min r (ρ k sample)) sample)
  have hMeans (k : ℕ) :
      Integrable (fun sample => V k T sample - V k s sample) P ∧
      (∫ sample in A₀, V k T sample - V k s sample ∂P) = 0 := by
    let C := Icc (0 : ℝ) (T : ℝ) ×ˢ univ.pi (fun _ : Fin (n+1) => Icc (E.lower (j k)) (E.upper (j k)))
    have hC : IsCompact C := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hCU (z : ℝ × (Fin (n+1) → ℝ)) (hz : z ∈ C) : 0 < θ-z.1 ∧ ∀ i, z.2 i ∈ I :=
      ⟨hθ z.1 hz.1.2,fun i => E.inside _ (hz.2 i (mem_univ _))⟩
    let U (i : Fin (n+1)) := (S i).restrictClock (κ₁ := ρ k) (Eventually.of_forall (hρT k))
    have htrace : ∀ᵐ sample ∂P, ∀ r ≤ ρ k sample, ((r : ℝ),fun i => (U i).path r sample) ∈ C := by
      filter_upwards [hStart,hqc k] with sample h₀ hc r hr
      have hs : 0 ≤ q k 0 sample := by
        apply compactVectorSensor_nonneg_iff.mpr
        exact fun i => Ioo_subset_Icc_self (hN _ (Nat.le_add_right _ _) (h₀ i))
      have hp := compactVectorSensor_nonneg_iff.mp (closedExit_sensor_nonneg_through (q k) T sample hc hs r hr)
      exact ⟨⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.mpr (hr.trans (hρT k sample))⟩,fun i _ => hp i⟩
    have hct : ∀ᵐ sample ∂P, ∀ r ≤ ρ k sample, ∀ i,
        (U i).path r sample = lower i sample r ∨ (U i).path r sample = upper i sample r →
        ∃ j : Fin n, i = j.succ ∧ (U i).path r sample = (U j.castSucc).path r sample :=
      hcontact.mono (fun sample hc r hr => hc r (hr.trans (hρT k sample)))
    have h := actualEdgeDeterminant_stopped_setIntegral_increment_zero
      d families dual regular hNull hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU
      side B hB hBa hind hcross hjoint U μ w hw y hy θ C hC hCU htrace hct (q k) (hqa k) (hqc k)
      T s T hs (Eventually.of_forall fun _ => min_le_right _ _) A₀ hA₀
    simpa only [hQ,U,ReflectedPrefixEquation.restrictClock,X,V,ρ] using h
  obtain ⟨C,hC,hBound⟩ := exists_actualEdgeDeterminant_productTest_bound d families dual regular
    hNull hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side θ.toNNReal l u hlu hbox f hf hsupp
  have hLimit (r : ℝ≥0) (hr : r ≤ T) : ∀ᵐ sample ∂P,
      Tendsto (fun k => V k r sample) atTop (𝓝 (Q (θ-r) (X r sample))) := by
    filter_upwards [hEq] with sample h
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with k hk
    simp only [V,hk,min_eq_left hr]
  have hDom (k : ℕ) (r : ℝ≥0) (hr : r ≤ T) : ∀ᵐ sample ∂P, ‖V k r sample‖ ≤ C*bound sample := by
    filter_upwards [hMoment,hLive] with sample hm hl
    have hρ := (min_le_left r (ρ k sample)).trans hr
    have ht : 0 < θ-(min r (ρ k sample) : ℝ) := hθ _ (NNReal.coe_le_coe.mpr hρ)
    have hLe : θ - (↑(min r (ρ k sample)) : ℝ) ≤ θ :=
      sub_le_self _ (NNReal.coe_nonneg (min r (ρ k sample)))
    exact (hBound _ ht (Real.toNNReal_mono hLe) _ (hl _ hρ)).trans
      (mul_le_mul_of_nonneg_left (hm _ hρ) hC)
  have hΔDom (k : ℕ) : ∀ᵐ sample ∂P, ‖V k T sample - V k s sample‖ ≤ 2*C*bound sample := by
    filter_upwards [hDom k T le_rfl,hDom k s hs] with sample h₁ h₂
    exact (norm_sub_le _ _).trans (by linarith)
  have res := setIntegral_sub_eq_zero_of_dominated_cutoff_increments A₀
    (fun k => V k T) (fun k => V k s)
    (fun sample => Q (θ-T) (X T sample)) (fun sample => Q (θ-s) (X s sample))
    (fun sample => 2*C*bound sample) (fun k => (hMeans k).1) (hbound.const_mul (2*C))
    hΔDom (hLimit T le_rfl) (hLimit s hs) (fun k => (hMeans k).2)
  rw [show θ-(T : ℝ) = ε by dsimp [θ]; ring] at res
  exact res

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
set_option maxHeartbeats 1500000 in
/-- The deterministic-start instance of the compact-start result. -/
theorem actualEdgeDeterminant_productTest_positiveEpsilon_on_event (side : Bool)
    (B : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun sample => B i t sample-B i s sample) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun sample => B i t sample - B i s sample) (fun sample => B j t sample - B j s sample) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun sample =>
        (B i t sample - B i s sample,B j t sample - B j s sample)) inferInstance) (ℱ s) P)
    {lower upper : Fin (n+1) → Ω → C(ℝ≥0, ℝ)}
    (T : ℝ≥0)
    (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun x => Real.sqrt (2*a x)) (d i) (lower i) (upper i) (fun _ => T))
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ I)
    (hStart : ∀ᵐ sample ∂P, ∀ i, (S i).path 0 sample = x i)
    (hLive : ∀ᵐ sample ∂P, ∀ r ≤ T, ∀ i, (S i).path r sample ∈ I)
    (hcontact : ∀ᵐ sample ∂P, ∀ r ≤ T, ∀ i,
      (S i).path r sample = lower i sample r ∨ (S i).path r sample = upper i sample r →
      ∃ j : Fin n, i = j.succ ∧ (S i).path r sample = (S j.castSucc).path r sample)
    (bound : Ω → ℝ) (hbound : Integrable bound P)
    (hMoment : ∀ᵐ sample ∂P, ∀ r ≤ T,
      (∏ i, edgeEvenMomentTest n ((S i).path r sample)) ≤ bound sample)
    (s : ℝ≥0) (hs : s ≤ T) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀)
    (ε : ℝ) (hε : 0 < ε) (l u : Fin (n+1) → ℝ)
    (hlu : ∀ j, l j ≤ u j) (hbox : ∀ j, Icc (l j) (u j) ⊆ I)
    (f : Fin (n+1) → ℝ → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hsupp : ∀ j, tsupport (f j) ⊆ Ioo (l j) (u j)) :
    let Q (r : ℝ) (w : Fin (n+1) → ℝ) :=
      ∫ y in univ.pi (fun j => Icc (l j) (u j)),
        (∏ j, f j (y j)) * edgeDeterminant (E₁ side) r w y
    let Δ (sample : Ω) := Q ε (fun i => (S i).path T sample) -
      Q ((T : ℝ) + ε - (s : ℝ)) (fun i => (S i).path s sample)
    Integrable Δ P ∧ (∫ sample in A₀, Δ sample ∂P) = 0 := by
  exact actualEdgeDeterminant_productTest_positiveEpsilon_on_event_of_compactStart d families dual regular hNull hanchor hscale
    a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side B hB hBa hind hcross hjoint T S
    (range x) (finite_range x).isCompact (range_subset_iff.mpr hx)
    (hStart.mono fun _ h i => ⟨i,(h i).symm⟩)
    hLive hcontact bound hbound hMoment s hs A₀ hA₀ ε hε l u hlu hbox f hf hsupp

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
set_option maxHeartbeats 1500000 in
/-- Remove the compact spatial stops at fixed positive remaining time.
The required moment is the supply of an integrable bound for the actual
finite-horizon coordinate paths; it is independent of the determinant. -/
theorem actualEdgeDeterminant_productTest_positiveEpsilon (side : Bool)
    (B : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun sample => B i t sample-B i s sample) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun sample => B i t sample - B i s sample) (fun sample => B j t sample - B j s sample) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun sample =>
        (B i t sample - B i s sample,B j t sample - B j s sample)) inferInstance) (ℱ s) P)
    {lower upper : Fin (n+1) → Ω → C(ℝ≥0, ℝ)}
    (T : ℝ≥0)
    (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun x => Real.sqrt (2*a x)) (d i) (lower i) (upper i) (fun _ => T))
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ I)
    (hStart : ∀ᵐ sample ∂P, ∀ i, (S i).path 0 sample = x i)
    (hLive : ∀ᵐ sample ∂P, ∀ r ≤ T, ∀ i, (S i).path r sample ∈ I)
    (hcontact : ∀ᵐ sample ∂P, ∀ r ≤ T, ∀ i,
      (S i).path r sample = lower i sample r ∨ (S i).path r sample = upper i sample r →
      ∃ j : Fin n, i = j.succ ∧ (S i).path r sample = (S j.castSucc).path r sample)
    (bound : Ω → ℝ) (hbound : Integrable bound P)
    (hMoment : ∀ᵐ sample ∂P, ∀ r ≤ T,
      (∏ i, edgeEvenMomentTest n ((S i).path r sample)) ≤ bound sample)
    (ε : ℝ) (hε : 0 < ε) (l u : Fin (n+1) → ℝ)
    (hlu : ∀ j, l j ≤ u j) (hbox : ∀ j, Icc (l j) (u j) ⊆ I)
    (f : Fin (n+1) → ℝ → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hsupp : ∀ j, tsupport (f j) ⊆ Ioo (l j) (u j)) :
    let Q (r : ℝ) (w : Fin (n+1) → ℝ) :=
      ∫ y in univ.pi (fun j => Icc (l j) (u j)),
        (∏ j, f j (y j)) * edgeDeterminant (E₁ side) r w y
    let V (sample : Ω) := Q ε (fun i => (S i).path T sample)
    Integrable V P ∧ (∫ sample, V sample ∂P) = Q ((T : ℝ)+ε) x := by
  let Q (r : ℝ) (w : Fin (n+1) → ℝ) := ∫ y in univ.pi (fun j => Icc (l j) (u j)),
    (∏ j, f j (y j)) * edgeDeterminant (E₁ side) r w y
  let V (sample : Ω) := Q ε (fun i => (S i).path T sample)
  let q₀ := Q ((T : ℝ) + ε) x
  have h := actualEdgeDeterminant_productTest_positiveEpsilon_on_event d families dual regular
    hNull hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side B hB hBa hind hcross hjoint
    T S x hx hStart hLive hcontact bound hbound hMoment 0 bot_le univ MeasurableSet.univ
    ε hε l u hlu hbox f hf hsupp
  change Integrable (fun sample => V sample - Q ((T : ℝ) + ε - (0 : ℝ≥0)) (fun i => (S i).path 0 sample)) P ∧
    (∫ sample in univ, V sample - Q ((T : ℝ) + ε - (0 : ℝ≥0)) (fun i => (S i).path 0 sample) ∂P) = 0 at h
  have he : (fun sample => V sample - Q ((T : ℝ) + ε - (0 : ℝ≥0)) (fun i => (S i).path 0 sample)) =ᵐ[P]
      fun sample => V sample - q₀ := by
    filter_upwards [hStart] with sample hSample
    rw [funext hSample,NNReal.coe_zero,sub_zero]
  have hi := h.1.congr he
  have hV : Integrable V P := by
    apply (hi.add (integrable_const q₀)).congr
    exact Eventually.of_forall fun sample => sub_add_cancel (V sample) q₀
  have hMean : (∫ sample, V sample - q₀ ∂P) = 0 := by
    rw [← integral_congr_ae he]
    simpa only [Measure.restrict_univ] using h.2
  rw [integral_sub hV (integrable_const q₀),integral_const,probReal_univ,one_smul,sub_eq_zero] at hMean
  exact ⟨hV,hMean⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
