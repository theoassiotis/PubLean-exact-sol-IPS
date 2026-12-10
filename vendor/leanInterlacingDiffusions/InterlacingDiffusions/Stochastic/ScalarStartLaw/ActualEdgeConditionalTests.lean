module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeBackwardLimit

/-! The terminal limit of the backward edge determinant, with the spatial
cutoffs already removed. -/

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
set_option maxHeartbeats 1200000 in
/-- The product-test identity after the terminal limit. An actual
pointwise initial trace on the observed configurations is consumed
together with the uniform polynomial estimate. -/
theorem actualEdgeDeterminant_productTest_setIntegral_transition_of_compactStart (side : Bool)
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
    (s : ℝ≥0) (hs : s < T) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀)
    (l u : Fin (n+1) → ℝ)
    (hlu : ∀ j, l j ≤ u j) (hbox : ∀ j, Icc (l j) (u j) ⊆ I)
    (f : Fin (n+1) → ℝ → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hsupp : ∀ j, tsupport (f j) ⊆ Ioo (l j) (u j))
    (hTrace : ∀ᵐ sample ∂P,
      Tendsto (fun ε : ℝ≥0 => ∫ y in univ.pi (fun j => Icc (l j) (u j)),
        (∏ j, f j (y j)) * edgeDeterminant (E₁ side) ε
          (fun i => (S i).path T sample) y) (𝓝[Ioi 0] 0)
        (𝓝 (∏ j, f j ((S j).path T sample)))) :
    let Q (r : ℝ) (z : Fin (n+1) → ℝ) := ∫ y in univ.pi (fun j => Icc (l j) (u j)),
      (∏ j, f j (y j)) * edgeDeterminant (E₁ side) r z y
    Integrable (fun sample => Q ((T : ℝ) - s) (fun i => (S i).path s sample)) P ∧
    (∫ sample in A₀, ∏ j, f j ((S j).path T sample) ∂P) =
      ∫ sample in A₀, Q ((T : ℝ) - s) (fun i => (S i).path s sample) ∂P := by
  classical
  let K := univ.pi (fun j => Icc (l j) (u j))
  let w (z : Fin (n+1) → ℝ) := ∏ j, f j (z j)
  let Q (r : ℝ) (z : Fin (n+1) → ℝ) :=
    ∫ y in K, w y * edgeDeterminant (E₁ side) r z y
  let X (r : ℝ≥0) (sample : Ω) (j : Fin (n+1)) := (S j).path r sample
  let e (j : ℕ) := 1/((j : ℝ)+1)
  let ep (j : ℕ) := (e j).toNNReal
  have he (j : ℕ) : 0 < e j := by dsimp only [e]; positivity
  have heB (j : ℕ) : e j ≤ 1 := by
    dsimp only [e]
    exact (div_le_one (by positivity : 0 < (j:ℝ)+1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hep (j : ℕ) : (ep j : ℝ) = e j := Real.coe_toNNReal _ (he j).le
  have h0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h0' : Tendsto ep atTop (𝓝[Ioi 0] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [ep,Real.toNNReal_zero,Function.comp_def] using
        continuous_real_toNNReal.continuousAt.tendsto.comp h0,
      Eventually.of_forall fun j => Real.toNNReal_pos.mpr (he j)⟩
  let V (j : ℕ) (sample : Ω) := Q (e j) (X T sample)
  let W (j : ℕ) (sample : Ω) := Q ((T : ℝ) + e j - s) (X s sample)
  have hMeans (j : ℕ) : Integrable (fun sample => V j sample - W j sample) P ∧
      (∫ sample in A₀, V j sample - W j sample ∂P) = 0 :=
    actualEdgeDeterminant_productTest_positiveEpsilon_on_event_of_compactStart d families dual regular hNull hanchor hscale
      a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side B hB hBa hind hcross hjoint T S startSet hCompact hInside hStart
      hLive hcontact bound hbound hMoment s hs.le A₀ hA₀ (e j) (he j) l u hlu hbox f hf hsupp
  obtain ⟨C,hC,hBound⟩ := exists_actualEdgeDeterminant_productTest_bound d families dual regular
    hNull hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side
    ((T : ℝ) + 1).toNNReal l u hlu hbox f hf hsupp
  have hBnd (r : ℝ≥0) (hr : r ≤ T) (q : ℝ) (hq : 0 < q) (hqT : q ≤ (T : ℝ) + 1) :
      ∀ᵐ sample ∂P, ‖Q q (X r sample)‖ ≤ C * bound sample := by
    filter_upwards [hLive,hMoment] with sample hl hm
    exact (hBound _ hq (Real.toNNReal_mono hqT) _ (hl r hr)).trans
      (mul_le_mul_of_nonneg_left (hm r hr) hC)
  have hV (j : ℕ) : ∀ᵐ sample ∂P, ‖V j sample‖ ≤ C * bound sample :=
    hBnd T le_rfl _ (he j) ((heB j).trans (le_add_of_nonneg_left (NNReal.coe_nonneg _)))
  have hElapsed : 0 < (T : ℝ) - s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hs)
  have hW (j : ℕ) : ∀ᵐ sample ∂P, ‖W j sample‖ ≤ C * bound sample := by
    apply hBnd s hs.le
    · linarith [he j,hElapsed]
    · linarith [heB j,NNReal.coe_nonneg s]
  have hVlim : ∀ᵐ sample ∂P, Tendsto (fun j => V j sample) atTop (𝓝 (w (X T sample))) := by
    filter_upwards [hTrace] with sample hh
    simpa only [Q,X,K,w,V,Function.comp_def,hep] using hh.comp h0'
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hKI (z : Fin (n+1) → ℝ) (hz : z ∈ K) (j : Fin (n+1)) : z j ∈ I :=
    hbox j (hz j (mem_univ _))
  have hw : Continuous w := continuous_finsetProd _ fun j _ => (hf j).continuous.comp (continuous_apply j)
  obtain ⟨J,_⟩ := exists_actualEdgeWeightedIntegral_backward_jets d families dual regular
    hNull hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side hK hKI w hw.continuousOn
  have hWlim : ∀ᵐ sample ∂P, Tendsto (fun j => W j sample) atTop (𝓝 (Q ((T : ℝ) - s) (X s sample))) := by
    filter_upwards [hLive] with sample hi
    have hTc := (J.hasDerivAt_time ((T : ℝ)-s) (X s sample) ⟨hElapsed,hi s hs.le⟩).continuousAt
    have hR : Tendsto (fun j => (T : ℝ) + e j - (s : ℝ)) atTop (𝓝 ((T : ℝ)-s)) := by
      simpa only [add_zero] using (h0.const_add (T : ℝ)).sub_const (s : ℝ)
    exact hTc.tendsto.comp hR
  have hDom (j : ℕ) : ∀ᵐ sample ∂P, ‖V j sample - W j sample‖ ≤ 2*C*bound sample := by
    filter_upwards [hV j,hW j] with sample h₁ h₂
    exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨hDiff,hMean⟩ := setIntegral_sub_eq_zero_of_dominated_cutoff_increments A₀ V W
    (fun sample => w (X T sample)) (fun sample => Q ((T : ℝ)-s) (X s sample)) (fun sample => 2*C*bound sample)
    (fun j => (hMeans j).1) (hbound.const_mul (2*C)) hDom hVlim hWlim (fun j => (hMeans j).2)
  have hXm : Measurable (X T) := Measurable.of_eval fun i => ((S i).adapted T).measurable.mono (ℱ.le T) le_rfl
  have hWt : Integrable (fun sample => w (X T sample)) P := by
    apply (hbound.const_mul C).mono' (hw.measurable.comp hXm).aestronglyMeasurable
    filter_upwards [hVlim,ae_all_iff.mpr hV] with sample hLim hBound
    exact le_of_tendsto hLim.norm (Eventually.of_forall hBound)
  have hWs : Integrable (fun sample => Q ((T : ℝ)-s) (X s sample)) P := by
    apply (hWt.sub hDiff).congr
    exact Eventually.of_forall fun sample => sub_sub_cancel (w (X T sample)) (Q ((T : ℝ)-s) (X s sample))
  rw [integral_sub hWt.integrableOn hWs.integrableOn,sub_eq_zero] at hMean
  exact ⟨hWs,hMean⟩

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
set_option maxHeartbeats 1200000 in
/-- The deterministic-start instance of the compact-start result. -/
theorem actualEdgeDeterminant_productTest_setIntegral_transition (side : Bool)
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
    (s : ℝ≥0) (hs : s < T) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀)
    (l u : Fin (n+1) → ℝ)
    (hlu : ∀ j, l j ≤ u j) (hbox : ∀ j, Icc (l j) (u j) ⊆ I)
    (f : Fin (n+1) → ℝ → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hsupp : ∀ j, tsupport (f j) ⊆ Ioo (l j) (u j))
    (hTrace : ∀ᵐ sample ∂P,
      Tendsto (fun ε : ℝ≥0 => ∫ y in univ.pi (fun j => Icc (l j) (u j)),
        (∏ j, f j (y j)) * edgeDeterminant (E₁ side) ε
          (fun i => (S i).path T sample) y) (𝓝[Ioi 0] 0)
        (𝓝 (∏ j, f j ((S j).path T sample)))) :
    let Q (r : ℝ) (z : Fin (n+1) → ℝ) := ∫ y in univ.pi (fun j => Icc (l j) (u j)),
      (∏ j, f j (y j)) * edgeDeterminant (E₁ side) r z y
    Integrable (fun sample => Q ((T : ℝ) - s) (fun i => (S i).path s sample)) P ∧
    (∫ sample in A₀, ∏ j, f j ((S j).path T sample) ∂P) =
      ∫ sample in A₀, Q ((T : ℝ) - s) (fun i => (S i).path s sample) ∂P := by
  exact actualEdgeDeterminant_productTest_setIntegral_transition_of_compactStart d families dual regular hNull hanchor hscale
    a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side B hB hBa hind hcross hjoint T S
    (range x) (finite_range x).isCompact (range_subset_iff.mpr hx)
    (hStart.mono fun _ h i => ⟨i,(h i).symm⟩)
    hLive hcontact bound hbound hMoment s hs A₀ hA₀ l u hlu hbox f hf hsupp hTrace

end InterlacingDiffusions.Stochastic.ScalarStartLaw
