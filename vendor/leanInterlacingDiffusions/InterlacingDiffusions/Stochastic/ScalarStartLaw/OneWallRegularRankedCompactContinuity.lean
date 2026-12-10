module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRankedCompactAction

/-! Positive-time right continuity of the actual ranked regular block test. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory CompactlySupported
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (u v : I) (huv : u.val < v.val) (q₀ : I)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤))

variable {nx ny m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny)
  {K : Set (Fin m → ℝ)} (hKI : K ⊆ scalarInteriorProduct I m)

private theorem tendsto_right_of_continuousOn_source_slice {S : Set ((Fin nx ⊕ Fin ny) → ℝ)}
    (Q : ℝ → ((Fin nx ⊕ Fin ny) → ℝ) → ℝ) {w : (Fin nx ⊕ Fin ny) → ℝ}
    (hQ : ContinuousOn (uncurry Q) (Ioi (0 : ℝ) ×ˢ S)) (hw : w ∈ S)
    {t : ℝ} (ht : 0 < t) : Tendsto (fun s => Q s w) (𝓝[>] t) (𝓝 (Q t w)) := by
  have hBase := (hQ (t,w) ⟨ht,hw⟩).tendsto
  have hSlice : Tendsto (fun s : ℝ => (s,w)) (𝓝[>] t) (𝓝[Ioi (0 : ℝ) ×ˢ S] (t,w)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ⟨ht.trans hs,hw⟩
  exact hBase.comp hSlice

include R D in
private theorem exists_oneWallChart_contains_start (w : Fin nx → ℝ)
    (hw : ∀ i, w i ∈ insert wall I) : ∃ n, ∀ i, w i ∈ Icc (W.lower n) (W.upper n) := by
  have hStage (i : Fin nx) : ∃ n, w i ∈ Icc (W.lower n) (W.upper n) := by
    rcases mem_insert_iff.mp (hw i) with he | hi
    · have hGap := W.wall_gap 0
      refine ⟨0,?_⟩
      by_cases h : isLower = true
      · simp only [ScalarOneWallExhaustion.lower,ScalarOneWallExhaustion.upper,ite_eq_left h,he]
        exact ⟨le_rfl,(by simpa only [ite_eq_left h] using hGap : wall < W.cutoff 0).le⟩
      · simp only [ScalarOneWallExhaustion.lower,ScalarOneWallExhaustion.upper,ite_eq_right h,he]
        exact ⟨(by simpa only [ite_eq_right h] using hGap : W.cutoff 0 < wall).le,le_rfl⟩
    · obtain ⟨n,hn⟩ := W.covers (w i) hi
      have hSide := W.strict_side_of_mem R.ordConnected D.endpoint_outside hi
      refine ⟨n,?_⟩
      by_cases h : isLower = true
      · simp only [ScalarOneWallExhaustion.lower,ScalarOneWallExhaustion.upper,ite_eq_left h]
        exact ⟨(by simpa only [ite_eq_left h] using hSide : wall < w i).le,
          (by simpa only [ite_eq_left h] using hn : w i < W.cutoff n).le⟩
      · simp only [ScalarOneWallExhaustion.lower,ScalarOneWallExhaustion.upper,ite_eq_right h]
        exact ⟨(by simpa only [ite_eq_right h] using hn : W.cutoff n < w i).le,
          (by simpa only [ite_eq_right h] using hSide : w i < wall).le⟩
  choose n hn using hStage
  exact ⟨Finset.univ.sup n,fun i => W.chart_mono (Finset.le_sup (Finset.mem_univ i)) (hn i)⟩

include hKI q₀ huv hEnd in
/-- Right continuity at positive remaining time for any actual live state,
including a starting point on the reflecting wall. -/
theorem tendsto_actualRankedRegularBlockTest_right_pos
    (hK : IsCompact K) (f : (Fin m → ℝ) → ℝ) (hf : Continuous f)
    (w : (Fin nx ⊕ Fin ny) → ℝ) (hX : ∀ i, w (.inl i) ∈ insert wall I)
    (hY : ∀ j, w (.inr j) ∈ I) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s => F.actualRankedRegularBlockTest G R D hNull hc hk L hb hρ hNoise u v r
      (K := K) f s w) (𝓝[>] t)
      (𝓝 (F.actualRankedRegularBlockTest G R D hNull hc hk L hb hρ hNoise u v r (K := K) f t w)) := by
  obtain ⟨n,hn⟩ := exists_oneWallChart_contains_start (W := W) R D (fun i => w (.inl i)) hX
  let S := univ.pi (Sum.elim
    (fun _ : Fin nx => Icc (W.lower n) (W.upper n)) (fun _ : Fin ny => I))
  have hw : w ∈ S := by
    apply mem_univ_pi.mpr
    intro i
    cases i with
    | inl i => exact hn i
    | inr j => exact hY j
  have hCont := F.continuousOn_actualRankedRegularBlockTest_of_chart G R D hNull hc hk L hb hρ hNoise
    u v huv q₀ hEnd r hKI hK f hf n
  let Q (s : ℝ) (z : (Fin nx ⊕ Fin ny) → ℝ) :=
    F.actualRankedRegularBlockTest G R D hNull hc hk L hb hρ hNoise u v r (K := K) f s z
  change ContinuousOn (uncurry Q) (Ioi (0 : ℝ) ×ˢ S) at hCont
  change Tendsto (fun s => Q s w) (𝓝[>] t) (𝓝 (Q t w))
  exact tendsto_right_of_continuousOn_source_slice Q hCont hw ht

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
