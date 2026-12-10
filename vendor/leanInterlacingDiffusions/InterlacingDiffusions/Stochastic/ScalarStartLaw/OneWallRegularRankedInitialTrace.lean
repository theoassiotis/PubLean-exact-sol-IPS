module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSmallTimeTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRankedCompactBound

/-! Strict initial trace for the precise ranked compact action used in
the regular one-wall stopped argument. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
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
  (U : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤))

include U q₀ huv hEnd in
/-- The actual compact action converges at zero remaining time jointly
with the start, at every strictly interlacing interior limit. -/
theorem tendsto_actualRankedRegularBlockTest_initial_of_tendsto
    {T : Type*} {S : Filter T} {τ : T → ℝ} (hτ : Tendsto τ S (𝓝 0))
    (hPos : ∀ᶠ t in S, 0 < τ t)
    {nx ny m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny)
    {K : Set (Fin m → ℝ)} (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
    (f : (Fin m → ℝ) → ℝ) (hf : Continuous f) (hfC : HasCompactSupport f) (hfK : tsupport f ⊆ K)
    {w : (Fin nx ⊕ Fin ny) → ℝ} (hw : ∀ i, w i ∈ I) (hStrict : StrictMono (w ∘ r))
    {Z : T → (Fin nx ⊕ Fin ny) → ℝ} (hZ : Tendsto Z S (𝓝 w)) :
    Tendsto (fun t => F.actualRankedRegularBlockTest G R D hNull hc hk L hb hρ hNoise
      u v r (K := K) f (τ t) (Z t)) S (𝓝 (f (w ∘ r))) := by
  classical
  let X (i : Fin nx) : I := ⟨w (.inl i),hw (.inl i)⟩
  let Y (j : Fin ny) : I := ⟨w (.inr j),hw (.inr j)⟩
  let ξ (t : T) (i : Fin nx) : I := if h : Z t (.inl i) ∈ I then ⟨_,h⟩ else X i
  let η (t : T) (j : Fin ny) : I := if h : Z t (.inr j) ∈ I then ⟨_,h⟩ else Y j
  have hT (i : Fin nx ⊕ Fin ny) : Tendsto (fun t => Z t i) S (𝓝 (w i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hZ
  have hI (i : Fin nx ⊕ Fin ny) : ∀ᶠ t in S, Z t i ∈ I :=
    (hT i).eventually (R.isOpen.mem_nhds (hw i))
  have hξ (i : Fin nx) : Tendsto (fun t => ξ t i) S (𝓝 (X i)) :=
    tendsto_subtype_rng.mpr ((hT (.inl i)).congr' ((hI (.inl i)).mono fun t ht => by
      simp only [ξ,dite_eq_left ht]))
  have hη (j : Fin ny) : Tendsto (fun t => η t j) S (𝓝 (Y j)) :=
    tendsto_subtype_rng.mpr ((hT (.inr j)).congr' ((hI (.inr j)).mono fun t ht => by
      simp only [η,dite_eq_left ht]))
  have ht₀ : Tendsto (fun t => (τ t).toNNReal) S (𝓝 0) := by
    simpa only [Real.toNNReal_zero,Function.comp_def] using
      continuous_real_toNNReal.continuousAt.tendsto.comp hτ
  have hPositive := hPos.mono fun t ht => Real.toNNReal_pos.mpr ht
  have hw' : Sum.elim (fun i => (X i).val) (fun j => (Y j).val) = w := by
    funext i
    cases i <;> rfl
  have h := F.tendsto_actualOneWallBlock_initial_trace_compact_test_of_tendsto
    U G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd ht₀ hPositive r X Y ξ η hξ hη
    (hw'.symm ▸ hStrict) f hf hfC (hfK.trans hKI)
  rw [hw'] at h
  apply h.congr'
  filter_upwards [eventually_all.mpr hI] with t ht
  have hXt : (fun i => (ξ t i).val) = fun i => Z t (.inl i) := by
    funext i
    exact congrArg Subtype.val (dite_eq_left (ht (.inl i)))
  have hYt : (fun j => (η t j).val) = fun j => Z t (.inr j) := by
    funext j
    exact congrArg Subtype.val (dite_eq_left (ht (.inr j)))
  rw [hXt,hYt]
  exact (F.actualRankedRegularBlockTest_eq_ranked_integral G R D hNull hc hk L hb hρ hNoise
    u v r hK f hfK (τ t) (Z t)).symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
