module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSmallTimeTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularIntegratedProductBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRankedTerminalProduct

/-! The literal compact terminal action in merged ranks and its joint
strict initial trace for the two reflecting walls. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option quotPrecheck false

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u)

local notation "I" => Ioo l u
local notation "p" => F.reflectedLebesgueDensity hlu hNull Lb hb R
local notation "cdf" => F.reflectedClosedRealCDF hlu
local notation "kpos" => (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))
local notation "phat" => actualLifetimeRegularDensity G (dualInteriorRegular (E := E)) hNull hc kpos
local notation "phatReal" =>
  actualLifetimeRegularDensityReal G (dualInteriorRegular (E := E)) hNull hc kpos
local notation "mhat" => scalarScaleDensity a b ((l+u)/2) 1

variable {nx ny m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny)
  {K : Set (Fin m → ℝ)}

local notation "rank" => (fun i j =>
  flowRankShift (fun z => (r.symm z).val) (.inl i) (.inr j))

/-- The exact two-wall block test with a compact carrier in merged
terminal ranks, expressed using the same product test as the Itô formula. -/
def actualTwoRegularRankedBlockTest (f : (Fin m → ℝ) → ℝ)
    (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) : ℝ :=
  F.actualTwoRegularProductBlockTest hlu hNull Lb hb R G hc
    (rankedProductTerminalMeasure r K) rank
    (fun z => f ((rankedProductTerminalEquiv r).symm z)) t w

/-- Transporting the compact terminal measure preserves the literal
determinant, with no rank sign from reordering both row and column labels. -/
theorem actualTwoRegularRankedBlockTest_eq_compact_integral (hK : IsCompact K)
    (f : (Fin m → ℝ) → ℝ) (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) :
    F.actualTwoRegularRankedBlockTest hlu hNull Lb hb R G hc r (K := K) f t w =
      ∫ z : K, f z.val * diffusionBlockDensity rank (p t.toNNReal) (cdf t.toNNReal)
        (phat t.toNNReal) mhat (fun i => w (.inl i)) (fun i => z.val (r.symm (.inl i)))
        (fun j => w (.inr j)) (fun j => z.val (r.symm (.inr j)))
          ∂rankedCompactTerminalMeasure K := by
  exact productBlockTest_rankedProductTerminalMeasure r hK rank
    (fun s : ℝ => p s.toNNReal) (fun s : ℝ => cdf s.toNNReal) phatReal mhat f t w

/-- The compact carrier may be removed for a test supported in that
carrier, giving the integral over the full weak chamber. -/
theorem actualTwoRegularRankedBlockTest_eq_ranked_integral (hK : IsCompact K)
    (f : (Fin m → ℝ) → ℝ) (hfK : tsupport f ⊆ K)
    (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) :
    F.actualTwoRegularRankedBlockTest hlu hNull Lb hb R G hc r (K := K) f t w =
      ∫ z in weakChamber m, f z * diffusionBlockDensity rank (p t.toNNReal)
        (cdf t.toNNReal) (phat t.toNNReal) mhat
        (fun i => w (.inl i)) (fun i => z (r.symm (.inl i)))
        (fun j => w (.inr j)) (fun j => z (r.symm (.inr j)))
        ∂Measure.pi (fun _ : Fin m => (volume : Measure ℝ)) := by
  rw [F.actualTwoRegularRankedBlockTest_eq_compact_integral hlu hNull Lb hb R G hc r hK]
  let μ := (Measure.pi (fun _ : Fin m => (volume : Measure ℝ))).restrict (weakChamber m)
  let g (z : Fin m → ℝ) := f z * diffusionBlockDensity rank (p t.toNNReal)
    (cdf t.toNNReal) (phat t.toNNReal) mhat
    (fun i => w (.inl i)) (fun i => z (r.symm (.inl i)))
    (fun j => w (.inr j)) (fun j => z (r.symm (.inr j)))
  change (∫ z : K, g z.val ∂μ.comap Subtype.val) = ∫ z, g z ∂μ
  rw [integral_subtype_comap hK.measurableSet]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hf0 : f z = 0 := Function.notMem_support.mp
    (fun h => hz (hfK (subset_tsupport f h)))
  simp [g,hf0]

variable {c₀ : ℝ} {D₀ : ScalarInteriorExhaustion (Ioo l u) c₀}
  (U : LifetimeScalarKernelFamily a b D₀ hB ℱ hBa hind)

include U in
/-- The actual ranked compact action converges jointly at zero remaining
time and an interior strictly ordered start. -/
theorem tendsto_actualTwoRegularRankedBlockTest_initial_of_tendsto
    {T : Type*} {S : Filter T} {τ : T → ℝ} (hτ : Tendsto τ S (𝓝 0))
    (hPos : ∀ᶠ t in S, 0 < τ t)
    (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
    (f : (Fin m → ℝ) → ℝ) (hf : Continuous f) (hfC : HasCompactSupport f) (hfK : tsupport f ⊆ K)
    {w : (Fin nx ⊕ Fin ny) → ℝ} (hw : ∀ i, w i ∈ I) (hStrict : StrictMono (w ∘ r))
    {Z : T → (Fin nx ⊕ Fin ny) → ℝ} (hZ : Tendsto Z S (𝓝 w)) :
    Tendsto (fun t => F.actualTwoRegularRankedBlockTest hlu hNull Lb hb R G hc r
      (K := K) f (τ t) (Z t)) S (𝓝 (f (w ∘ r))) := by
  classical
  let X (i : Fin nx) : I := ⟨w (.inl i),hw (.inl i)⟩
  let Y (j : Fin ny) : I := ⟨w (.inr j),hw (.inr j)⟩
  let ξ (t : T) (i : Fin nx) : I := if h : Z t (.inl i) ∈ I then ⟨_,h⟩ else X i
  let η (t : T) (j : Fin ny) : I := if h : Z t (.inr j) ∈ I then ⟨_,h⟩ else Y j
  have hT (i : Fin nx ⊕ Fin ny) : Tendsto (fun t => Z t i) S (𝓝 (w i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hZ
  have hI (i : Fin nx ⊕ Fin ny) : ∀ᶠ t in S, Z t i ∈ I :=
    (hT i).eventually (isOpen_Ioo.mem_nhds (hw i))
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
  have h := F.tendsto_twoRegularBlock_initial_trace_compact_test_of_tendsto
    hlu hNull Lb hb R U G hc kpos ht₀ hPositive r X Y ξ η hξ hη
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
  exact (F.actualTwoRegularRankedBlockTest_eq_ranked_integral hlu hNull Lb hb R G hc
    r hK f hfK (τ t) (Z t)).symm

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
