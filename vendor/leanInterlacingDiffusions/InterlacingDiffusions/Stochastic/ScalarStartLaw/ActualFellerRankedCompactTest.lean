module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerIntegratedBlockTest
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactLifetimeBlockInitialTrace
public import InterlacingDiffusions.Kernel.RankedTerminalMeasure
import Mathlib.Tactic

/-! The compact terminal parameterization of the existing actual integrated
Feller block test. Its initial trace and positive-time continuity use the
same literal density and the same chamber reference measure. -/

@[expose] public section
noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped CompactlySupported ENNReal NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The compact terminal parameter retains the weak ordered reference
measure, pulled back from the full ambient merged ranks. -/
def rankedCompactTerminalMeasure {m : ℕ} (K : Set (Fin m → ℝ)) : Measure K :=
  ((Measure.pi (fun _ : Fin m => (volume : Measure ℝ))).restrict
    (weakChamber m)).comap Subtype.val

theorem rankedCompactTerminalMeasure_isFinite {m : ℕ} {K : Set (Fin m → ℝ)}
    (hK : IsCompact K) : IsFiniteMeasure (rankedCompactTerminalMeasure K) := by
  constructor
  rw [rankedCompactTerminalMeasure, comap_subtype_coe_apply hK.measurableSet,
    Set.image_univ, Subtype.range_coe]
  exact (Measure.restrict_le_self (μ := Measure.pi fun _ : Fin m => (volume : Measure ℝ))
    (s := weakChamber m) K).trans_lt hK.measure_lt_top

/-- A compact terminal coordinate in the actual physical interior. -/
def rankedCompactTerminalCoord {m : ℕ} {I : Set ℝ} {K : Set (Fin m → ℝ)}
    (hKI : K ⊆ scalarInteriorProduct I m) (z : K) (i : Fin m) : I :=
  ⟨z.val i, hKI z.property i⟩

theorem rankedCompactTerminalCoord_continuous {m : ℕ} {I : Set ℝ} {K : Set (Fin m → ℝ)}
    (hKI : K ⊆ scalarInteriorProduct I m) (i : Fin m) :
    Continuous (fun z : K => rankedCompactTerminalCoord hKI z i) :=
  ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k

/-- Literal instantiation of `actualFellerBlockTest` in the merged ranks
with the fixed compact terminal parameter. -/
def actualRankedCompactFellerBlockTest {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {K : Set (Fin m → ℝ)}
    (hKI : K ⊆ scalarInteriorProduct I m) (f : (Fin m → ℝ) → ℝ)
    (θ s : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) : ℝ :=
  actualFellerBlockTest F G R hNull hc hk (rankedCompactTerminalMeasure K)
    (fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j))
    (fun z i => rankedCompactTerminalCoord hKI z (r.symm (.inl i)))
    (fun z j => rankedCompactTerminalCoord hKI z (r.symm (.inr j)))
    (fun z => f z.val) θ s w

/-- The optional-stopping test and the forward-time compact action have
the same literal remaining-time argument. -/
theorem actualRankedCompactFellerBlockTest_remainingTime {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {K : Set (Fin m → ℝ)}
    (hKI : K ⊆ scalarInteriorProduct I m) (f : (Fin m → ℝ) → ℝ)
    (θ s : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) :
    actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f θ s w =
      actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f (θ-s) 0 w := by
  simp only [actualRankedCompactFellerBlockTest, actualFellerBlockTest, sub_zero]

/-- Exact restriction identity for the implemented compact test. A compact
support in the parameter set recovers the full weak chamber integral. -/
theorem actualRankedCompactFellerBlockTest_eq_ranked_integral {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {K : Set (Fin m → ℝ)}
    (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
    (f : (Fin m → ℝ) → ℝ) (hfK : tsupport f ⊆ K)
    (θ s : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) :
    let S := fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
    actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f θ s w =
      ∫ z in weakChamber m, f z * diffusionBlockDensity S (p (θ-s).toNNReal)
        (F.absorbedRealCDF (θ-s).toNNReal) (phat (θ-s).toNNReal) mhat
        (fun i => w (.inl i)) (fun i => z (r.symm (.inl i)))
        (fun j => w (.inr j)) (fun j => z (r.symm (.inr j)))
        ∂Measure.pi (fun _ : Fin m => (volume : Measure ℝ)) := by
  let μ := (Measure.pi (fun _ : Fin m => (volume : Measure ℝ))).restrict (weakChamber m)
  let S := fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
  let g (z : Fin m → ℝ) := f z * diffusionBlockDensity S (p (θ-s).toNNReal)
    (F.absorbedRealCDF (θ-s).toNNReal) (phat (θ-s).toNNReal) mhat
    (fun i => w (.inl i)) (fun i => z (r.symm (.inl i)))
    (fun j => w (.inr j)) (fun j => z (r.symm (.inr j)))
  change (∫ z : K, g z.val ∂μ.comap Subtype.val) = ∫ z, g z ∂μ
  rw [integral_subtype_comap hK.measurableSet]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hf0 : f z = 0 := Function.notMem_support.mp
    (fun h => hz (hfK (subset_tsupport f h)))
  simp [g,hf0]

/-- Initial trace on the strict healthy merged ranks, with physical
terminal support extending by zero outside the compact parameter. -/
theorem tendsto_actualRankedCompactFellerBlockTest_initial {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {K : Set (Fin m → ℝ)}
    (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
    (f : C_c((Fin m → ℝ), ℝ)) (hfK : tsupport f ⊆ K)
    (w : (Fin nx ⊕ Fin ny) → ℝ) (hw : ∀ i, w i ∈ I)
    (hStrict : StrictMono (w ∘ r)) :
    Tendsto (fun t : ℝ => actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f t 0 w)
      (𝓝[>] (0 : ℝ)) (𝓝 (f (w ∘ r))) := by
  let X (i : Fin nx) : I := ⟨w (.inl i), hw (.inl i)⟩
  let Y (i : Fin ny) : I := ⟨w (.inr i), hw (.inr i)⟩
  have hwE : Sum.elim (fun i => (X i).val) (fun j => (Y j).val) = w := by
    funext i
    cases i <;> rfl
  have h₀ : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0)) := by
    simpa only [Real.toNNReal_zero] using
      (continuous_real_toNNReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t.toNNReal := by
    filter_upwards [show Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) from self_mem_nhdsWithin] with t ht
    exact Real.toNNReal_pos.mpr ht
  have h := tendsto_actualLifetimeBlock_initial_trace_compact_test_of_tendsto
    F G R hNull hc hk h₀ hPos r X Y (fun _ => X) (fun _ => Y)
    (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds)
    (hwE.symm ▸ hStrict) f f.continuous f.hasCompactSupport (hfK.trans hKI)
  rw [hwE] at h
  apply h.congr'
  exact Eventually.of_forall fun t => by
    simpa only [sub_zero] using
      (actualRankedCompactFellerBlockTest_eq_ranked_integral F G R hNull hc hk r hK hKI f hfK t 0 w).symm

/-- Right continuity at fixed positive remaining time. This uses the
literal backward test at terminal horizon zero and reversed test time. -/
theorem tendsto_actualRankedCompactFellerBlockTest_right_pos {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {K : Set (Fin m → ℝ)}
    (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
    (f : C_c((Fin m → ℝ), ℝ))
    (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (w : (Fin nx ⊕ Fin ny) → ℝ) (hw : ∀ i, w i ∈ I) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun u => actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f u 0 w)
      (𝓝[>] t) (𝓝 (actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f t 0 w)) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : IsFiniteMeasure (rankedCompactTerminalMeasure K) := rankedCompactTerminalMeasure_isFinite hK
  let S := fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
  let D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ) := fun _ => Ioi 0 ×ˢ I
  have hU : IsOpen (C12IntegratedBlock.domain D 0) :=
    C12IntegratedBlock.isOpen_domain _ (fun _ => isOpen_Ioi.prod R.isOpen) _
  have hMem : (-t,w) ∈ C12IntegratedBlock.domain D 0 := by
    have ht' : 0 < (0 : ℝ) - (-t) := by simpa only [zero_sub, neg_neg] using ht
    exact ⟨ht', fun i => ⟨ht',hw i⟩⟩
  have hcTest := continuousOn_actualFellerBlockTest F G R hNull hc hk
    (rankedCompactTerminalMeasure K) S
    (fun z i => rankedCompactTerminalCoord hKI z (r.symm (.inl i)))
    (fun z j => rankedCompactTerminalCoord hKI z (r.symm (.inr j)))
    (fun _ => rankedCompactTerminalCoord_continuous hKI _)
    (fun _ => rankedCompactTerminalCoord_continuous hKI _)
    hv hLower hUpper (fun z => f z.val) (f.continuous.comp continuous_subtype_val) 0
  have hMap : Continuous (fun u : ℝ => (-u,w)) := continuous_id.neg.prodMk continuous_const
  have hBase := (hcTest.continuousAt (hU.mem_nhds hMem)).tendsto
  have hPair := (hMap.continuousAt (x := t)).tendsto
  have h := (hBase.comp hPair).mono_left (nhdsWithin_le_nhds (s := Ioi t))
  simpa only [actualRankedCompactFellerBlockTest, actualFellerBlockTest,
    Function.comp_def, Function.uncurry, zero_sub, neg_neg, sub_zero, S] using h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
