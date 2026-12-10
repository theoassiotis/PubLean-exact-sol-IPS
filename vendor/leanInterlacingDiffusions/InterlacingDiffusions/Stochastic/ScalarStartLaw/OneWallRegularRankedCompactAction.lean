module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularIntegratedBlockJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRankedTerminalProduct
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBlockCutoffEstimate
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBlockExtension

/-! The same compact terminal action in elapsed and remaining time, with
actual positive-time continuity at half-closed starting states. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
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

local notation "p" => fun (t x y : ℝ) =>
  F.averagedDensity G hNull R D L hb hρ hNoise hc hk t.toNNReal u v x y

local notation "cdf" => fun (t x y : ℝ) => F.absorbedRealCDF t.toNNReal x y
local notation "phat" => actualLifetimeRegularDensityReal G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "mhat" => scalarScaleDensity a b c k

local notation "rank" => (fun i j =>
  flowRankShift (fun l => (r.symm l).val) (.inl i) (.inr j))

/-- The literal positive-remaining-time block test in the source ranks. -/
def actualRankedRegularBlockTest (f : (Fin m → ℝ) → ℝ)
    (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) : ℝ :=
  ∫ z : K, f z.val * C12Block.test rank p cdf phat mhat
    (fun i => z.val (r.symm (.inl i))) (fun j => z.val (r.symm (.inr j))) t w
      ∂rankedCompactTerminalMeasure K

/-- The ranked test is the very same product-indexed elapsed-time test
used for the cutoff limits. -/
theorem actualRankedRegularBlockTest_eq_product (hK : IsCompact K)
    (f : (Fin m → ℝ) → ℝ) (θ : ℝ) (s : ℝ≥0) (w : (Fin nx ⊕ Fin ny) → ℝ) :
    F.actualRankedRegularBlockTest G R D hNull hc hk L hb hρ hNoise u v r
      (K := K) f (θ-s) w =
    F.actualProductBlockTest G R D hNull hc hk L hb hρ hNoise u v
      (rankedProductTerminalMeasure r K) rank
      (fun z => f ((rankedProductTerminalEquiv r).symm z)) θ s w := by
  exact (productBlockTest_rankedProductTerminalMeasure r hK rank p cdf phat mhat f (θ-s) w).symm

include hKI q₀ huv hEnd in
/-- Positive-time continuity on any half-closed primal chart and the open
dual state. A larger open reflected chart supplies the genuine row jets. -/
theorem continuousOn_actualRankedRegularBlockTest_of_chart
    (hK : IsCompact K) (f : (Fin m → ℝ) → ℝ) (hf : Continuous f) (n : ℕ) :
    ContinuousOn (uncurry (F.actualRankedRegularBlockTest G R D hNull hc hk L hb hρ hNoise
      u v r (K := K) f))
      (Ioi (0 : ℝ) ×ˢ univ.pi (Sum.elim (fun _ => Icc (W.lower n) (W.upper n))
        (fun _ => I))) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : IsFiniteMeasure (rankedCompactTerminalMeasure K) := rankedCompactTerminalMeasure_isFinite hK
  obtain ⟨n',_,hChart⟩ := exists_oneWallRegularExtendedInterval_contains_chart W n
  let fold := oneWallRegularArgument isLower wall
  let p₁ (t x y : ℝ) := p t (fold x) y
  let cdf₁ (t x y : ℝ) := cdf t (fold x) y
  let X (z : K) (i : Fin nx) := rankedCompactTerminalCoord hKI z (r.symm (.inl i))
  let Y (z : K) (i : Fin ny) := rankedCompactTerminalCoord hKI z (r.symm (.inr i))
  let Xr (z : K) (i : Fin nx) := (X z i).val
  let Yr (z : K) (i : Fin ny) := (Y z i).val
  let Dom : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ) :=
    Sum.elim (fun _ => Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval isLower wall (W.cutoff n'))
      (fun _ => Ioi (0 : ℝ) ×ˢ I)
  have hDom (i) : IsOpen (Dom i) := by
    cases i with
    | inl i => exact isOpen_Ioi.prod (by
        unfold oneWallRegularExtendedInterval
        split <;> exact isOpen_Ioo)
    | inr i => exact isOpen_Ioi.prod R.isOpen
  obtain ⟨J,_,_⟩ := F.exists_actualRegularBlock_joint_row_families G R D hNull hc hk L hb hρ hNoise
    q₀ hEnd u v huv n' rank X Y
    (fun i => rankedCompactTerminalCoord_continuous hKI _)
    (fun i => rankedCompactTerminalCoord_continuous hKI _)
  have hFamily := C12IntegratedBlock.continuousFamily_of_rows rank p₁ cdf₁ phat mhat Xr Yr Dom hDom
    (fun z i j => (J i j).jets z) 0 (fun i j => (J i j).value)
    (fun i j => (J i j).time) (fun i j => (J i j).space) (fun i j => (J i j).hessian)
  have hCont := C12IntegratedBlock.continuousOn_test_action (rankedCompactTerminalMeasure K)
    rank p₁ cdf₁ phat mhat Xr Yr Dom hDom (fun z i j => (J i j).jets z) 0 hFamily
    (fun z : K => f z.val) (hf.comp continuous_subtype_val)
  let g (q : ℝ × ((Fin nx ⊕ Fin ny) → ℝ)) := (-q.1,q.2)
  have hg : Continuous g := continuous_fst.neg.prodMk continuous_snd
  have hCont' := hCont.comp hg.continuousOn (s := Ioi (0 : ℝ) ×ˢ
    univ.pi (Sum.elim (fun _ : Fin nx => Icc (W.lower n) (W.upper n)) (fun _ : Fin ny => I))) (by
    intro q hq
    have hMem := mem_univ_pi.mp hq.2
    have htq : 0 < q.1 := hq.1
    refine ⟨by simpa only [g,mem_ofPred_eq,zero_sub,neg_neg] using htq,?_⟩
    intro i
    cases i with
    | inl i => exact ⟨by simpa only [g,zero_sub,neg_neg] using hq.1,hChart (hMem (.inl i))⟩
    | inr i => exact ⟨by simpa only [g,zero_sub,neg_neg] using hq.1,hMem (.inr i)⟩)
  apply hCont'.congr
  intro q hq
  have hMem := mem_univ_pi.mp hq.2
  change (∫ z : K, f z.val * C12Block.test rank p cdf phat mhat (Xr z) (Yr z) q.1 q.2
    ∂rankedCompactTerminalMeasure K) =
    ∫ z : K, f z.val * C12Block.test rank p₁ cdf₁ phat mhat (Xr z) (Yr z) (0-(-q.1)) q.2
      ∂rankedCompactTerminalMeasure K
  rw [zero_sub,neg_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun z => congrArg (fun y => f z.val * y)
    (regularBlock_test_fold_eq W R D rank p cdf phat mhat (Xr z) (Yr z) q.1 q.2
      (fun i => W.chart_subset_state n (hMem (.inl i))) (fun j => hMem (.inr j))).symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
