module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSmallTimeRankedAction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointClosedBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBorelBlockKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockScaleAnchor
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerRankedCompactBound

/-! The two-wall ranked compact action as a test of the actual live kernel. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option quotPrecheck false

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory CompactlySupported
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
local notation "mhat" => scalarScaleDensity a b ((l+u)/2) 1

/-- The existing compact actual test is the integral of the literal
pair-variable density against the merged-rank test. -/
theorem actualTwoRegularRankedBlockTest_eq_pair_integral {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {K : Set (Fin m → ℝ)}
    (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
    (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ)))
    (hWeak : ∀ z, z ∈ weakChamber m ↔ rankedTerminalPairEquiv r z ∈ weak)
    (hY : ∀ w ∈ weak, Monotone w.2)
    (f : (Fin m → ℝ) → ℝ) (hfK : tsupport f ⊆ K)
    (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) :
    let S := fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
    F.actualTwoRegularRankedBlockTest hlu hNull Lb hb R G hc r (K := K) f t w =
      ∫ z, diffusionBlockDensity S (p t.toNNReal) (cdf t.toNNReal)
        (phat t.toNNReal) mhat (fun i => w (.inl i)) z.1 (fun j => w (.inr j)) z.2 *
        f ((rankedTerminalPairEquiv r).symm z) ∂terminalInterlacingVolume weak I := by
  rw [F.actualTwoRegularRankedBlockTest_eq_ranked_integral hlu hNull Lb hb R G hc r hK f hfK]
  let e := rankedTerminalPairEquiv r
  let μ := Measure.pi (fun _ : Fin m => (volume : Measure ℝ))
  let S := fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
  let d (z : (Fin nx → ℝ) × (Fin ny → ℝ)) :=
    diffusionBlockDensity S (p t.toNNReal) (cdf t.toNNReal)
      (phat t.toNNReal) mhat (fun i => w (.inl i)) z.1 (fun j => w (.inr j)) z.2
  let g (z : Fin m → ℝ) := f z * d (e z)
  have hEq : (fun z => f z * diffusionBlockDensity S (p t.toNNReal)
      (cdf t.toNNReal) (phat t.toNNReal) mhat
      (fun i => w (.inl i)) (fun i => z (r.symm (.inl i)))
      (fun j => w (.inr j)) (fun j => z (r.symm (.inr j)))) = g := by
    funext z
    dsimp only [g, d]
    rw [show (e z).1 = fun i => z (r.symm (.inl i)) by
      funext i
      exact rankedTerminalPairEquiv_fst_apply r z i,
      show (e z).2 = fun i => z (r.symm (.inr i)) by
        funext i
        exact rankedTerminalPairEquiv_snd_apply r z i]
  rw [hEq]
  change (∫ z, g z ∂μ.restrict (weakChamber m)) =
    ∫ z, d z * f (e.symm z) ∂terminalInterlacingVolume weak I
  let ν := μ.restrict (weakChamber m ∩ scalarInteriorProduct I m)
  have hZero {z : Fin m → ℝ} (hz : z ∉ scalarInteriorProduct I m) : g z = 0 := by
    have hf0 : f z = 0 := Function.notMem_support.mp
      (fun hf => hz (hKI (hfK (subset_tsupport f hf))))
    simp only [g,hf0,zero_mul]
  calc
    _ = ∫ z in scalarInteriorProduct I m, g z ∂μ.restrict (weakChamber m) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ => hZero).symm
    _ = ∫ z in weakChamber m ∩ scalarInteriorProduct I m, g z ∂μ := by
      rw [Measure.restrict_restrict (measurableSet_scalarInteriorProduct R.isOpen.measurableSet m),
        inter_comm]
    _ = ∫ z, d (e z) * f (e.symm (e z)) ∂ν := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      simp [g,mul_comm]
    _ = ∫ z, d z * f (e.symm z) ∂ν.map e :=
      (integral_map_equiv (μ := ν) e (fun z => d z * f (e.symm z))).symm
    _ = _ := by
      rw [show ν.map e = terminalInterlacingVolume weak I from
        map_rankedTerminalPairEquiv_restrict_terminalVolume r I weak hWeak hY]


/-- On the unequal live carrier, the signed ranked test integrates exactly
against the positive-time transition row. -/
theorem actualTwoRegularRankedBlockTest_eq_unequalKernel_integral {n : ℕ}
    {K : Set (Fin (2*n+1) → ℝ)} (hK : IsCompact K)
    (hKI : K ⊆ scalarInteriorProduct I (2*n+1))
    (f : C_c((Fin (2*n+1) → ℝ), ℝ)) (hfK : tsupport f ⊆ K)
    {t : ℝ} (ht : 0 < t) (z : twoRegularUnequalBlockLiveSet l u n) :
    let r := unequalFlowRankEquiv n
    let T : ScalarPositiveTime := ⟨t.toNNReal,Real.toNNReal_pos.mpr ht⟩
    F.actualTwoRegularRankedBlockTest hlu hNull Lb hb R G hc r (K := K) f t
      (Sum.elim z.val.1 z.val.2) =
      ∫ w, rankedLiveCompactFunction r f w
        ∂F.actualTwoRegularUnequalBlockKernel hlu hNull Lb hb R G hc T z := by
  intro r T
  have hQ := F.actualTwoRegularRankedBlockTest_eq_pair_integral hlu hNull Lb hb R G hc
    r hK hKI _ mem_weakChamber_iff_rankedTerminalUnequal
    (fun _ hz => monotone_unequalInterlaces_Y hz) f hfK t (Sum.elim z.val.1 z.val.2)
  have hK := F.integral_rankedLiveCompactFunction_actualTwoRegularUnequalBlockKernel
    hlu hNull Lb hb R G hc T z r f
  rw [hK]
  simp only [BlockFormula.unequalDensity_eq_diffusionBlockDensity]
  rw [hQ]
  have hTerm := interlacingLiveSet_measurableSet (isClosed_unequalInterlacing n)
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hInterior : ∀ᵐ w ∂terminalInterlacingVolume {z | unequalInterlaces z.1 z.2} I,
      w ∈ interlacingLiveSet {z | unequalInterlaces z.1 z.2} I I := ae_restrict_mem hTerm
  apply integral_congr_ae
  filter_upwards [hInterior] with w hw
  simp only [r,T,unequalFlowRankEquiv_symm_val,unequalFlowRankShift_upperRight,
    Sum.elim_inl,Sum.elim_inr]
  rw [E.diffusionBlockDensity_change_scale_anchor
    (Ioo_subset_Icc_self (show (l+u)/2 ∈ I by constructor <;> linarith))
    (Ioo_subset_Icc_self hc) _ _ _ _ _ _ _ _
    (fun i => Ioo_subset_Icc_self (z.property.2.2.2 i))
    (fun i => Ioo_subset_Icc_self (hw.2.2.2 i))]

/-- Subprobability of the actual live row gives a uniform time-and-start
bound by the supremum norm of the compact test. -/
theorem norm_actualTwoRegularRankedBlockTest_le {n : ℕ}
    {K : Set (Fin (2*n+1) → ℝ)} (hK : IsCompact K)
    (hKI : K ⊆ scalarInteriorProduct I (2*n+1))
    (f : C_c((Fin (2*n+1) → ℝ), ℝ)) (hfK : tsupport f ⊆ K)
    {t : ℝ} (ht : 0 < t) (z : twoRegularUnequalBlockLiveSet l u n) :
    ‖F.actualTwoRegularRankedBlockTest hlu hNull Lb hb R G hc
      (unequalFlowRankEquiv n) (K := K) f t (Sum.elim z.val.1 z.val.2)‖ ≤
      ‖f.toBoundedContinuousFunction‖ := by
  rw [F.actualTwoRegularRankedBlockTest_eq_unequalKernel_integral hlu hNull Lb hb R G hc
    hK hKI f hfK ht z]
  let T : ScalarPositiveTime := ⟨t.toNNReal,Real.toNNReal_pos.mpr ht⟩
  let _ : IsFiniteKernel (F.actualTwoRegularUnequalBlockKernel (n := n) hlu hNull Lb hb R G hc T) :=
    F.actualTwoRegularUnequalBlockKernel_isFinite hlu hNull Lb hb R G hc T
  exact norm_integral_subprobability_le
    (F.actualTwoRegularUnequalBlockKernel hlu hNull Lb hb R G hc T z)
    (F.actualTwoRegularUnequalBlockKernel_apply_univ_le_one hlu hNull Lb hb R G hc T z)
    (norm_nonneg f.toBoundedContinuousFunction) (fun w => by
      simpa only [rankedLiveCompactFunction_apply, CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply] using
        f.toBoundedContinuousFunction.norm_coe_le_norm
          (Sum.elim w.val.1 w.val.2 ∘ unequalFlowRankEquiv n))

/-- For any physical starting pair, compact ranked terminal tests are
continuous at each positive remaining time. -/
theorem actualTwoRegularRankedBlockTest_continuousAt_time {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {K : Set (Fin m → ℝ)}
    (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
    (f : (Fin m → ℝ) → ℝ) (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (z : (Fin nx ⊕ Fin ny) → ℝ)
    (hX : ∀ i, z (.inl i) ∈ Icc l u) (hY : ∀ j, z (.inr j) ∈ I) :
    ContinuousAt (fun v : ℝ => F.actualTwoRegularRankedBlockTest hlu hNull Lb hb R G hc
      r (K := K) f v z) t := by
  obtain ⟨H,hH,hHI,hμ⟩ := exists_rankedProductTerminalBox r hK hKI
  unfold actualTwoRegularRankedBlockTest
  exact F.actualTwoRegularProductBlockTest_continuousAt_time hlu hNull Lb hb R G hc
    hH hHI hH hHI (rankedProductTerminalMeasure r K) hμ
    (fun i j => flowRankShift (fun a => (r.symm a).val) (.inl i) (.inr j))
    (fun a => f ((rankedProductTerminalEquiv r).symm a))
    (hf.comp (continuous_rankedProductTerminalEquiv_symm r)) ht z hX hY

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
