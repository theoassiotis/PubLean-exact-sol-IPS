module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactLampertiRankComparison

/-! Fixed-chart comparison on all Borel terminal events, with the literal
Lamperti readout on every surviving physical sample. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions.Analysis
open scoped NNReal ENNReal BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The fixed-chart likelihood comparison holds as a measure inequality
for the original physical collision-killed paths. -/
theorem compactLamperti_rank_killed_terminalMeasure_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hInd : iIndepFun (fun (j : Fin r) ω s => B j s ω) P)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c l u : ℝ} (hc : c ∈ I) (hlu : l ≤ u) (hseg : Icc l u ⊆ I)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (hβeq : ∀ z ∈ Icc l u, β (scalarLampertiPrimitive a c z) =
      scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) z)
    (x : Fin r → ℝ) (hx : ∀ i, x i ∈ Ioo l u) {Tcap T : ℝ≥0} (hT : 0 < T) (hTC : T < Tcap)
    (S : ∀ i, ScalarStoppedPrefixSDE P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2 * a z)) b l u (x i) Tcap)
    (D : ℝ≥0) (hD : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖(S i).noise t ω‖ ≤ (D : ℝ)) :
    let φ := scalarLampertiPrimitive a c
    let X (t : ℝ≥0) (ω : Ω) (i : Fin r) := (S i).path t ω
    let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := φ (x i) + B i t ω - B i 0 ω
    let Φ (z : Fin r → ℝ) (i : Fin r) := retractCoefficient φ l u hlu (z i)
    openSurvivalTerminalMeasure P Z (interiorStrictChamber (Ioo (φ l) (φ u)) r) T
      (fun ω => ∏ i, brownianReferenceLikelihood L M T (B i) ω) ≤
    (openSurvivalTerminalMeasure P X (interiorStrictChamber (Ioo l u) r) T (fun _ => 1)).map Φ := by
  let φ := scalarLampertiPrimitive a c
  let X (t : ℝ≥0) (ω : Ω) (i : Fin r) := (S i).path t ω
  let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := φ (x i) + B i t ω - B i 0 ω
  let Φ (z : Fin r → ℝ) (i : Fin r) := retractCoefficient φ l u hlu (z i)
  let U := interiorStrictChamber (Ioo (φ l) (φ u)) r
  let V := interiorStrictChamber (Ioo l u) r
  let W (ω : Ω) := ∏ i, brownianReferenceLikelihood L M T (B i) ω
  have hBm (i : Fin r) (t : ℝ≥0) : Measurable (B i t) := ((hBa i t).mono (ℱ.le t)).measurable
  have hZM (t : ℝ≥0) : AEMeasurable (Z t) P :=
    (Measurable.of_eval fun i => (measurable_const.add (hBm i t)).sub (hBm i 0)).aemeasurable
  have hZ : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) :=
    (ae_all_iff.mpr (fun i => (hB i).cont)).mono fun _ h =>
      continuous_pi fun i => (continuous_const.add (h i)).sub continuous_const
  have hXM (t : ℝ≥0) : AEMeasurable (X t) P := (Measurable.of_eval fun i =>
    (((S i).adapted t).mono (ℱ.le t)).measurable).aemeasurable
  have hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := ae_of_all _ fun ω =>
    continuous_pi fun i => (S i).continuous_path ω
  have hΦ : Continuous Φ := continuous_pi fun i =>
    (retractCoefficient_uniformContinuous hlu ((R.lampertiPrimitive_contDiffOn hc).continuousOn.mono hseg)).continuous.comp
      (continuous_apply i)
  have hWM : Measurable W := by
    apply Finset.univ.measurable_prod
    intro i _
    unfold brownianReferenceLikelihood
    fun_prop (disch := assumption)
  have hW (ω : Ω) : W ω ≤ 1 := by
    apply Finset.prod_le_one
    intro i _
    unfold brownianReferenceLikelihood
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
    have h₁ : 0 ≤ (M : ℝ) * |B i T ω - B i 0 ω| := by positivity
    have h₂ : 0 ≤ (L : ℝ) * (T : ℝ) := by positivity
    have h₃ : 0 ≤ (M : ℝ)^2 / 2 * (T : ℝ) := by positivity
    linarith only [h₁,h₂,h₃]
  let μ := openSurvivalTerminalMeasure P Z U T W
  let ν := openSurvivalTerminalMeasure P X V T (fun _ => 1)
  let : IsFiniteMeasure μ := isFiniteMeasure_openSurvivalTerminalMeasure P Z U T W hW
  let : IsFiniteMeasure ν := isFiniteMeasure_openSurvivalTerminalMeasure P X V T _ (fun _ => le_rfl)
  change μ ≤ ν.map Φ
  apply Measure.le_iff.mpr
  intro E hE
  simpa only [add_zero] using measure_le_add_of_bounded_continuous_tests μ (ν.map Φ) 0
    (fun H hH hHC => by
      change (∫⁻ x, H x ∂openSurvivalTerminalMeasure P Z U T W) ≤ (∫⁻ x, H x ∂ν.map Φ) + 0
      rw [add_zero, lintegral_openSurvivalTerminalMeasure P Z T hZM hZ
        (isOpen_interiorStrictChamber isOpen_Ioo r) W hWM.aemeasurable H hH.measurable,
        lintegral_map hH.measurable hΦ.measurable]
      change _ ≤ ∫⁻ x, (H ∘ Φ) x ∂openSurvivalTerminalMeasure P X V T (fun _ => 1)
      rw [lintegral_openSurvivalTerminalMeasure P X T hXM hX
        (isOpen_interiorStrictChamber isOpen_Ioo r) _ aemeasurable_const _ (hH.measurable.comp hΦ.measurable)]
      simp only [one_mul]
      refine (compactLamperti_rank_killed_test_comparison hB ℱ hBa hind hInd R hc hseg hβ hM hβeq
        x hx hT hTC S D hD H hH 1 (by simpa only [ENNReal.coe_one] using hHC)).trans_eq ?_
      apply lintegral_congr
      intro ω
      let A : Set Ω := {ω | ∀ t ≤ T, X t ω ∈ V}
      by_cases hA : ω ∈ A
      · rw [show ({ω | ∀ t ≤ T, (fun i => (S i).path t ω) ∈ interiorStrictChamber (Ioo l u) r} : Set Ω) = A from rfl,
          indicator_of_mem hA, indicator_of_mem hA]
        congr 1
        funext i
        exact (retractCoefficient_eq hlu (Ioo_subset_Icc_self ((hA T le_rfl).2 i))).symm
      · rw [show ({ω | ∀ t ≤ T, (fun i => (S i).path t ω) ∈ interiorStrictChamber (Ioo l u) r} : Set Ω) = A from rfl,
          indicator_of_notMem hA, indicator_of_notMem hA]) E hE

end InterlacingDiffusions.Stochastic.ScalarStartLaw
