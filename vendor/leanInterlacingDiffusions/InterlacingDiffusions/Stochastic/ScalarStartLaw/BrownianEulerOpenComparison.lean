module

public import InterlacingDiffusions.Kernel.BoundedContinuousMeasureComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianEulerStrictSurvival
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The Euler comparison on arbitrary open survival charts and its
terminal likelihood bound. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory Interval BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A single Lipschitz observation encodes membership of an open chart. -/
theorem exists_lipschitz_positive_iff_mem_open {A : Type*} [MetricSpace A]
    {U : Set A} (hU : IsOpen U) :
    ∃ g : A → ℝ, LipschitzWith 1 g ∧ ∀ x, 0 < g x ↔ x ∈ U := by
  by_cases hu : U = univ
  · refine ⟨fun _ => 1,lipschitzWith_iff_dist_le_mul.mpr ?_,fun x => by simp [hu]⟩
    intro x y
    simp
  have hb : Uᶜ.Nonempty := nonempty_compl.mpr hu
  exact ⟨fun x => Metric.infDist x Uᶜ,Metric.lipschitz_infDist_pt Uᶜ,
    fun x => (hU.isClosed_compl.notMem_iff_infDist_pos hb).symm.trans notMem_compl_iff⟩

/-- All Brownian reference likelihoods are bounded from below by a
single factor on a terminal displacement bound in every coordinate. -/
theorem prod_brownianReferenceLikelihood_lower {Ω : Type*} {r : ℕ}
    (B : Fin r → ℝ≥0 → Ω → ℝ) (L M T : ℝ≥0) (ω : Ω) (D : ℝ)
    (hD : ∀ i, |B i T ω - B i 0 ω| ≤ D) :
    ENNReal.ofReal (Real.exp ((r : ℝ) * (-(M : ℝ)*D-(L : ℝ)*(T : ℝ)-(M : ℝ)^2/2*(T : ℝ)))) ≤
      ∏ i, brownianReferenceLikelihood L M T (B i) ω := by
  let b := -(M : ℝ)*D-(L : ℝ)*(T : ℝ)-(M : ℝ)^2/2*(T : ℝ)
  change ENNReal.ofReal (Real.exp ((r : ℝ)*b)) ≤ _
  rw [Real.exp_nat_mul,ENNReal.ofReal_pow (Real.exp_pos b).le]
  have hConst : (∏ _ : Fin r, ENNReal.ofReal (Real.exp b)) = ENNReal.ofReal (Real.exp b)^r := by
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← hConst]
  apply Finset.prod_le_prod
  intro i _
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (hD i) M.coe_nonneg
  dsimp [b]
  linarith only [h]

/-- Reference Brownian paths and the true additive equation are compared
on the same open path-survival event and for the same terminal test. -/
theorem lintegral_brownianEuler_open_survival_comparison {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hInd : iIndepFun (fun (j : Fin r) ω s => B j s ω) P)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (x : Fin r → ℝ) {T : ℝ≥0} (hT : 0 < T)
    (Y : ℝ≥0 → Ω → Fin r → ℝ) (hYM : ∀ t, AEMeasurable (Y t) P)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hEq : ∀ᵐ ω ∂P, Y 0 ω = x ∧ ∀ i s t, s ≤ t → t ≤ T →
      Y t ω i - Y s ω i = B i t ω - B i s ω + ∫ q in (s : ℝ)..(t : ℝ), β (Y q.toNNReal ω i))
    {U : Set (Fin r → ℝ)} (hU : IsOpen U)
    {H : (Fin r → ℝ) → ℝ≥0∞} (hH : Continuous H) {C : ℝ≥0} (hHC : ∀ a, H a ≤ (C : ℝ≥0∞)) :
    let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := x i + B i t ω - B i 0 ω
    (∫⁻ ω, (∏ i, brownianReferenceLikelihood L M T (B i) ω) *
      ({ω | ∀ t ≤ T, Z t ω ∈ U}.indicator (fun ω => H (Z T ω))) ω ∂P) ≤
      ∫⁻ ω, ({ω | ∀ t ≤ T, Y t ω ∈ U}.indicator (fun ω => H (Y T ω))) ω ∂P := by
  classical
  let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := x i + B i t ω - B i 0 ω
  obtain ⟨g,hg,hgU⟩ := exists_lipschitz_positive_iff_mem_open hU
  have h := lintegral_brownianEuler_strict_survival_comparison hB ℱ hBa hind hInd hβ hM x hT
    Y hYM hY hEq hg hH hHC
  have hRewrite (X : ℝ≥0 → Ω → Fin r → ℝ) (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
      (fun ω => if 0 < uniformEulerPathMinimum g T (fun t => X t ω) then H (X T ω) else 0) =ᵐ[P]
      ({ω | ∀ t ≤ T, X t ω ∈ U}.indicator (fun ω => H (X T ω))) := by
    filter_upwards [hX] with ω hω
    have hP := uniformEulerPathMinimum_pos_iff (T := T) hg.continuous hω
    simp only [indicator_apply, mem_ofPred_eq, hP, hgU]
  have hZ : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) :=
    (ae_all_iff.mpr (fun j => (hB j).cont)).mono fun _ h =>
      continuous_pi fun j => (continuous_const.add (h j)).sub continuous_const
  change (∫⁻ ω, (∏ i, brownianReferenceLikelihood L M T (B i) ω) *
      ({ω | ∀ t ≤ T, Z t ω ∈ U}.indicator (fun ω => H (Z T ω))) ω ∂P) ≤ _
  calc
    _ = ∫⁻ ω, (∏ i, brownianReferenceLikelihood L M T (B i) ω) *
        (if 0 < uniformEulerPathMinimum g T (fun t => Z t ω) then H (Z T ω) else 0) ∂P :=
      lintegral_congr_ae ((hRewrite Z hZ).symm.mono fun ω hw =>
        congrArg ((∏ i, brownianReferenceLikelihood L M T (B i) ω) * ·) hw)
    _ ≤ _ := h.trans_eq (lintegral_congr_ae (hRewrite Y hY))

/-- Weighted terminal law on the event that the whole prefix stays
inside the open chart. -/
def openSurvivalTerminalMeasure {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (P : Measure Ω) (X : ℝ≥0 → Ω → Fin r → ℝ) (U : Set (Fin r → ℝ))
    (T : ℝ≥0) (w : Ω → ℝ≥0∞) : Measure (Fin r → ℝ) :=
  (P.withDensity (({ω | ∀ t ≤ T, X t ω ∈ U} : Set Ω).indicator w)).map (X T)

/-- Integrate a Borel terminal test under the weighted open-prefix law. -/
theorem lintegral_openSurvivalTerminalMeasure {Ω : Type*} [MeasurableSpace Ω]
    {r : ℕ} (P : Measure Ω) (X : ℝ≥0 → Ω → Fin r → ℝ) (T : ℝ≥0)
    (hXM : ∀ t, AEMeasurable (X t) P) (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    {U : Set (Fin r → ℝ)} (hU : IsOpen U) (w : Ω → ℝ≥0∞) (hw : AEMeasurable w P)
    (H : (Fin r → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ x, H x ∂openSurvivalTerminalMeasure P X U T w) =
      ∫⁻ ω, w ω * (({ω | ∀ t ≤ T, X t ω ∈ U} : Set Ω).indicator (fun ω => H (X T ω))) ω ∂P := by
  let S : Set Ω := {ω | ∀ t ≤ T, X t ω ∈ U}
  obtain ⟨g,hg,hgu⟩ := exists_lipschitz_positive_iff_mem_open hU
  let m (ω : Ω) := uniformEulerPathMinimum g T (fun t => X t ω)
  have hm : AEMeasurable m P := aemeasurable_uniformEulerPathMinimum hg.continuous T X hXM hX
  have ho : Measurable ((Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator measurableSet_Ioi
  have hDen : AEMeasurable (S.indicator w) P := by
    refine ((ho.comp_aemeasurable hm).mul hw).congr ?_
    filter_upwards [hX] with ω hh
    have he : m ω ∈ Ioi (0 : ℝ) ↔ ω ∈ S := by
      change 0 < uniformEulerPathMinimum g T (fun t => X t ω) ↔ _
      rw [uniformEulerPathMinimum_pos_iff hg.continuous hh]
      simp only [S,mem_ofPred_eq,hgu]
    by_cases hS : ω ∈ S
    · have hM := he.mpr hS
      simp only [Pi.mul_apply, Function.comp_apply,indicator_of_mem hS,indicator_of_mem hM,one_mul]
    · have hM : m ω ∉ Ioi (0 : ℝ) := fun h => hS (he.mp h)
      simp only [Pi.mul_apply,Function.comp_apply,indicator_of_notMem hS,indicator_of_notMem hM,zero_mul]
  unfold openSurvivalTerminalMeasure
  rw [lintegral_map' hH.aemeasurable ((hXM T).mono_ac (withDensity_absolutelyContinuous P _))]
  change (∫⁻ ω, (H ∘ X T) ω ∂P.withDensity (S.indicator w)) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ hDen (hH.comp_aemeasurable (hXM T))]
  apply lintegral_congr
  intro ω
  change S.indicator w ω * H (X T ω) = w ω * S.indicator (fun ω => H (X T ω)) ω
  by_cases hS : ω ∈ S
  · simp only [indicator_of_mem hS]
  · simp only [indicator_of_notMem hS,zero_mul,mul_zero]

/-- A reference weight in `[0,1]` gives a finite open-prefix law. -/
theorem isFiniteMeasure_openSurvivalTerminalMeasure {Ω : Type*} [MeasurableSpace Ω]
    {r : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → Fin r → ℝ)
    (U : Set (Fin r → ℝ)) (T : ℝ≥0) (w : Ω → ℝ≥0∞) (hw : ∀ ω, w ω ≤ 1) :
    IsFiniteMeasure (openSurvivalTerminalMeasure P X U T w) := by
  unfold openSurvivalTerminalMeasure
  let : IsFiniteMeasure (P.withDensity (({ω | ∀ t ≤ T, X t ω ∈ U} : Set Ω).indicator w)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    refine (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) ?_).trans_lt (by simp)
    intro ω
    by_cases h : ω ∈ ({ω | ∀ t ≤ T, X t ω ∈ U} : Set Ω)
    · exact (indicator_of_mem h w).trans_le (hw ω)
    · exact (indicator_of_notMem h w).trans_le zero_le_one
  infer_instance

/-- The open-prefix comparison holds on all Borel terminal events.
Only the reference Brownian terminal law carries the likelihood factor. -/
theorem brownianEuler_open_survival_terminalMeasure_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hInd : iIndepFun (fun (j : Fin r) ω s => B j s ω) P)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (x : Fin r → ℝ) {T : ℝ≥0} (hT : 0 < T)
    (Y : ℝ≥0 → Ω → Fin r → ℝ) (hYM : ∀ t, AEMeasurable (Y t) P)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hEq : ∀ᵐ ω ∂P, Y 0 ω = x ∧ ∀ i s t, s ≤ t → t ≤ T →
      Y t ω i - Y s ω i = B i t ω - B i s ω + ∫ q in (s : ℝ)..(t : ℝ), β (Y q.toNNReal ω i))
    {U : Set (Fin r → ℝ)} (hU : IsOpen U) :
    let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := x i + B i t ω - B i 0 ω
    openSurvivalTerminalMeasure P Z U T (fun ω => ∏ i, brownianReferenceLikelihood L M T (B i) ω) ≤
      openSurvivalTerminalMeasure P Y U T (fun _ => 1) := by
  let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := x i + B i t ω - B i 0 ω
  let W (ω : Ω) := ∏ i, brownianReferenceLikelihood L M T (B i) ω
  have hBm (i : Fin r) (t : ℝ≥0) : Measurable (B i t) := ((hBa i t).mono (ℱ.le t)).measurable
  have hZM (t : ℝ≥0) : AEMeasurable (Z t) P :=
    (Measurable.of_eval fun i => (measurable_const.add (hBm i t)).sub (hBm i 0)).aemeasurable
  have hZ : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) :=
    (ae_all_iff.mpr (fun i => (hB i).cont)).mono fun _ h =>
      continuous_pi fun i => (continuous_const.add (h i)).sub continuous_const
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
  let ν := openSurvivalTerminalMeasure P Y U T (fun _ => 1)
  let : IsFiniteMeasure μ := isFiniteMeasure_openSurvivalTerminalMeasure P Z U T W hW
  let : IsFiniteMeasure ν := isFiniteMeasure_openSurvivalTerminalMeasure P Y U T _ (fun _ => le_rfl)
  change μ ≤ ν
  apply Measure.le_iff.mpr
  intro S hS
  simpa only [add_zero] using measure_le_add_of_bounded_continuous_tests μ ν 0
    (fun H hH hHC => by
      rw [add_zero,lintegral_openSurvivalTerminalMeasure P Z T hZM hZ hU W hWM.aemeasurable H hH.measurable,
        lintegral_openSurvivalTerminalMeasure P Y T hYM hY hU _ aemeasurable_const H hH.measurable]
      simp only [one_mul]
      exact lintegral_brownianEuler_open_survival_comparison hB ℱ hBa hind hInd hβ hM x hT
        Y hYM hY hEq hU hH (C := 1) (by simpa only [ENNReal.coe_one] using hHC)) S hS

end InterlacingDiffusions.Stochastic.ScalarStartLaw
