module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeGapStoppedMoment
import InterlacingDiffusions.Stochastic.ContinuousClosedExit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic

/-! The stopped gap-energy estimate yields an integrable bound for every
power of the continuous edge path on a finite time interval. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem integrable_of_inverse_square_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hXm : Measurable X) (hX : 0 ≤ᵐ[P] X) {M D : ℝ} (hM : 0 < M)
    (hTail : ∀ R : ℝ, M < R → P.real {ω | R < X ω} ≤ D / R^2) :
    Integrable X P := by
  let g₁ := (Ioc (0 : ℝ) M).indicator (fun _ => (1 : ℝ))
  let g₂ := (Ioi M).indicator (fun r => D * r ^ (-2 : ℝ))
  have hg₁ : Integrable g₁ volume :=
    (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have hg₂ : Integrable g₂ volume := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioi
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hM).const_mul D
  have hDom : ∀ R ∈ Ioi (0 : ℝ), P {ω | R < X ω} ≤ ENNReal.ofReal (g₁ R + g₂ R) := by
    intro R hR
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | R < X ω})]
    apply ENNReal.ofReal_le_ofReal
    change P.real {ω | R < X ω} ≤ g₁ R + g₂ R
    by_cases hMR : M < R
    · have hn : R ∉ Ioc (0 : ℝ) M := fun h => (not_le_of_gt hMR) h.2
      have hrpow : R ^ (-2 : ℝ) = (R^2)⁻¹ := by
        rw [Real.rpow_neg (hM.le.trans hMR.le)]
        norm_num
      simpa [g₁,g₂,hn,mem_Ioi.mpr hMR,hrpow,div_eq_mul_inv] using hTail R hMR
    · have h₁ : R ∈ Ioc (0 : ℝ) M := ⟨hR,le_of_not_gt hMR⟩
      have h₂ : R ∉ Ioi M := hMR
      have hm : P.real {ω | R < X ω} ≤ 1 := by
        calc
          _ ≤ P.real univ := measureReal_mono (subset_univ _)
          _ = _ := probReal_univ
      simpa only [g₁,g₂,indicator_of_mem h₁,indicator_of_notMem h₂,add_zero] using hm
  refine ⟨hXm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hX).2 ?_⟩
  rw [lintegral_eq_lintegral_meas_lt P hX hXm.aemeasurable]
  exact (lintegral_mono_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR
    exact hDom R hR)).trans_lt (hg₁.add hg₂).integrableOn.lintegral_lt_top

private def edgeNormPowerMaximum {Ω : Type*} {n : ℕ}
    (Z : ℝ≥0 → Ω → Fin (n+1) → ℝ) (k : ℕ) (T : ℝ≥0) (ω : Ω) : ℝ := by
  let : Nonempty (Iic T) := ⟨⟨T,le_rfl⟩⟩
  exact ⨆ j : ℕ, ‖Z (denseSeq (Iic T) j).val ω‖^k

private theorem norm_pow_le_edgeNormPowerMaximum {Ω : Type*} {n : ℕ}
    (Z : ℝ≥0 → Ω → Fin (n+1) → ℝ) (k : ℕ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun r => Z r ω)) (r : ℝ≥0) (hr : r ≤ T) :
    ‖Z r ω‖^k ≤ edgeNormPowerMaximum Z k T ω := by
  let : Nonempty (Iic T) := ⟨⟨T,le_rfl⟩⟩
  let f (s : ℝ≥0) := ‖Z s ω‖^k
  have hf : Continuous f := hc.norm.pow k
  have hcompact : IsCompact (Iic T : Set ℝ≥0) :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).of_isClosed_subset isClosed_Iic
      (fun _ hu => ⟨bot_le,hu⟩)
  have hb : BddAbove (range (fun j : ℕ => f (denseSeq (Iic T) j).val)) := by
    apply (hcompact.image hf).bddAbove.mono
    rintro _ ⟨j,rfl⟩
    exact ⟨_,(denseSeq (Iic T) j).property,rfl⟩
  have hclosed : IsClosed {s : Iic T | f s.val ≤ edgeNormPowerMaximum Z k T ω} :=
    isClosed_le (hf.comp continuous_subtype_val) continuous_const
  have hrange : range (denseSeq (Iic T)) ⊆
      {s : Iic T | f s.val ≤ edgeNormPowerMaximum Z k T ω} := by
    rintro _ ⟨j,rfl⟩
    exact le_ciSup hb j
  exact closure_minimal hrange hclosed ((denseRange_denseSeq (Iic T)) ⟨r,hr⟩)

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (B : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
  {a : ℝ → ℝ} {b : Fin (n+1) → ℝ → ℝ} {I : Set ℝ}
  {lower upper : Fin (n+1) → Ω → C(ℝ≥0, ℝ)} {T : ℝ≥0}
  (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    (fun z => Real.sqrt (2*a z)) (b i) (lower i) (upper i) (fun _ => T))

include hcross hjoint in
set_option maxHeartbeats 2000000 in
/-- The path supremum of any positive integral power of the edge norm
has an integrable envelope for bounded initial configurations. -/
theorem exists_integrable_actualEdge_norm_pow_dominator
    (side : Bool) (k : ℕ) (hk : 0 < k)
    (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
    (hpos : ∀ z ∈ I, 0 ≤ a z)
    (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
    (hb : ∀ i, ∀ z ∈ I, b i z = b₁ i*z+b₀ i)
    (hlive : ∀ᵐ ω ∂P, ∀ r ≤ T, ∀ i, (S i).path r ω ∈ I)
    (horder : ∀ᵐ ω ∂P, ∀ r ≤ T, ∀ j : Fin n, 0 ≤ edgeReflectionSign side *
      ((S j.succ).path r ω - (S j.castSucc).path r ω))
    (hL : ∀ᵐ ω ∂P, ∀ r ≤ T, ∀ i, (S i).path r ω = lower i ω r →
      side = false ∧ ∃ j : Fin n, i = j.succ ∧ (S i).path r ω = (S j.castSucc).path r ω)
    (hU : ∀ᵐ ω ∂P, ∀ r ≤ T, ∀ i, (S i).path r ω = upper i ω r →
      side = true ∧ ∃ j : Fin n, i = j.succ ∧ (S i).path r ω = (S j.castSucc).path r ω)
    (M : ℝ) (hM : ∀ᵐ ω ∂P, ‖fun i => (S i).path 0 ω‖ ≤ M) :
    ∃ D : Ω → ℝ, Integrable D P ∧
      ∀ᵐ ω ∂P, ∀ r ≤ T, ‖fun i => (S i).path r ω‖^k ≤ D ω := by
  let Z (r : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (S i).path r ω
  let U := edgeNormPowerMaximum Z k T
  let m := k-1
  have hm : 2*m+2 = 2*k := by dsimp [m]; omega
  have hZa : StronglyAdapted ℱ Z := by
    intro r
    let : MeasurableSpace Ω := ℱ r
    exact (Measurable.of_eval fun i => ((S i).adapted r).measurable).stronglyMeasurable
  have hZc : ∀ᵐ ω ∂P, Continuous (fun r => Z r ω) := by
    filter_upwards [ae_all_iff.mpr (fun i => (S i).continuous_path)] with ω h
    exact continuous_pi h
  have hUmeas : Measurable U := by
    let : Nonempty (Iic T) := ⟨⟨T,le_rfl⟩⟩
    apply Measurable.iSup
    intro j
    exact (((hZa (denseSeq (Iic T) j).val).mono (ℱ.le _)).measurable.norm).pow_const _
  have hUge : ∀ᵐ ω ∂P, ∀ r ≤ T, ‖Z r ω‖^k ≤ U ω :=
    hZc.mono fun ω hc r hr => norm_pow_le_edgeNormPowerMaximum Z k T ω hc r hr
  have hU₀ : 0 ≤ᵐ[P] U :=
    hUge.mono fun ω h => (pow_nonneg (norm_nonneg _) _).trans (h 0 bot_le)
  obtain ⟨C,hC,hMoment⟩ := exists_actualEdgeGapEnergy_closed_exit_mean_le B hB ℱ hBa hind
    hcross hjoint S side m a₂ a₁ a₀ b₁ b₀ hpos ha hb hlive horder hL hU
  let M₀ := (max 1 M)^k
  have hM₀ : 0 < M₀ := pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  let N : ℝ := (n+1)^ (2*k)
  let L := N * Real.exp (C * T)
  have hN : 0 ≤ N := by positivity
  have hL₀ : 0 ≤ L := by positivity
  let D := L * ∫ ω, (1+edgeGapEnergy m (Z 0 ω)) ∂P
  refine ⟨U,integrable_of_inverse_square_tail hUmeas hU₀ (D := D) hM₀ ?_,hUge⟩
  intro R hR
  have hR₀ : 0 < R := hM₀.trans hR
  let q (s : ℝ≥0) (ω : Ω) : ℝ := R - ‖Z s ω‖^k
  let ρ := boundedClosedExitTime q T
  have hqa : StronglyAdapted ℱ q := fun s =>
    stronglyMeasurable_const.sub ((continuous_id.pow k).comp_stronglyMeasurable (hZa s).norm)
  have hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω) :=
    hZc.mono fun ω hc => continuous_const.sub (hc.norm.pow k)
  have hOn : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ‖Z s ω‖ ≤ max 1 R := by
    filter_upwards [hM,hqc] with ω hi hc s hs
    have hq0 : 0 ≤ q 0 ω :=
      sub_nonneg.mpr ((pow_le_pow_left₀ (norm_nonneg _) (hi.trans (le_max_right _ _)) k).trans hR.le)
    have ht := sub_nonneg.mp (closedExit_sensor_nonneg_through q T ω hc hq0 s hs)
    by_cases hn : ‖Z s ω‖ ≤ 1
    · exact hn.trans (le_max_left _ _)
    · have h1 : 1 ≤ ‖Z s ω‖ := (lt_of_not_ge hn).le
      have hpow := pow_le_pow_right₀ h1 (show 1 ≤ k by omega)
      exact (by simpa only [pow_one] using hpow.trans ht : ‖Z s ω‖ ≤ R).trans (le_max_right _ _)
  obtain ⟨hWi,_,hMean⟩ := hMoment q hqa hqc (max 1 R)
    (zero_le_one.trans (le_max_left _ _)) hOn
  let W (ω : Ω) := Real.exp (-C*(ρ ω : ℝ))*(1+edgeGapEnergy m (Z (ρ ω) ω))
  let Y (ω : Ω) := L * W ω
  have hYint : Integrable Y P := hWi.const_mul L
  have hY₀ : 0 ≤ᵐ[P] Y := Eventually.of_forall fun ω =>
    mul_nonneg hL₀ (mul_nonneg (Real.exp_pos _).le
      (add_nonneg zero_le_one (edgeGapEnergy_nonneg _ _)))
  have hHit : ∀ᵐ ω ∂P, R < U ω → R^2 ≤ Y ω := by
    filter_upwards [hqc] with ω hc hu
    have hex : ∃ s ≤ T, R < ‖Z s ω‖^k := by
      let : Nonempty (Iic T) := ⟨⟨T,le_rfl⟩⟩
      by_contra! hn
      apply (not_le_of_gt hu)
      exact ciSup_le (fun j => hn _ (denseSeq (Iic T) j).property)
    obtain ⟨s,hs,hZ⟩ := hex
    have hρs : ρ ω ≤ s := by
      apply csInf_le ⟨0,fun _ _ => bot_le⟩
      exact Or.inl ⟨hs,sub_nonpos.mpr hZ.le⟩
    have hρT := boundedClosedExitTime_le q T ω
    have hQ : q (ρ ω) ω ≤ 0 := by
      rcases lt_or_eq_of_le hρT with hlt | heq
      · exact boundedClosedExitTime_touch q T ω hc hlt
      · change ρ ω = T at heq
        have hst : s = T := le_antisymm hs (heq ▸ hρs)
        rw [heq,← hst]
        exact sub_nonpos.mpr hZ.le
    have hRpow : R^2 ≤ ‖Z (ρ ω) ω‖^(2*k) := by
      have hcomp : R ≤ ‖Z (ρ ω) ω‖^k := sub_nonpos.mp hQ
      simpa only [← pow_mul,mul_comm k 2] using pow_le_pow_left₀ hR₀.le hcomp 2
    have hCoerc := norm_pow_le_edgeGapEnergy m (Z (ρ ω) ω)
    rw [hm] at hCoerc
    have hE : 0 ≤ edgeGapEnergy m (Z (ρ ω) ω) := edgeGapEnergy_nonneg _ _
    have hExp : 1 ≤ Real.exp (C * (T - (ρ ω : ℝ))) :=
      Real.one_le_exp (mul_nonneg hC (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hρT)))
    calc
      R^2 ≤ N * edgeGapEnergy m (Z (ρ ω) ω) := hRpow.trans hCoerc
      _ ≤ N * (1 + edgeGapEnergy m (Z (ρ ω) ω)) := by gcongr; linarith
      _ ≤ N * (Real.exp (C*(T-(ρ ω:ℝ))) * (1+edgeGapEnergy m (Z (ρ ω) ω))) := by
        have h := mul_le_mul_of_nonneg_right hExp (add_nonneg zero_le_one hE)
        rw [one_mul] at h
        exact mul_le_mul_of_nonneg_left h hN
      _ = Y ω := by
        rw [show C*(T-(ρ ω:ℝ)) = C*T + (-C*(ρ ω:ℝ)) by ring,Real.exp_add]
        dsimp [Y,L,W]
        ring
  have htail : P.real {ω | R < U ω} ≤ P.real {ω | R^2 ≤ Y ω} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hHit)
  have hMarkov := mul_meas_ge_le_integral_of_nonneg hY₀ hYint (R^2)
  have hInt : ∫ ω, Y ω ∂P ≤ D := by
    rw [show (fun ω => Y ω) = (fun ω => L * W ω) by rfl,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hMean hL₀
  apply (le_div_iff₀ (sq_pos_of_pos hR₀)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left htail (sq_nonneg R)).trans (hMarkov.trans hInt)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
