module

public import InterlacingDiffusions.Stochastic.C12ReflectedPrefix
import InterlacingDiffusions.Stochastic.YamadaWatanabeLocalization
import Mathlib.Tactic

/-! A compact stopped mean inequality for genuine finite-coordinate
reflected prefixes. The sign of each contact derivative is used against
the corresponding actual Stieltjes push. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {n : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
  {σ b : Fin n → ℝ → ℝ} {lower upper : Fin n → Ω → C(ℝ≥0, ℝ)} {cutoff : Ω → ℝ≥0}
  (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    (σ i) (b i) (lower i) (upper i) cutoff)
  {F : ℝ → (Fin n → ℝ) → ℝ} (J : C12Jets F)

include hcross hjoint in
set_option maxHeartbeats 1500000 in
/-- A nonpositive generator and inward regulator contribution imply a
nonpositive stopped mean increment. Only the tracked compact prefix needs
to satisfy the bounds. -/
theorem reflectedPrefix_c12_compact_closed_exit_mean_le
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T t : ℝ≥0) (ht : t ≤ T)
    (hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q T ω) ≤ cutoff ω)
    (C : Set (ℝ × (Fin n → ℝ))) (hC : IsCompact C) (N : Fin n → ℝ≥0)
    (htrace : ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime q T ω),
      ((s : ℝ), fun i => (S i).path s ω) ∈ C)
    (hnoise : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime q T ω),
      ‖σ i ((S i).path s ω)‖ ≤ (N i : ℝ))
    (hnL : ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime q T ω), ∀ i,
      (S i).path s ω = lower i ω s → J.partial i s (fun j => (S j).path s ω) ≤ 0)
    (hnU : ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime q T ω), ∀ i,
      (S i).path s ω = upper i ω s → 0 ≤ J.partial i s (fun j => (S j).path s ω))
    (hgen : ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime q T ω),
      c12PrefixGenerator J (fun i => b i ((S i).path s ω))
        (fun i => σ i ((S i).path s ω)) s (fun i => (S i).path s ω) ≤ 0) :
    let ρ (ω : Ω) := min t (boundedClosedExitTime q T ω)
    let Z (s : ℝ≥0) (ω : Ω) : Fin n → ℝ := fun i => (S i).path s ω
    Integrable (fun ω => F (ρ ω) (Z (ρ ω) ω)) P ∧
      Integrable (fun ω => F 0 (Z 0 ω)) P ∧
      (∫ ω, F (ρ ω) (Z (ρ ω) ω) ∂P) ≤ ∫ ω, F 0 (Z 0 ω) ∂P := by
  intro ρ Z
  obtain ⟨E⟩ := (J.on (univ : Set (ℝ × (Fin n → ℝ)))).exists_extension isOpen_univ
    hC (subset_univ C)
  obtain ⟨D₁,D₂,hD₁,hD₂⟩ := E.bounded_partials
  let L := E.jets
  let X := reflectedPrefixAuxiliaryState S
  let a (r : ℝ≥0) (ω : Ω) (i : Fin n) := (S i).drift r ω
  let K (r : ℝ≥0) (ω : Ω) (i : Fin n) := (S i).noise r ω
  let I := c12PrefixCanonicalIto B hB ℱ hBa hind L X K
    (reflectedPrefixAuxiliaryState_adapted S) (reflectedPrefixAuxiliaryState_continuous S)
    (fun i => (S i).noise_adapted) (fun i => (S i).noise_continuous)
  have he (z : ℝ × (Fin n → ℝ)) (hz : z ∈ C) :
      E.value z.1 z.2 = F z.1 z.2 ∧ L.time z.1 z.2 = J.time z.1 z.2 ∧
      (∀ i, L.partial i z.1 z.2 = J.partial i z.1 z.2) ∧
      (∀ i j, L.secondPartial i j z.1 z.2 = J.secondPartial i j z.1 z.2) := by
    have hm := E.subset_neighborhood hz
    exact ⟨E.eqOn_value hm, E.eqOn_time hm,
      fun i => congrArg (fun f : (Fin n → ℝ) →L[ℝ] ℝ => f (Pi.single i 1)) (E.eqOn_space hm),
      fun i j => congrArg (fun f : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) =>
        f (Pi.single i 1) (Pi.single j 1)) (E.eqOn_hessian hm)⟩
  have hIt : C12PrefixFormula P E.value L X a K
      (fun i => (S i).lowerPush) (fun i => (S i).upperPush) I :=
    timeDependent_ito_C12_finiteVariation_continuous B hB ℱ hBa hind hcross hjoint
      X a K (reflectedPrefixAuxiliaryState_adapted S) (reflectedPrefixAuxiliaryState_continuous S)
      (fun i => (S i).drift_integrable) (fun i => (S i).noise_adapted)
      (fun i => (S i).noise_continuous) (fun i => (S i).lowerPush) (fun i => (S i).upperPush)
      (fun i => (S i).continuous_lower) (fun i => (S i).continuous_upper)
      (reflectedPrefixAuxiliaryState_integral_equation S) E.value L D₁ D₂ hD₁ hD₂
  have htrX : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ((s : ℝ),X s ω) ∈ C := by
    filter_upwards [reflectedPrefixAuxiliaryState_prefix S,hcut,htrace] with ω hx hc htr s hs
    change ((s : ℝ), reflectedPrefixAuxiliaryState S s ω) ∈ C
    rw [hx s (hs.trans hc)]
    exact htr s hs
  have hKn (i : Fin n) : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ‖K s ω i‖ ≤ (N i : ℝ) := by
    filter_upwards [(S i).noise_prefix,hcut,hnoise i] with ω hn hc hN s hs
    change ‖(S i).noise s ω‖ ≤ _
    rw [hn s (hs.trans hc)]
    exact hN s hs
  have hM : Integrable (fun ω => ∑ i, I i (ρ ω) ω) P ∧
      (∫ ω, ∑ i, I i (ρ ω) ω ∂P) = 0 :=
    c12_compact_closed_exit_sum_mean B hB ℱ hBa hind L X K
      (reflectedPrefixAuxiliaryState_adapted S) (reflectedPrefixAuxiliaryState_continuous S)
      (fun i => (S i).noise_adapted) (fun i => (S i).noise_continuous)
      q hqa hqc T t ht C hC N htrX hKn
  have hpoint : ∀ᵐ ω ∂P, F (ρ ω) (Z (ρ ω) ω) - F 0 (Z 0 ω) ≤ ∑ i, I i (ρ ω) ω := by
    filter_upwards [hIt,reflectedPrefixAuxiliaryState_prefix S,
      reflectedPrefixAuxiliaryState_coefficients S,reflectedPrefixAuxiliaryState_continuous S,
      ae_all_iff.mpr (fun i => (S i).drift_integrable),
      ae_all_iff.mpr (fun i => (S i).noise_continuous),
      ae_all_iff.mpr (reflectedPrefixAuxiliaryState_lower_contact S),
      ae_all_iff.mpr (reflectedPrefixAuxiliaryState_upper_contact S),
      hcut,htrace,hnL,hnU,hgen] with ω hIto hX hcoeff hXc ha hK hcL hcU hc htr hL hU hG
    have hcoord (s : ℝ≥0) (hs : s ≤ ρ ω) : X s ω = Z s ω := hX s (hs.trans hc)
    have hL' (i : Fin n) :
        (∫ s in Icc 0 (ρ ω), L.partial i s (X s ω) ∂((S i).lowerPush ω).measure) ≤ 0 := by
      apply integral_nonpos_of_ae
      have h := ae_mono (Measure.restrict_mono (fun s (hs : s ∈ Icc 0 (ρ ω)) =>
        hs.2.trans hc) le_rfl) (hcL i)
      filter_upwards [h,ae_restrict_mem measurableSet_Icc] with s hcs hs
      rw [hcoord s hs.2,(he _ (htr s hs.2)).2.2.1 i]
      exact hL s hs.2 i ((congrFun (hcoord s hs.2) i).symm.trans hcs)
    have hU' (i : Fin n) :
        0 ≤ (∫ s in Icc 0 (ρ ω), L.partial i s (X s ω) ∂((S i).upperPush ω).measure) := by
      apply integral_nonneg_of_ae
      have h := ae_mono (Measure.restrict_mono (fun s (hs : s ∈ Icc 0 (ρ ω)) =>
        hs.2.trans hc) le_rfl) (hcU i)
      filter_upwards [h,ae_restrict_mem measurableSet_Icc] with s hcs hs
      rw [hcoord s hs.2,(he _ (htr s hs.2)).2.2.1 i]
      exact hU s hs.2 i ((congrFun (hcoord s hs.2) i).symm.trans hcs)
    have hPush : (∑ i, ((∫ s in Icc 0 (ρ ω), L.partial i s (X s ω)
        ∂((S i).lowerPush ω).measure) -
        (∫ s in Icc 0 (ρ ω), L.partial i s (X s ω) ∂((S i).upperPush ω).measure))) ≤ 0 :=
      Finset.sum_nonpos fun i _ => sub_nonpos.mpr ((hL' i).trans (hU' i))
    have hGen : (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
        c12PrefixGenerator L (a r.toNNReal ω) (K r.toNNReal ω) r.toNNReal (X r.toNNReal ω)) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hs : r.toNNReal ≤ ρ ω := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hp := hcoeff r.toNNReal (hs.trans hc)
      have hA : a r.toNNReal ω = fun i => b i (X r.toNNReal ω i) :=
        funext fun i => (hp i).2
      have hK' : K r.toNNReal ω = fun i => σ i (X r.toNNReal ω i) :=
        funext fun i => (hp i).1
      obtain ⟨_,htime,hfirst,hsecond⟩ := he _ (htr r.toNNReal hs)
      change c12PrefixGenerator L (a r.toNNReal ω) (K r.toNNReal ω) r.toNNReal
        (X r.toNNReal ω) ≤ 0
      rw [hA,hK',hcoord _ hs]
      change L.time _ (Z r.toNNReal ω) = J.time _ (Z r.toNNReal ω) at htime
      change ∀ i, L.partial i _ (Z r.toNNReal ω) = J.partial i _ (Z r.toNNReal ω) at hfirst
      change ∀ i j, L.secondPartial i j _ (Z r.toNNReal ω) =
        J.secondPartial i j _ (Z r.toNNReal ω) at hsecond
      simpa only [c12PrefixGenerator,htime,hfirst,hsecond] using hG _ hs
    have hInt := integral_c12PrefixGenerator L (fun s => X s ω) hXc
      (fun s => a s ω) (fun s => K s ω) ha hK (ρ ω)
    have hEnd : E.value (ρ ω) (Z (ρ ω) ω) = F (ρ ω) (Z (ρ ω) ω) :=
      (he _ (htr (ρ ω) le_rfl)).1
    have hStart : E.value 0 (Z 0 ω) = F 0 (Z 0 ω) := (he _ (htr 0 bot_le)).1
    have h := hIto (ρ ω)
    rw [hcoord _ le_rfl,hcoord 0 bot_le,hEnd,hStart] at h
    simp only [c12TimeIntegral,c12TimeWeight] at h
    linarith only [h,hInt,hGen,hPush]
  have hZa : StronglyAdapted ℱ Z := by
    intro s
    let : MeasurableSpace Ω := ℱ s
    exact (Measurable.of_eval fun i => ((S i).adapted s).measurable).stronglyMeasurable
  have hZc : ∀ᵐ ω ∂P, Continuous (fun s => Z s ω) := by
    filter_upwards [ae_all_iff.mpr (fun i => (S i).continuous_path)] with ω h
    exact continuous_pi h
  have hZm := closed_exit_stopped_vector_aestronglyMeasurable ℱ q hqa hqc n Z hZa hZc T t
  have hρm : AEStronglyMeasurable (fun ω => (ρ ω : ℝ)) P :=
    closed_exit_stopped_scalar_aestronglyMeasurable (ℱ := ℱ) q hqa hqc (fun s _ => s)
      (fun _ => stronglyMeasurable_const) (Eventually.of_forall fun _ => NNReal.continuous_coe) T t
  obtain ⟨M,hMbound⟩ := hC.exists_bound_of_continuousOn J.continuous_value.continuousOn
  have hFin : Integrable (fun ω => F (ρ ω) (Z (ρ ω) ω)) P :=
    Integrable.of_bound (J.continuous_value.comp_aestronglyMeasurable (hρm.prodMk hZm)) M
      (htrace.mono fun ω h => hMbound _ (h (ρ ω) le_rfl))
  have hF0 : Integrable (fun ω => F 0 (Z 0 ω)) P :=
    Integrable.of_bound (J.continuous_value.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk ((hZa 0).mono (ℱ.le 0)).aestronglyMeasurable)) M
      (htrace.mono fun ω h => hMbound _ (h 0 bot_le))
  have hmean := integral_mono_ae (hFin.sub hF0) hM.1 hpoint
  simp only [Pi.sub_apply] at hmean
  rw [integral_sub hFin hF0,hM.2] at hmean
  exact ⟨hFin,hF0,sub_nonpos.mp hmean⟩

end InterlacingDiffusions.Stochastic
