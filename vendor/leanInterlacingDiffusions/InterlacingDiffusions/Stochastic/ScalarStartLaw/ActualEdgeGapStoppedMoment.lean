module

public import InterlacingDiffusions.Analysis.EdgeGapGenerator
public import InterlacingDiffusions.Stochastic.C12ReflectedPrefixLyapunov
import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarMomentsGrowth
import Mathlib.Tactic

/-! The actual Section 4 edge processes satisfy a uniform stopped mean
bound for the exponentially weighted even gap energy. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {n : ℕ}

private theorem discounted_generator_le (m : ℕ) (C t : ℝ) (x : Fin (n+1) → ℝ)
    (a : ℝ → ℝ) (b : Fin (n+1) → ℝ → ℝ) (ha : ∀ i, 0 ≤ a (x i))
    (hG : (∑ i, (edgeGapEnergyJets m).partial i t x * b i (x i)) +
      (∑ i, (edgeGapEnergyJets m).secondPartial i i t x * a (x i)) ≤
        C*(1+edgeGapEnergy m x)) :
    c12PrefixGenerator (edgeGapDiscountedEnergyJets m C) (fun i => b i (x i))
      (fun i => Real.sqrt (2*a (x i))) t x ≤ 0 := by
  let w := Real.exp (-C*t)
  have hD :
      (∑ i, w * (edgeGapEnergyJets m).partial i t x * b i (x i)) =
        w * (∑ i, (edgeGapEnergyJets m).partial i t x * b i (x i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  have hQ :
      (∑ i, w * (edgeGapEnergyJets m).secondPartial i i t x * Real.sqrt (2*a (x i))^2) =
        (2*w) * (∑ i, (edgeGapEnergyJets m).secondPartial i i t x * a (x i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) (ha i))]
    ring
  have hW := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hG) (Real.exp_pos (-C*t)).le
  simp only [c12PrefixGenerator,edgeGapDiscountedEnergyJets_time,
    edgeGapDiscountedEnergyJets_partial,edgeGapDiscountedEnergyJets_secondPartial]
  change -C*w*(1+edgeGapEnergy m x) + _ + (1/2 : ℝ)*_ ≤ 0
  rw [hD,hQ]
  change (_ - C*(1+edgeGapEnergy m x))*w ≤ 0 at hW
  nlinarith only [hW]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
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

set_option quotPrecheck false in
local notation "Z" => (fun r ω i => (S i).path r ω)

include hcross hjoint in
set_option maxHeartbeats 1500000 in
/-- A constant independent of the compact cutoff controls all weighted
stopped means. Only genuine predecessor contacts contribute to reflection,
and the rank-affine and quadratic coefficients give all growth estimates. -/
theorem exists_actualEdgeGapEnergy_closed_exit_mean_le
    (side : Bool) (m : ℕ) (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
    (hpos : ∀ z ∈ I, 0 ≤ a z)
    (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
    (hb : ∀ i, ∀ z ∈ I, b i z = b₁ i*z+b₀ i)
    (hlive : ∀ᵐ ω ∂P, ∀ r ≤ T, ∀ i, (S i).path r ω ∈ I)
    (horder : ∀ᵐ ω ∂P, ∀ r ≤ T, ∀ j : Fin n, 0 ≤ edgeReflectionSign side *
      ((S j.succ).path r ω - (S j.castSucc).path r ω))
    (hL : ∀ᵐ ω ∂P, ∀ r ≤ T, ∀ i, (S i).path r ω = lower i ω r →
      side = false ∧ ∃ j : Fin n, i = j.succ ∧ (S i).path r ω = (S j.castSucc).path r ω)
    (hU : ∀ᵐ ω ∂P, ∀ r ≤ T, ∀ i, (S i).path r ω = upper i ω r →
      side = true ∧ ∃ j : Fin n, i = j.succ ∧ (S i).path r ω = (S j.castSucc).path r ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℝ≥0 → Ω → ℝ), StronglyAdapted ℱ q →
      (∀ᵐ ω ∂P, Continuous (fun r => q r ω)) → ∀ R : ℝ, 0 ≤ R →
      (∀ᵐ ω ∂P, ∀ r ≤ boundedClosedExitTime q T ω, ‖Z r ω‖ ≤ R) →
      let ρ := boundedClosedExitTime q T
      let W (ω : Ω) := Real.exp (-C*(ρ ω : ℝ)) * (1+edgeGapEnergy m (Z (ρ ω) ω))
      Integrable W P ∧ Integrable (fun ω => 1+edgeGapEnergy m (Z 0 ω)) P ∧
        (∫ ω, W ω ∂P) ≤ ∫ ω, (1+edgeGapEnergy m (Z 0 ω)) ∂P := by
  obtain ⟨C,hC,hgen⟩ := exists_edgeGapEnergy_generator_le_of_quadratic_affine
    m a₂ a₁ a₀ b₁ b₀ hpos ha hb
  refine ⟨C,hC,?_⟩
  intro q hqa hqc R hR hTrace ρ W
  let J := edgeGapDiscountedEnergyJets (n := n) m C
  let K := Icc (0 : ℝ) (T : ℝ) ×ˢ Metric.closedBall (0 : Fin (n+1) → ℝ) R
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  let A := |a₂|+|a₁|+|a₀|
  let N := Real.sqrt (2*A*(1+R^2))
  have hA : 0 ≤ A := by positivity
  have hρle (ω : Ω) : ρ ω ≤ T := boundedClosedExitTime_le q T ω
  have hmin (ω : Ω) : min T (boundedClosedExitTime q T ω) = ρ ω :=
    min_eq_right (hρle ω)
  have htr : ∀ᵐ ω ∂P, ∀ r ≤ min T (boundedClosedExitTime q T ω),
      ((r : ℝ),Z r ω) ∈ K := by
    filter_upwards [hTrace] with ω h r hr
    rw [hmin ω] at hr
    refine ⟨⟨r.coe_nonneg,NNReal.coe_le_coe.mpr (hr.trans (hρle ω))⟩,?_⟩
    simpa [Metric.mem_closedBall,dist_eq_norm] using h r hr
  have hNoise (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ r ≤ min T (boundedClosedExitTime q T ω),
      ‖Real.sqrt (2*a ((S i).path r ω))‖ ≤ (N.toNNReal : ℝ) := by
    filter_upwards [hlive,hTrace] with ω hl ht r hr
    rw [hmin ω] at hr
    have hi := hl r (hr.trans (hρle ω)) i
    have hx : |(S i).path r ω| ≤ R := by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (Z r ω) i).trans (ht r hr)
    have hp : ((S i).path r ω)^2 ≤ R^2 := by
      rw [← sq_abs ((S i).path r ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx _
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (Real.sqrt_le_sqrt ?_).trans (Real.le_coe_toNNReal N)
    calc
      2*a ((S i).path r ω) ≤ 2*(A*(1+((S i).path r ω)^2)) := by
        gcongr
        rw [ha _ hi]
        exact quadratic_edge_diffusion_growth _ _ _ _
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp) hA)
          (by norm_num)
  have hL' : ∀ᵐ ω ∂P, ∀ r ≤ min T (boundedClosedExitTime q T ω), ∀ i,
      (S i).path r ω = lower i ω r → J.partial i r (Z r ω) ≤ 0 := by
    filter_upwards [hL,horder] with ω h hOrd r hr i hi
    have ht := hr.trans (min_le_left _ _)
    obtain ⟨hs,j,rfl,hc⟩ := h r ht i hi
    have hm := edgeGapEnergyJets_reflection_nonpos m side r (Z r ω) j hc (hOrd r ht)
    change Real.exp (-C*(r:ℝ)) * (edgeGapEnergyJets m).partial j.succ r (Z r ω) ≤ 0
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    simpa [hs,edgeReflectionSign] using hm
  have hU' : ∀ᵐ ω ∂P, ∀ r ≤ min T (boundedClosedExitTime q T ω), ∀ i,
      (S i).path r ω = upper i ω r → 0 ≤ J.partial i r (Z r ω) := by
    filter_upwards [hU,horder] with ω h hOrd r hr i hi
    have ht := hr.trans (min_le_left _ _)
    obtain ⟨hs,j,rfl,hc⟩ := h r ht i hi
    have hm := edgeGapEnergyJets_reflection_nonpos m side r (Z r ω) j hc (hOrd r ht)
    change 0 ≤ Real.exp (-C*(r:ℝ)) * (edgeGapEnergyJets m).partial j.succ r (Z r ω)
    apply mul_nonneg (Real.exp_pos _).le
    simpa [hs,edgeReflectionSign] using hm
  have hg' : ∀ᵐ ω ∂P, ∀ r ≤ min T (boundedClosedExitTime q T ω),
      c12PrefixGenerator J (fun i => b i ((S i).path r ω))
        (fun i => Real.sqrt (2*a ((S i).path r ω))) r (Z r ω) ≤ 0 := by
    filter_upwards [hlive] with ω h r hr
    have hI := h r (hr.trans (min_le_left _ _))
    exact discounted_generator_le m C r (Z r ω) a b (fun i => hpos _ (hI i))
      (hgen r (Z r ω) hI)
  have hMean := reflectedPrefix_c12_compact_closed_exit_mean_le B hB ℱ hBa hind hcross hjoint
    S J q hqa hqc T T le_rfl (Eventually.of_forall fun _ => min_le_left _ _) K hK
    (fun _ => N.toNNReal) htr hNoise hL' hU' hg'
  simpa [W,hmin] using hMean

end InterlacingDiffusions.Stochastic.ScalarStartLaw
