module

public import InterlacingDiffusions.Stochastic.IndependentBrownianDifference
public import InterlacingDiffusions.Stochastic.ReflectedScalarLamperti
public import InterlacingDiffusions.Stochastic.YamadaWatanabeOneWall
public import InterlacingDiffusions.Analysis.ScalarLamperti
public import InterlacingDiffusions.Analysis.ScalarDiffusionC2Extension
public import InterlacingDiffusions.Analysis.ScalarTwoRegularExtension
import Mathlib.Tactic

/-! At a positive deterministic time a scalar reflected coordinate
with an independently driven scalar wall has no live contact atom. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

private theorem terminal_positive_suffix {g : ℝ≥0 → ℝ} (hg : Continuous g)
    {t : ℝ≥0} (ht : 0 < t) (hgt : 0 < g t) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ t ∧ ∀ d < ε, ∀ s ∈ Icc (t-d) t, 0 < g s := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (hg.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt))
  let ε : ℝ≥0 := min δ.toNNReal t
  have hε : 0 < ε := lt_min (Real.toNNReal_pos.mpr hδ) ht
  refine ⟨ε,hε,min_le_right _ _,fun d hd s hs => hball ?_⟩
  have hdt : d ≤ t := hd.le.trans (min_le_right _ _)
  have hdδ : (d:ℝ) < δ := by
    have h := NNReal.coe_lt_coe.mpr (hd.trans_le (min_le_left _ _))
    simpa only [Real.coe_toNNReal _ hδ.le] using h
  have hst : (s:ℝ) ≤ t := NNReal.coe_le_coe.mpr hs.2
  have hs' : (t:ℝ)-(d:ℝ) ≤ s := by
    rw [← NNReal.coe_sub hdt]
    exact NNReal.coe_le_coe.mpr hs.1
  apply Metric.mem_ball.mpr
  change dist (s:ℝ) (t:ℝ) < δ
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hst)]
  linarith only [hs',hdδ]

private theorem weightedPush_integral_eq_zero_of_away
    (k : StieltjesFunction ℝ≥0) (X W : ℝ≥0 → ℝ) (q : ℝ≥0 → ℝ)
    {s t τ : ℝ≥0} (ht : t ≤ τ)
    (hContact : ∀ᵐ r ∂k.measure.restrict (Iic τ), X r = W r)
    (hAway : ∀ r ∈ Ioc s t, X r ≠ W r) :
    (∫ r in Ioc s t,q r ∂k.measure) = 0 := by
  have hSub : Ioc s t ⊆ Iic τ := fun r hr => hr.2.trans ht
  have hNull : (k.measure.restrict (Iic τ)) (Ioc s t) = 0 :=
    measure_mono_null (fun r hr => hAway r hr) (ae_iff.mp hContact)
  rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hSub] at hNull
  rw [Measure.restrict_eq_zero.mpr hNull,integral_zero_measure]

private theorem terminal_event_null_of_upper_bound
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (t : ℝ≥0) (K : ℝ) (A : Set Ω)
    (hBound : ∀ᵐ ω ∂P, ω ∈ A → ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ t ∧
      ∀ d : ℝ≥0, 0 < d → d < ε → B t ω-B (t-d) ω ≤ K*(d:ℝ)) :
    P A = 0 := by
  have h : ∀ᵐ ω ∂P, ¬ω ∈ A := by
    filter_upwards [hBound,brownian_terminal_oscillates_against_drift hB t K] with ω hω hOsc hA
    obtain ⟨ε,hε,hεt,hBound⟩ := hω hA
    obtain ⟨⟨d,hd,hdε,hStrict⟩,_⟩ := hOsc ε hε hεt
    exact not_lt_of_ge (hBound d hd hdε) hStrict
  have hn : P {ω | ω ∈ A} = 0 := by simpa only [ae_iff,not_not] using h
  rwa [show {ω | ω ∈ A} = A from Set.ext fun _ => Iff.rfl] at hn

section Prefix

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B C : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} (hC : IsBrownianReal C P)
  {ℱ : Filtration ℝ≥0 m} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {τ υ : Ω → ℝ≥0} {lower upper : Ω → C(ℝ≥0,ℝ)}
  (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper τ)
  (Y : ℝ≥0 → Ω → ℝ)
  (hInd : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)
  {l u : ℝ} (f : ℝ → ℝ)
  (hf : MonotoneOn f (Icc l u))
  (hDf : ∀ x ∈ Icc l u, 0 ≤ deriv f x)
  (hXrange : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, S.path t ω ∈ Icc l u)
  (hYrange : ∀ᵐ ω ∂P, ∀ t ≤ υ ω, Y t ω ∈ Icc l u)
  {KX KY : ℝ}
  (hXinc : ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → t ≤ τ ω →
    |f (S.path t ω)-f (S.path s ω)-(B t ω-B s ω) -
      (∫ v in Ioc s t,deriv f (S.path v ω) ∂(S.lowerPush ω).measure) +
      (∫ v in Ioc s t,deriv f (S.path v ω) ∂(S.upperPush ω).measure)|
        ≤ KX*((t:ℝ)-(s:ℝ)))
  (hYinc : ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → t ≤ υ ω →
    |f (Y t ω)-f (Y s ω)-(C t ω-C s ω)| ≤ KY*((t:ℝ)-(s:ℝ)))


section TerminalSuffix

variable {t : ℝ≥0} (ht : 0 < t) (good : Ω → Prop)
  (hYsuffix : ∀ᵐ ω ∂P, t ≤ υ ω → good ω → ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ t ∧
    ∀ d : ℝ≥0, d < ε →
      |f (Y t ω)-f (Y (t-d) ω)-(C t ω-C (t-d) ω)| ≤ KY*((t:ℝ)-((t-d:ℝ≥0):ℝ)))

include hf hDf hXrange hYrange hXinc hYsuffix hInd hC ht in
/-- The reflected coordinate and its independently driven lower wall
cannot coincide at a positive deterministic time before the cutoffs on the indicated suffix event,
while the other wall remains strictly above. -/
theorem ReflectedPrefixEquation.fixedTime_movingLower_null_of_unitNoise_suffix
    (hWall : ∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → lower ω s = Y s ω) :
    P {ω | t ≤ τ ω ∧ t ≤ υ ω ∧ lower ω t < upper ω t ∧ S.path t ω = Y t ω ∧ good ω} = 0 := by
  let ρ : ℝ := (Real.sqrt 2)⁻¹
  have hρ : 0 < ρ := inv_pos.mpr (Real.sqrt_pos_of_pos (by norm_num))
  apply terminal_event_null_of_upper_bound (isBrownianReal_normalized_sub hB hC hInd) t (ρ*(KX+KY))
  filter_upwards [hXinc,hYsuffix,hXrange,hYrange,hWall,S.lower_bound,S.upper_contact,S.continuous_path]
    with ω hX hY hXR hYR hW hL hU hXc hA
  obtain ⟨htX,htY,hsep,heq,hGood⟩ := hA
  obtain ⟨η,hη,_,hYSmall⟩ := hY htY hGood
  have hgt : 0 < upper ω t-S.path t ω := by
    rw [heq,← hW t htX htY]
    exact sub_pos.mpr hsep
  obtain ⟨ε,hε,hεt,hSuffix⟩ := terminal_positive_suffix ((upper ω).continuous.sub hXc) ht hgt
  refine ⟨min ε η,lt_min hε hη,(min_le_left _ _).trans hεt,fun d _ hd => ?_⟩
  have hdX : d < ε := hd.trans_le (min_le_left _ _)
  have hdY : d < η := hd.trans_le (min_le_right _ _)
  let s := t-d
  have hst : s ≤ t := tsub_le_self
  have hlen : (t:ℝ)-(s:ℝ) = (d:ℝ) := by
    rw [show (s:ℝ) = (t:ℝ)-(d:ℝ) from NNReal.coe_sub (hdX.le.trans hεt)]
    ring
  have hU₀ : (∫ v in Ioc s t,deriv f (S.path v ω) ∂(S.upperPush ω).measure) = 0 :=
    weightedPush_integral_eq_zero_of_away _ (S.path · ω) (upper ω) _ htX hU
      (fun r hr => ne_of_lt (sub_pos.mp (hSuffix d hdX r ⟨hr.1.le,hr.2⟩)))
  have hL₀ : 0 ≤ ∫ v in Ioc s t,deriv f (S.path v ω) ∂(S.lowerPush ω).measure :=
    setIntegral_nonneg measurableSet_Ioc (fun r hr => hDf _ (hXR r (hr.2.trans htX)))
  have hsX := hst.trans htX
  have hsY := hst.trans htY
  have hG : f (Y s ω) ≤ f (S.path s ω) :=
    hf (hYR s hsY) (hXR s hsX) ((hW s hsX hsY) ▸ hL s hsX)
  have hX' := (abs_le.mp (hX s t hst htX)).1
  have hY' := (abs_le.mp (hYSmall d hdY)).2
  rw [hU₀,add_zero,hlen,heq] at hX'
  rw [show ((t-d:ℝ≥0):ℝ) = (s:ℝ) from rfl,hlen] at hY'
  have hNoise : (B t ω-C t ω)-(B s ω-C s ω) ≤ (KX+KY)*(d:ℝ) := by
    linarith only [hX',hY',hL₀,hG]
  calc
    ρ*(B t ω-C t ω)-ρ*(B s ω-C s ω) = ρ*((B t ω-C t ω)-(B s ω-C s ω)) := by ring
    _ ≤ ρ*((KX+KY)*(d:ℝ)) := mul_le_mul_of_nonneg_left hNoise hρ.le
    _ = (ρ*(KX+KY))*(d:ℝ) := by ring

include hf hDf hXrange hYrange hXinc hYsuffix hInd hC ht in
/-- The reflected coordinate and its independently driven upper wall
cannot coincide at a positive deterministic time before the cutoffs on the indicated suffix event,
while the other wall remains strictly below. -/
theorem ReflectedPrefixEquation.fixedTime_movingUpper_null_of_unitNoise_suffix
    (hWall : ∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → upper ω s = Y s ω) :
    P {ω | t ≤ τ ω ∧ t ≤ υ ω ∧ lower ω t < upper ω t ∧ S.path t ω = Y t ω ∧ good ω} = 0 := by
  let ρ : ℝ := (Real.sqrt 2)⁻¹
  have hρ : 0 < ρ := inv_pos.mpr (Real.sqrt_pos_of_pos (by norm_num))
  apply terminal_event_null_of_upper_bound (isBrownianReal_normalized_sub hC hB hInd.symm) t (ρ*(KX+KY))
  filter_upwards [hXinc,hYsuffix,hXrange,hYrange,hWall,S.upper_bound,S.lower_contact,S.continuous_path]
    with ω hX hY hXR hYR hW hU hL hXc hA
  obtain ⟨htX,htY,hsep,heq,hGood⟩ := hA
  obtain ⟨η,hη,_,hYSmall⟩ := hY htY hGood
  have hgt : 0 < S.path t ω-lower ω t := by
    rw [heq,← hW t htX htY]
    exact sub_pos.mpr hsep
  obtain ⟨ε,hε,hεt,hSuffix⟩ := terminal_positive_suffix (hXc.sub (lower ω).continuous) ht hgt
  refine ⟨min ε η,lt_min hε hη,(min_le_left _ _).trans hεt,fun d _ hd => ?_⟩
  have hdX : d < ε := hd.trans_le (min_le_left _ _)
  have hdY : d < η := hd.trans_le (min_le_right _ _)
  let s := t-d
  have hst : s ≤ t := tsub_le_self
  have hlen : (t:ℝ)-(s:ℝ) = (d:ℝ) := by
    rw [show (s:ℝ) = (t:ℝ)-(d:ℝ) from NNReal.coe_sub (hdX.le.trans hεt)]
    ring
  have hL₀ : (∫ v in Ioc s t,deriv f (S.path v ω) ∂(S.lowerPush ω).measure) = 0 :=
    weightedPush_integral_eq_zero_of_away _ (S.path · ω) (lower ω) _ htX hL
      (fun r hr => ne_of_gt (sub_pos.mp (hSuffix d hdX r ⟨hr.1.le,hr.2⟩)))
  have hU₀ : 0 ≤ ∫ v in Ioc s t,deriv f (S.path v ω) ∂(S.upperPush ω).measure :=
    setIntegral_nonneg measurableSet_Ioc (fun r hr => hDf _ (hXR r (hr.2.trans htX)))
  have hsX := hst.trans htX
  have hsY := hst.trans htY
  have hG : f (S.path s ω) ≤ f (Y s ω) :=
    hf (hXR s hsX) (hYR s hsY) ((hW s hsX hsY) ▸ hU s hsX)
  have hX' := (abs_le.mp (hX s t hst htX)).2
  have hY' := (abs_le.mp (hYSmall d hdY)).1
  rw [hL₀,sub_zero,hlen,heq] at hX'
  rw [show ((t-d:ℝ≥0):ℝ) = (s:ℝ) from rfl,hlen] at hY'
  have hNoise : (C t ω-B t ω)-(C s ω-B s ω) ≤ (KX+KY)*(d:ℝ) := by
    linarith only [hX',hY',hU₀,hG]
  calc
    ρ*(C t ω-B t ω)-ρ*(C s ω-B s ω) = ρ*((C t ω-B t ω)-(C s ω-B s ω)) := by ring
    _ ≤ ρ*((KX+KY)*(d:ℝ)) := mul_le_mul_of_nonneg_left hNoise hρ.le
    _ = (ρ*(KX+KY))*(d:ℝ) := by ring

end TerminalSuffix

include hf hDf hXrange hYrange hXinc hYinc hInd hC in
/-- Fixed-time noncontact when the lower wall has free unit-noise increments
throughout its compact prefix. -/
theorem ReflectedPrefixEquation.fixedTime_movingLower_null_of_unitNoise
    (hWall : ∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → lower ω s = Y s ω)
    {t : ℝ≥0} (ht : 0 < t) :
    P {ω | t ≤ τ ω ∧ t ≤ υ ω ∧ lower ω t < upper ω t ∧ S.path t ω = Y t ω} = 0 := by
  have hShort : ∀ᵐ ω ∂P, t ≤ υ ω → True → ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ t ∧
      ∀ d : ℝ≥0, d < ε →
        |f (Y t ω)-f (Y (t-d) ω)-(C t ω-C (t-d) ω)| ≤ KY*((t:ℝ)-((t-d:ℝ≥0):ℝ)) := by
    filter_upwards [hYinc] with ω hY htY _
    exact ⟨t,ht,le_rfl,fun d _ => hY (t-d) t tsub_le_self htY⟩
  simpa only [and_true] using
    S.fixedTime_movingLower_null_of_unitNoise_suffix hC Y hInd f hf hDf hXrange hYrange hXinc ht (fun _ => True) hShort hWall

include hf hDf hXrange hYrange hXinc hYinc hInd hC in
/-- Fixed-time noncontact when the upper wall has free unit-noise increments
throughout its compact prefix. -/
theorem ReflectedPrefixEquation.fixedTime_movingUpper_null_of_unitNoise
    (hWall : ∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → upper ω s = Y s ω)
    {t : ℝ≥0} (ht : 0 < t) :
    P {ω | t ≤ τ ω ∧ t ≤ υ ω ∧ lower ω t < upper ω t ∧ S.path t ω = Y t ω} = 0 := by
  have hShort : ∀ᵐ ω ∂P, t ≤ υ ω → True → ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ t ∧
      ∀ d : ℝ≥0, d < ε →
        |f (Y t ω)-f (Y (t-d) ω)-(C t ω-C (t-d) ω)| ≤ KY*((t:ℝ)-((t-d:ℝ≥0):ℝ)) := by
    filter_upwards [hYinc] with ω hY htY _
    exact ⟨t,ht,le_rfl,fun d _ => hY (t-d) t tsub_le_self htY⟩
  simpa only [and_true] using
    S.fixedTime_movingUpper_null_of_unitNoise_suffix hC Y hInd f hf hDf hXrange hYrange hXinc ht (fun _ => True) hShort hWall

end Prefix



section MovingReflectedWall

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B C : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {hC : IsBrownianReal C P}
  {ℱ : Filtration ℝ≥0 m} {hBa : StronglyAdapted ℱ B} {hCa : StronglyAdapted ℱ C}
  {hindB : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {hindC : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => C t ω - C s ω) inferInstance) (ℱ s) P}
  {σ b d : ℝ → ℝ} {τ υ : Ω → ℝ≥0}
  {lower upper lowerY upperY : Ω → C(ℝ≥0,ℝ)}
  (S : ReflectedPrefixEquation P B hB ℱ hBa hindB σ b lower upper τ)
  (Y : ReflectedPrefixEquation P C hC ℱ hCa hindC σ d lowerY upperY υ)
  (hInd : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)

private theorem movingWalls_unitNoiseSuffix_on_interior
    (f : ℝ → ℝ) {K : ℝ}
    (hRep : ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → t ≤ υ ω →
      |f (Y.path t ω)-f (Y.path s ω)-(C t ω-C s ω) -
        (∫ v in Ioc s t,deriv f (Y.path v ω) ∂(Y.lowerPush ω).measure) +
        (∫ v in Ioc s t,deriv f (Y.path v ω) ∂(Y.upperPush ω).measure)|
          ≤ K*((t:ℝ)-(s:ℝ)))
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ υ ω → Y.path t ω ∈ Ioo (lowerY ω t) (upperY ω t) →
      ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ t ∧ ∀ d : ℝ≥0, d < ε →
        |f (Y.path t ω)-f (Y.path (t-d) ω)-(C t ω-C (t-d) ω)| ≤ K*((t:ℝ)-((t-d:ℝ≥0):ℝ)) := by
  filter_upwards [hRep,Y.continuous_path,Y.lower_contact,Y.upper_contact]
    with ω hY hC hL hU htY hInner
  obtain ⟨δ,hδ,hδt,hSuffixL⟩ :=
    terminal_positive_suffix (hC.sub (lowerY ω).continuous) ht (sub_pos.mpr hInner.1)
  obtain ⟨ε,hε,_,hSuffixU⟩ :=
    terminal_positive_suffix ((upperY ω).continuous.sub hC) ht (sub_pos.mpr hInner.2)
  refine ⟨min δ ε,lt_min hδ hε,(min_le_left _ _).trans hδt,fun d hd => ?_⟩
  let s := t-d
  have hdL : d < δ := hd.trans_le (min_le_left _ _)
  have hdU : d < ε := hd.trans_le (min_le_right _ _)
  have hL₀ : (∫ v in Ioc s t,deriv f (Y.path v ω) ∂(Y.lowerPush ω).measure) = 0 :=
    weightedPush_integral_eq_zero_of_away _ (Y.path · ω) (lowerY ω) _ htY hL
      (fun v hv => ne_of_gt (sub_pos.mp (hSuffixL d hdL v ⟨hv.1.le,hv.2⟩)))
  have hU₀ : (∫ v in Ioc s t,deriv f (Y.path v ω) ∂(Y.upperPush ω).measure) = 0 :=
    weightedPush_integral_eq_zero_of_away _ (Y.path · ω) (upperY ω) _ htY hU
      (fun v hv => ne_of_lt (sub_pos.mp (hSuffixU d hdU v ⟨hv.1.le,hv.2⟩)))
  simpa only [hL₀,hU₀,sub_zero,add_zero] using hY s t tsub_le_self htY

include hInd in
/-- A genuine reflected coordinate does not touch its independently driven
reflected wall at a positive deterministic time on the event that the wall
itself is strictly between its own walls and the opposite wall is separated.
This is the local first-adjacent-contact estimate for an edge chain. -/
theorem ReflectedPrefixEquation.fixedTime_movingReflectedWallContact_null_of_C2
    {l u : ℝ} (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hb : ContinuousOn b (Icc l u)) (hd : ContinuousOn d (Icc l u))
    (hσ : ContinuousOn σ (Icc l u)) (hσpos : ∀ z ∈ Icc l u, 0 < σ z)
    (hN : ∀ z ∈ Icc l u, deriv f z * σ z = 1)
    (hXrange : ∀ᵐ ω ∂P, ∀ s ≤ τ ω, S.path s ω ∈ Icc l u)
    (hYrange : ∀ᵐ ω ∂P, ∀ s ≤ υ ω, Y.path s ω ∈ Icc l u)
    {t : ℝ≥0} (ht : 0 < t) :
    let A := {ω | t ≤ τ ω ∧ t ≤ υ ω ∧ lower ω t < upper ω t ∧ S.path t ω = Y.path t ω ∧
      Y.path t ω ∈ Ioo (lowerY ω t) (upperY ω t)}
    ((∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → lower ω s = Y.path s ω) → P A = 0) ∧
      ((∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → upper ω s = Y.path s ω) → P A = 0) := by
  obtain ⟨KX,hX⟩ := S.unitNoiseMovingIncrementBound_of_C2 f hf hb hσ hN hXrange
  obtain ⟨KY,hY⟩ := Y.unitNoiseMovingIncrementBound_of_C2 f hf hd hσ hN hYrange
  have hD (z : ℝ) (hz : z ∈ Icc l u) : 0 < deriv f z := by
    apply pos_of_mul_pos_left _ (hσpos z hz).le
    rw [hN z hz]
    exact zero_lt_one
  have hMono : MonotoneOn f (Icc l u) :=
    (strictMonoOn_of_deriv_pos (convex_Icc l u) hf.continuous.continuousOn
      (fun z hz => hD z (interior_subset hz))).monotoneOn
  have hFree := movingWalls_unitNoiseSuffix_on_interior Y f hY ht
  exact ⟨S.fixedTime_movingLower_null_of_unitNoise_suffix hC Y.path hInd f hMono
      (fun z hz => (hD z hz).le) hXrange hYrange hX ht _ hFree,
    S.fixedTime_movingUpper_null_of_unitNoise_suffix hC Y.path hInd f hMono
      (fun z hz => (hD z hz).le) hXrange hYrange hX ht _ hFree⟩

end MovingReflectedWall

section ReflectedWall

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B C : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {hC : IsBrownianReal C P}
  {ℱ : Filtration ℝ≥0 m} {hBa : StronglyAdapted ℱ B} {hCa : StronglyAdapted ℱ C}
  {hindB : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {hindC : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => C t ω - C s ω) inferInstance) (ℱ s) P}
  {σ b d : ℝ → ℝ} {τ υ : Ω → ℝ≥0} {lower upper : Ω → C(ℝ≥0,ℝ)}
  {l u ly uy : ℝ}
  (S : ReflectedPrefixEquation P B hB ℱ hBa hindB σ b lower upper τ)
  (Y : ReflectedPrefixEquation P C hC ℱ hCa hindC σ d
    (compactScalarOneWall true ly uy) (compactScalarOneWall false ly uy) υ)
  (hInd : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)

include hInd in
/-- Neither moving contact carries an atom when the independently driven
wall is itself reflected on a compact interval. The wall's endpoint
observations are covered by scalar atomlessness and its interior observations
have free normalized increments on a sufficiently short terminal suffix. -/
theorem ReflectedPrefixEquation.fixedTime_reflectedWallContact_null_of_C2
    (hlyuy : ly < uy) (hJ : Icc ly uy ⊆ Icc l u)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hb : ContinuousOn b (Icc l u)) (hd : ContinuousOn d (Icc ly uy))
    (hσ : ContinuousOn σ (Icc l u)) (hσpos : ∀ z ∈ Icc l u, 0 < σ z)
    (hN : ∀ z ∈ Icc l u, deriv f z * σ z = 1)
    (hRange : ∀ᵐ ω ∂P, ∀ s ≤ τ ω, S.path s ω ∈ Icc l u)
    {t : ℝ≥0} (ht : 0 < t) :
    let E := {ω | t ≤ τ ω ∧ t ≤ υ ω ∧ lower ω t < upper ω t ∧ S.path t ω = Y.path t ω}
    ((∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → lower ω s = Y.path s ω) → P E = 0) ∧
      ((∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → upper ω s = Y.path s ω) → P E = 0) := by
  obtain ⟨KX,hX⟩ := S.unitNoiseMovingIncrementBound_of_C2 f hf hb hσ hN hRange
  have hYJ : ∀ᵐ ω ∂P, ∀ s ≤ υ ω, Y.path s ω ∈ Icc ly uy := by
    filter_upwards [Y.lower_bound,Y.upper_bound] with ω hL hU s hs
    exact ⟨hL s hs,hU s hs⟩
  obtain ⟨KY,hY⟩ := Y.unitNoiseMovingIncrementBound_of_C2 f hf hd (hσ.mono hJ)
    (fun z hz => hN z (hJ hz)) hYJ
  have hD (z : ℝ) (hz : z ∈ Icc l u) : 0 < deriv f z := by
    apply pos_of_mul_pos_left _ (hσpos z hz).le
    rw [hN z hz]
    exact zero_lt_one
  have hMono : MonotoneOn f (Icc l u) :=
    (strictMonoOn_of_deriv_pos (convex_Icc l u) hf.continuous.continuousOn
      (fun z hz => hD z (interior_subset hz))).monotoneOn
  have hYrange := hYJ.mono fun _ h s hs => hJ (h s hs)
  have hFree := movingWalls_unitNoiseSuffix_on_interior Y f hY ht
  let E : Set Ω := {ω | t ≤ τ ω ∧ t ≤ υ ω ∧ lower ω t < upper ω t ∧ S.path t ω = Y.path t ω}
  let Eint : Set Ω := {ω | t ≤ τ ω ∧ t ≤ υ ω ∧ lower ω t < upper ω t ∧
    S.path t ω = Y.path t ω ∧ Y.path t ω ∈ Ioo ly uy}
  have hEndpoint (e : ℝ) : P {ω | t ≤ υ ω ∧ Y.path t ω = e} = 0 :=
    Y.fixedTime_null_of_C2_unitNoise f hf hd (hσ.mono hJ) (fun z hz => hσpos z (hJ hz))
      (fun z hz => hN z (hJ hz)) hlyuy ht e
  have hSubset : E ≤ᵐ[P] Eint ∪ {ω | t ≤ υ ω ∧ Y.path t ω = ly} ∪
      {ω | t ≤ υ ω ∧ Y.path t ω = uy} := by
    filter_upwards [hYJ] with ω hYω hω
    have htY : t ≤ υ ω := hω.2.1
    obtain ⟨hL,hU⟩ := hYω t htY
    rcases lt_or_eq_of_le hL with hLt | hLe
    · rcases lt_or_eq_of_le hU with hUt | hUe
      · exact Or.inl (Or.inl ⟨hω.1,htY,hω.2.2.1,hω.2.2.2,hLt,hUt⟩)
      · exact Or.inr ⟨htY,hUe⟩
    · exact Or.inl (Or.inr ⟨htY,hLe.symm⟩)
  have hLift (h : P Eint = 0) : P E = 0 :=
    measure_mono_null_ae hSubset (measure_union_null (measure_union_null h (hEndpoint ly)) (hEndpoint uy))
  exact ⟨fun hWall => hLift (S.fixedTime_movingLower_null_of_unitNoise_suffix hC Y.path hInd f hMono
      (fun z hz => (hD z hz).le) hRange hYrange hX ht (fun ω => Y.path t ω ∈ Ioo ly uy) hFree hWall),
    fun hWall => hLift (S.fixedTime_movingUpper_null_of_unitNoise_suffix hC Y.path hInd f hMono
      (fun z hz => (hD z hz).le) hRange hYrange hX ht (fun ω => Y.path t ω ∈ Ioo ly uy) hFree hWall)⟩

end ReflectedWall

section CompactDiffusion

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B C : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {hC : IsBrownianReal C P}
  {ℱ : Filtration ℝ≥0 m} {hBa : StronglyAdapted ℱ B} {hCa : StronglyAdapted ℱ C}
  {hindB : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {hindC : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => C t ω - C s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {τ υ : Ω → ℝ≥0} {lower upper : Ω → C(ℝ≥0,ℝ)}
  (S : ReflectedPrefixEquation P B hB ℱ hBa hindB (fun z => Real.sqrt (2*a z)) b lower upper τ)
  (Y : UnreflectedPrefixEquation P C hC ℱ hCa hindC (fun z => Real.sqrt (2*a z))
    (fun z => deriv a z-b z) υ)
  (hInd : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)

/-- An actual unreflected wall can use a closed noise chart shared with
the reflected coordinate. Its own prefix has literal zero Stieltjes pushes. -/
theorem ReflectedPrefixEquation.fixedTime_unreflectedWallContact_null_of_C2
    {d : ℝ → ℝ}
    (Y₁ : UnreflectedPrefixEquation P C hC ℱ hCa hindC (fun z => Real.sqrt (2*a z)) d υ)
    (hInd' : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)
    {l u : ℝ} (hlu : l < u)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hb : ContinuousOn b (Icc l u)) (hd : ContinuousOn d (Icc l u))
    (hσ : ContinuousOn (fun z => Real.sqrt (2*a z)) (Icc l u))
    (hσpos : ∀ z ∈ Icc l u, 0 < Real.sqrt (2*a z))
    (hN : ∀ z ∈ Icc l u, deriv f z * Real.sqrt (2*a z) = 1)
    (hRange : ∀ᵐ ω ∂P, ∀ s ≤ τ ω, S.path s ω ∈ Icc l u)
    (hYrange : ∀ᵐ ω ∂P, ∀ s ≤ υ ω, Y₁.path s ω ∈ Icc l u)
    {t : ℝ≥0} (ht : 0 < t) :
    let E := {ω | t ≤ τ ω ∧ t ≤ υ ω ∧ lower ω t < upper ω t ∧ S.path t ω = Y₁.path t ω}
    ((∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → lower ω s = Y₁.path s ω) → P E = 0) ∧
      ((∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → upper ω s = Y₁.path s ω) → P E = 0) := by
  let lo := compactScalarOneWall (Ω := Ω) true l u
  let hi := compactScalarOneWall (Ω := Ω) false l u
  let Y' := Y₁.toTwoWall lo hi (hYrange.mono fun _ h s hs => (h s hs).1)
    (hYrange.mono fun _ h s hs => (h s hs).2)
  exact S.fixedTime_reflectedWallContact_null_of_C2 Y' hInd' hlu Subset.rfl f hf hb hd hσ hσpos hN hRange ht

include hInd in
/-- Under (R) there is no atom at a moving-wall contact at any positive
deterministic time in the actual compact interior prefixes. The two
alternatives apply according to which wall the supplied dual chart represents. -/
theorem ReflectedPrefixEquation.fixedTime_dualWallContact_null_of_regular
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c l u : ℝ} (hc : c ∈ I) (hlu : l < u) (hI : Icc l u ⊆ I)
    (hRange : ∀ᵐ ω ∂P, ∀ s ≤ τ ω, S.path s ω ∈ Icc l u)
    (hYrange : ∀ᵐ ω ∂P, ∀ s ≤ υ ω, Y.path s ω ∈ Icc l u)
    {t : ℝ≥0} (ht : 0 < t) :
    let E := {ω | t ≤ τ ω ∧ t ≤ υ ω ∧ lower ω t < upper ω t ∧ S.path t ω = Y.path t ω}
    ((∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → lower ω s = Y.path s ω) → P E = 0) ∧
      ((∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → upper ω s = Y.path s ω) → P E = 0) := by
  obtain ⟨f,hf,_,_,hEq⟩ :=
    exists_scalar_C2_segment_extension R.isOpen (R.lampertiPrimitive_contDiffOn hc) hlu.le hI
  have hNorm (z : ℝ) (hz : z ∈ Icc l u) : deriv f z * Real.sqrt (2*a z) = 1 := by
    rw [(hEq z hz).deriv_eq]
    exact R.lampertiPrimitive_normalizes_noise hc (hI hz)
  have hσ : ContinuousOn (fun z => Real.sqrt (2*a z)) (Icc l u) :=
    (continuousOn_const.mul (R.diffusion.continuousOn.mono hI)).sqrt
  exact S.fixedTime_unreflectedWallContact_null_of_C2 Y hInd hlu f hf (R.drift.mono hI) (R.dual.drift.mono hI)
    hσ (fun z hz => Real.sqrt_pos_of_pos (mul_pos (by norm_num) (R.positive z (hI hz))))
    hNorm hRange hYrange ht

end CompactDiffusion

section PhysicalWall

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 m} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {τ : Ω → ℝ≥0} {lower upper : Ω → C(ℝ≥0,ℝ)}
  (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper τ)

/-- A regular reflecting endpoint carries no fixed-time atom on the live
prefix when the opposite wall is moving and strictly separated. -/
theorem ReflectedPrefixEquation.fixedTime_compactEndpoint_null_of_C2 {l u : ℝ}
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hb : ContinuousOn b (Icc l u)) (hσ : ContinuousOn σ (Icc l u))
    (hσpos : ∀ z ∈ Icc l u, 0 < σ z)
    (hN : ∀ z ∈ Icc l u, deriv f z * σ z = 1)
    (hRange : ∀ᵐ ω ∂P, ∀ s ≤ τ ω, S.path s ω ∈ Icc l u)
    {t : ℝ≥0} (ht : 0 < t) :
    P {ω | t ≤ τ ω ∧ lower ω t = l ∧ lower ω t < upper ω t ∧ S.path t ω = l} = 0 ∧
    P {ω | t ≤ τ ω ∧ upper ω t = u ∧ lower ω t < upper ω t ∧ S.path t ω = u} = 0 := by
  obtain ⟨K,hRep⟩ := S.unitNoiseMovingIncrementBound_of_C2 f hf hb hσ hN hRange
  have hD (z : ℝ) (hz : z ∈ Icc l u) : 0 < deriv f z := by
    apply pos_of_mul_pos_left _ (hσpos z hz).le
    rw [hN z hz]
    exact zero_lt_one
  have hMono : MonotoneOn f (Icc l u) :=
    (strictMonoOn_of_deriv_pos (convex_Icc l u) hf.continuous.continuousOn
      (fun z hz => hD z (interior_subset hz))).monotoneOn
  constructor
  · apply terminal_event_null_of_upper_bound hB t K
    filter_upwards [hRep,hRange,S.continuous_path,S.upper_contact] with ω hX hXR hXc hU hA
    obtain ⟨htX,htL,hSep,hEq⟩ := hA
    have hgt : 0 < upper ω t-S.path t ω := by
      rw [hEq,← htL]
      exact sub_pos.mpr hSep
    obtain ⟨ε,hε,hεt,hSuffix⟩ := terminal_positive_suffix ((upper ω).continuous.sub hXc) ht hgt
    refine ⟨ε,hε,hεt,fun d _ hd => ?_⟩
    let s := t-d
    have hst : s ≤ t := tsub_le_self
    have hlen : (t:ℝ)-(s:ℝ) = (d:ℝ) := by
      rw [show (s:ℝ) = (t:ℝ)-(d:ℝ) from NNReal.coe_sub (hd.le.trans hεt)]
      ring
    have hU₀ : (∫ v in Ioc s t,deriv f (S.path v ω) ∂(S.upperPush ω).measure) = 0 :=
      weightedPush_integral_eq_zero_of_away _ (S.path · ω) (upper ω) _ htX hU
        (fun r hr => ne_of_lt (sub_pos.mp (hSuffix d hd r ⟨hr.1.le,hr.2⟩)))
    have hL₀ : 0 ≤ ∫ v in Ioc s t,deriv f (S.path v ω) ∂(S.lowerPush ω).measure :=
      setIntegral_nonneg measurableSet_Ioc (fun r hr => (hD _ (hXR r (hr.2.trans htX))).le)
    have hsX := hst.trans htX
    have hF : f (S.path t ω) ≤ f (S.path s ω) :=
      hMono (hXR t htX) (hXR s hsX) (hEq.symm ▸ (hXR s hsX).1)
    have hX' := (abs_le.mp (hX s t hst htX)).1
    rw [hU₀,add_zero,hlen] at hX'
    linarith only [hX',hL₀,hF]
  · apply terminal_event_null_of_upper_bound hB.neg t K
    filter_upwards [hRep,hRange,S.continuous_path,S.lower_contact] with ω hX hXR hXc hL hA
    obtain ⟨htX,htU,hSep,hEq⟩ := hA
    have hgt : 0 < S.path t ω-lower ω t := by
      rw [hEq,← htU]
      exact sub_pos.mpr hSep
    obtain ⟨ε,hε,hεt,hSuffix⟩ := terminal_positive_suffix (hXc.sub (lower ω).continuous) ht hgt
    refine ⟨ε,hε,hεt,fun d _ hd => ?_⟩
    let s := t-d
    have hst : s ≤ t := tsub_le_self
    have hlen : (t:ℝ)-(s:ℝ) = (d:ℝ) := by
      rw [show (s:ℝ) = (t:ℝ)-(d:ℝ) from NNReal.coe_sub (hd.le.trans hεt)]
      ring
    have hL₀ : (∫ v in Ioc s t,deriv f (S.path v ω) ∂(S.lowerPush ω).measure) = 0 :=
      weightedPush_integral_eq_zero_of_away _ (S.path · ω) (lower ω) _ htX hL
        (fun r hr => ne_of_gt (sub_pos.mp (hSuffix d hd r ⟨hr.1.le,hr.2⟩)))
    have hU₀ : 0 ≤ ∫ v in Ioc s t,deriv f (S.path v ω) ∂(S.upperPush ω).measure :=
      setIntegral_nonneg measurableSet_Ioc (fun r hr => (hD _ (hXR r (hr.2.trans htX))).le)
    have hsX := hst.trans htX
    have hF : f (S.path s ω) ≤ f (S.path t ω) :=
      hMono (hXR s hsX) (hXR t htX) (hEq.symm ▸ (hXR s hsX).2)
    have hX' := (abs_le.mp (hX s t hst htX)).2
    rw [hL₀,sub_zero,hlen] at hX'
    change -B t ω - (-B s ω) ≤ (K:ℝ)*(d:ℝ)
    linarith only [hX',hU₀,hF]

end PhysicalWall

section BCPlus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 m} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {τ : Ω → ℝ≥0} {lower upper : Ω → C(ℝ≥0,ℝ)}
  (S : ReflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b lower upper τ)

/-- The finite regular physical endpoint in (BC+) is atomless at a
positive deterministic live observation with a separated opposing wall. -/
theorem ReflectedPrefixEquation.fixedTime_physicalWall_null_of_bcPlus {l u : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (isLower : Bool) (hlu : l < u)
    (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hdom : Icc l u \ {if isLower then l else u} ⊆ I)
    (hRange : ∀ᵐ ω ∂P, ∀ s ≤ τ ω, S.path s ω ∈ Icc l u)
    {t : ℝ≥0} (ht : 0 < t) :
    P {ω | t ≤ τ ω ∧ (if isLower then lower ω t = l else upper ω t = u) ∧
      lower ω t < upper ω t ∧ S.path t ω = (if isLower then l else u)} = 0 := by
  obtain ⟨f,hf,hN⟩ := D.exists_C2_unitNoise_on_compact R isLower hlu hdom
  have hC := D.continuousOn_compact R hdom
  have hσ : ContinuousOn (fun z => Real.sqrt (2*a z)) (Icc l u) :=
    (continuousOn_const.mul hC.1).sqrt
  have hσpos (z : ℝ) (hz : z ∈ Icc l u) : 0 < Real.sqrt (2*a z) :=
    Real.sqrt_pos_of_pos (mul_pos (by norm_num) (D.positive_on_compact R hdom z hz))
  have hAtom := S.fixedTime_compactEndpoint_null_of_C2 f hf hC.2 hσ hσpos hN hRange ht
  cases isLower
  · simpa using hAtom.2
  · simpa using hAtom.1

section ReflectedDual

variable {C : ℝ≥0 → Ω → ℝ} {hC : IsBrownianReal C P} {hCa : StronglyAdapted ℱ C}
  {hindC : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => C t ω - C s ω) inferInstance) (ℱ s) P}
  {d : ℝ → ℝ} {υ : Ω → ℝ≥0} {ly uy : ℝ}
  (Y : ReflectedPrefixEquation P C hC ℱ hCa hindC (fun z => Real.sqrt (2*a z)) d
    (compactScalarOneWall true ly uy) (compactScalarOneWall false ly uy) υ)
  (hInd : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)

include hInd in
/-- On the closed (BC+) chart both source coordinates admit the same
unit-noise test. An actual reflected autonomous wall with continuous drift
on its smaller chart has no contact atom at a live deterministic observation. -/
theorem ReflectedPrefixEquation.fixedTime_reflectedWallContact_null_of_bcPlus
    {l u : ℝ} (R : ScalarDiffusionRegularOn a b I) (isLower : Bool) (hlu : l < u)
    (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hdom : Icc l u \ {if isLower then l else u} ⊆ I)
    (hlyuy : ly < uy) (hJ : Icc ly uy ⊆ Icc l u) (hd : ContinuousOn d (Icc ly uy))
    (hRange : ∀ᵐ ω ∂P, ∀ s ≤ τ ω, S.path s ω ∈ Icc l u)
    {t : ℝ≥0} (ht : 0 < t) :
    let E := {ω | t ≤ τ ω ∧ t ≤ υ ω ∧ lower ω t < upper ω t ∧ S.path t ω = Y.path t ω}
    ((∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → lower ω s = Y.path s ω) → P E = 0) ∧
      ((∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → upper ω s = Y.path s ω) → P E = 0) := by
  obtain ⟨f,hf,hN⟩ := D.exists_C2_unitNoise_on_compact R isLower hlu hdom
  have hC0 := D.continuousOn_compact R hdom
  have hσ : ContinuousOn (fun z => Real.sqrt (2*a z)) (Icc l u) :=
    (continuousOn_const.mul hC0.1).sqrt
  have hσpos (z : ℝ) (hz : z ∈ Icc l u) : 0 < Real.sqrt (2*a z) :=
    Real.sqrt_pos_of_pos (mul_pos (by norm_num) (D.positive_on_compact R hdom z hz))
  exact S.fixedTime_reflectedWallContact_null_of_C2 Y hInd hlyuy hJ f hf hC0.2 hd hσ hσpos hN hRange ht

include hInd in
/-- Apply regular-wall noncontact to the actual one-wall autonomous
prefix, using its known opposite compact cutoff as the unused wall. -/
theorem ReflectedPrefixEquation.fixedTime_oneWallContact_null_of_bcPlus
    {side : Bool}
    (Y₀ : OneWallPrefixEquation P C hC ℱ hCa hindC (fun z => Real.sqrt (2*a z)) d
      side (compactScalarOneWall side ly uy) υ)
    (hY : ∀ᵐ ω ∂P, ∀ s ≤ υ ω, Y₀.path s ω ∈ Icc ly uy)
    {l u : ℝ} (R : ScalarDiffusionRegularOn a b I) (isLower : Bool) (hlu : l < u)
    (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hdom : Icc l u \ {if isLower then l else u} ⊆ I)
    (hlyuy : ly < uy) (hJ : Icc ly uy ⊆ Icc l u) (hd : ContinuousOn d (Icc ly uy))
    (hRange : ∀ᵐ ω ∂P, ∀ s ≤ τ ω, S.path s ω ∈ Icc l u)
    {t : ℝ≥0} (ht : 0 < t) :
    let E := {ω | t ≤ τ ω ∧ t ≤ υ ω ∧ lower ω t < upper ω t ∧ S.path t ω = Y₀.path t ω}
    ((∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → lower ω s = Y₀.path s ω) → P E = 0) ∧
      ((∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → upper ω s = Y₀.path s ω) → P E = 0) := by
  let lo : Ω → C(ℝ≥0,ℝ) := compactScalarOneWall true ly uy
  let hi : Ω → C(ℝ≥0,ℝ) := compactScalarOneWall false ly uy
  have hlo : ∀ᵐ ω ∂P, ∀ s, s ≤ υ ω → lo ω s ≤ Y₀.path s ω :=
    hY.mono fun _ h s hs => (h s hs).1
  have hhi : ∀ᵐ ω ∂P, ∀ s, s ≤ υ ω → Y₀.path s ω ≤ hi ω s :=
    hY.mono fun _ h s hs => (h s hs).2
  let Y' := Y₀.toTwoWall lo hi hlo hhi
  have hY' : Y'.path = Y₀.path := Y₀.toTwoWall_path lo hi hlo hhi
  cases side
  all_goals
    have h := S.fixedTime_reflectedWallContact_null_of_bcPlus Y' hInd R isLower hlu D hdom
      hlyuy hJ hd hRange ht
    simpa only [hY'] using h

end ReflectedDual

/-- The common coefficient extension through two finite regular endpoints
supplies one unit-noise test on the entire literal closed interval. -/
theorem scalarTwoRegularUnitNoise_data {l u : ℝ} (E : ScalarTwoRegularExtension a b l u) :
    ContinuousOn b (Icc l u) ∧
      ContinuousOn (fun z => Real.sqrt (2*a z)) (Icc l u) ∧
      (∀ z ∈ Icc l u, 0 < Real.sqrt (2*a z)) ∧
      ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧
        ∀ z ∈ Icc l u, deriv f z * Real.sqrt (2*a z) = 1 := by
  have ha : ContinuousOn a (Icc l u) := (E.regular.diffusion.continuousOn.mono (subset_univ _)).congr
    (fun _ hz => (E.diffusion_eq hz).symm)
  have hb : ContinuousOn b (Icc l u) := (E.regular.drift.mono (subset_univ _)).congr
    (fun _ hz => (E.drift_eq hz).symm)
  refine ⟨hb,(continuousOn_const.mul ha).sqrt,?_,scalarLampertiPrimitive E.diffusion l,?_,?_⟩
  · intro z hz
    rw [← E.diffusion_eq hz]
    exact Real.sqrt_pos_of_pos (mul_pos (by norm_num) (E.regular.positive z (mem_univ _)))
  · exact contDiffOn_univ.mp (E.regular.lampertiPrimitive_contDiffOn (mem_univ l))
  · intro z hz
    rw [← E.diffusion_eq hz]
    exact E.regular.lampertiPrimitive_normalizes_noise (mem_univ l) (mem_univ z)

/-- Both regular physical endpoints are atomless on the full closed
(BC+) comparison chart, with a moving opposing wall when present. -/
theorem ReflectedPrefixEquation.fixedTime_bothPhysicalWalls_null_of_bcPlus {l u : ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (hRange : ∀ᵐ ω ∂P, ∀ s ≤ τ ω, S.path s ω ∈ Icc l u)
    {t : ℝ≥0} (ht : 0 < t) :
    P {ω | t ≤ τ ω ∧ lower ω t = l ∧ lower ω t < upper ω t ∧ S.path t ω = l} = 0 ∧
    P {ω | t ≤ τ ω ∧ upper ω t = u ∧ lower ω t < upper ω t ∧ S.path t ω = u} = 0 := by
  obtain ⟨E⟩ := exists_scalarTwoRegularExtension_of_bcPlus R hlu Dₗ Dᵤ
  obtain ⟨hb,hσ,hσpos,f,hf,hN⟩ := scalarTwoRegularUnitNoise_data E
  exact S.fixedTime_compactEndpoint_null_of_C2 f hf hb hσ hσpos hN hRange ht

section UnreflectedDual

variable {C : ℝ≥0 → Ω → ℝ} {hC : IsBrownianReal C P} {hCa : StronglyAdapted ℱ C}
  {hindC : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => C t ω - C s ω) inferInstance) (ℱ s) P}
  {d : ℝ → ℝ} {υ : Ω → ℝ≥0}
  (Y : UnreflectedPrefixEquation P C hC ℱ hCa hindC (fun z => Real.sqrt (2*a z)) d υ)
  (hInd : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)

include hInd in
/-- In the two-regular-wall comparison of Proposition 5.6, the
autonomous unreflected wall and the reflected coordinate have no
contact atom at each positive deterministic live observation. -/
theorem ReflectedPrefixEquation.fixedTime_unreflectedWallContact_null_of_two_bcPlus {l u : ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (hd : ContinuousOn d (Icc l u))
    (hRange : ∀ᵐ ω ∂P, ∀ s ≤ τ ω, S.path s ω ∈ Icc l u)
    (hYrange : ∀ᵐ ω ∂P, ∀ s ≤ υ ω, Y.path s ω ∈ Icc l u)
    {t : ℝ≥0} (ht : 0 < t) :
    let E := {ω | t ≤ τ ω ∧ t ≤ υ ω ∧ lower ω t < upper ω t ∧ S.path t ω = Y.path t ω}
    ((∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → lower ω s = Y.path s ω) → P E = 0) ∧
      ((∀ᵐ ω ∂P, ∀ s, s ≤ τ ω → s ≤ υ ω → upper ω s = Y.path s ω) → P E = 0) := by
  obtain ⟨E⟩ := exists_scalarTwoRegularExtension_of_bcPlus R hlu Dₗ Dᵤ
  obtain ⟨hb,hσ,hσpos,f,hf,hN⟩ := scalarTwoRegularUnitNoise_data E
  exact S.fixedTime_unreflectedWallContact_null_of_C2 Y hInd hlu f hf hb hd hσ hσpos hN hRange hYrange ht

end UnreflectedDual

end BCPlus

end InterlacingDiffusions.Stochastic
