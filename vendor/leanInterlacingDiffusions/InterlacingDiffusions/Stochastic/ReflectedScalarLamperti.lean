module

public import InterlacingDiffusions.Stochastic.ReflectedScalarAtomBound
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixExtension
public import InterlacingDiffusions.Stochastic.ScalarItoFiniteVariationLocal
public import LaguerreEvolution.Internal.BoundedItoPrefixLocality
public import LaguerreEvolution.Internal.ContinuousBoundedBrownianItoFormula
import Mathlib.Tactic

/-! Actual scalar reflected Itô in a unit-noise coordinate. The signed
Stieltjes terms are evaluated on the actual wall contact measures. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- On an actual wall-contact measure the Stieltjes integral of a state
function is its wall value times the normalized push on the prefix. -/
theorem wall_integral_eq_push
    (k : StieltjesFunction ℝ≥0) (X Y : ℝ≥0 → ℝ) (g : ℝ → ℝ)
    (e : ℝ) {T τ : ℝ≥0} (hT : T ≤ τ) (hk0 : k 0 = 0)
    (hX : ∀ v ≤ τ, Y v = X v)
    (hc : ∀ᵐ v ∂k.measure.restrict (Iic τ), X v = e) :
    (∫ v in Icc 0 T, g (Y v) ∂k.measure) = g e * k T := by
  have hContact : ∀ᵐ v ∂k.measure.restrict (Icc 0 T), X v = e :=
    ae_restrict_of_ae_restrict_of_subset (fun _ hv => hv.2.trans hT) hc
  have hEq : (fun v => g (Y v)) =ᵐ[k.measure.restrict (Icc 0 T)] fun _ => g e := by
    filter_upwards [hContact, ae_restrict_mem measurableSet_Icc] with v hv hm
    rw [hX v (hm.2.trans hT), hv]
  have hk : 0 ≤ k T := hk0 ▸ k.mono bot_le
  rw [integral_congr_ae hEq, integral_const, Measure.real, Measure.restrict_apply_univ,
    k.measure_Icc, leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => bot_le), hk0,
    sub_zero, ENNReal.toReal_ofReal hk, smul_eq_mul, mul_comm]

section MovingWalls

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 m}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u : ℝ} {τ : Ω → ℝ≥0}
  {lower upper : Ω → C(ℝ≥0, ℝ)}
  (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper τ)

set_option maxHeartbeats 800000 in
/-- Scalar reflected Itô in a coordinate with unit noise on the compact
range. The two weighted Stieltjes terms retain their moving contacts. -/
theorem ReflectedPrefixEquation.unitNoiseMovingIncrementBound_of_C2
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hb : ContinuousOn b (Icc l u)) (hσ : ContinuousOn σ (Icc l u))
    (hNorm : ∀ x ∈ Icc l u, deriv f x * σ x = 1)
    (hRange : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, S.path t ω ∈ Icc l u) :
    ∃ K : ℝ≥0, ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → t ≤ τ ω →
      |f (S.path t ω) - f (S.path s ω) - (B t ω - B s ω) -
        (∫ v in Ioc s t, deriv f (S.path v ω) ∂(S.lowerPush ω).measure) +
        (∫ v in Ioc s t, deriv f (S.path v ω) ∂(S.upperPush ω).measure)|
        ≤ (K : ℝ) * ((t : ℝ) - (s : ℝ)) := by
  let X := S.auxiliaryPath
  have hXc := S.auxiliaryPath_continuous
  have hXa := S.auxiliaryPath_adapted
  have hdf : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hddf : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  let Gen (z : ℝ) := deriv f z * b z + (1 / 2 : ℝ) * iteratedDeriv 2 f z * σ z ^ 2
  have hGen : ContinuousOn Gen (Icc l u) :=
    (hdf.continuousOn.mul hb).add ((continuousOn_const.mul hddf.continuousOn).mul (hσ.pow 2))
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hGen
  let K : ℝ≥0 := R.toNNReal
  let W : ℝ≥0 → Ω → ℝ := fun t ω => deriv f (X t ω) * S.noise t ω
  let W₁ : ℝ≥0 → Ω → ℝ := fun t ω => realAmplitudeClip 1 (W t ω)
  have hWa : StronglyAdapted ℱ W := fun t =>
    (hdf.comp_stronglyMeasurable (hXa t)).mul (S.noise_adapted t)
  have hWc : ∀ᵐ ω ∂P, Continuous (W · ω) := by
    filter_upwards [hXc, S.noise_continuous] with ω hX hN
    exact (hdf.comp hX).mul hN
  have hW₁a : StronglyAdapted ℱ W₁ := fun t =>
    (realAmplitudeClip_continuous 1).comp_stronglyMeasurable (hWa t)
  have hW₁c : ∀ᵐ ω ∂P, Continuous (W₁ · ω) :=
    hWc.mono fun _ hc => (realAmplitudeClip_continuous 1).comp hc
  have hW₁b : ∀ᵐ ω ∂P, ∀ t, ‖W₁ t ω‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun ω t => by simpa only [Nat.cast_one] using realAmplitudeClip_bound 1 (W t ω)
  obtain ⟨J, _, _, ⟨G, hG, hGprefix⟩, hIto⟩ := scalar_ito_C2_finiteVariation_continuous
    hB ℱ hBa hind X S.drift S.noise hXa hXc S.drift_integrable S.noise_adapted
    S.noise_continuous S.lowerPush S.upperPush S.continuous_lower S.continuous_upper
    S.lower_zero S.upper_zero S.regulator_adapted S.toPrefixSolution.integral_equation f hf
  let V : ℝ≥0 → Ω → ℝ := fun _ _ => 1
  have hVa : StronglyAdapted ℱ V := fun _ => stronglyMeasurable_const
  have hVc : ∀ᵐ ω ∂P, Continuous (V · ω) := Eventually.of_forall fun _ => continuous_const
  have hVb : ∀ᵐ ω ∂P, ∀ t, ‖V t ω‖ ≤ (1 : ℝ) := Eventually.of_forall fun _ _ => by simp [V]
  obtain ⟨N, _, _, hNc, _, hNI, hNformula⟩ := brownian_ito_C2_bounded_continuous
    hB ℱ hBa hind (fun z : ℝ => z) (by fun_prop) 1 0
    (by intro z; simp) (by intro z; simp [iteratedDeriv_succ])
  have hNI' : ∀ T, ∃ L : predictableL2Closure ℱ P,
      (L.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand V T ∧
      N T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind L := by
    simpa only [V, deriv_id''] using hNI
  have hN : ∀ᵐ ω ∂P, ∀ t, N t ω = B t ω - B 0 ω := by
    filter_upwards [hNformula] with ω hn t
    have h := hn t
    simp [iteratedDeriv_succ] at h
    exact h.symm
  have hloc := bounded_ito_versions_prefix_locality_continuous hB.toIsPreBrownianReal ℱ hBa hind
    W₁ V hW₁a hVa hW₁c hVc 1 1 hW₁b hVb
    (G 1) N (hG 1).2.2.1 hNc (hG 1).2.2.2.2 hNI'
  refine ⟨K, ?_⟩
  filter_upwards [S.auxiliaryPath_prefix, S.drift_prefix, S.noise_prefix,
    hRange, S.continuous_path, S.drift_continuous, S.noise_continuous,
    hXc, hN, hloc, hIto, hGprefix]
    with ω hX hD hNoise hMem hPathC hDc hNc' hYc hNω hLoc hEq hGω
  intro s t hst ht
  have hW (v : ℝ≥0) (hv : v ≤ τ ω) : W v ω = 1 := by
    change deriv f (S.auxiliaryPath v ω) * S.noise v ω = 1
    rw [hX v hv, hNoise v hv]
    exact hNorm _ (hMem v hv)
  have hBrown (v : ℝ≥0) (hv : v ≤ τ ω) : J v ω = B v ω - B 0 ω := by
    calc
      _ = G 1 v ω := hGω (τ ω) 1 (fun r hr => by
        simp only [Nat.cast_one, ← show W r ω = deriv f (X r ω) * S.noise r ω from rfl,
          hW r hr, norm_one, le_refl]) v hv
      _ = N v ω := hLoc (τ ω) (fun r hr => by
        change realAmplitudeClip 1 (W r ω) = 1
        rw [hW r hr]
        exact realAmplitudeClip_eq_of_bound 1 1 (by simp)) v hv
      _ = _ := hNω v
  let H (r : ℝ) := deriv f (X r.toNNReal ω) * S.drift r.toNNReal ω +
    (1 / 2 : ℝ) * (iteratedDeriv 2 f (X r.toNNReal ω) * S.noise r.toNNReal ω ^ 2)
  have hAc : Continuous (fun r : ℝ => deriv f (X r.toNNReal ω) * S.drift r.toNNReal ω) :=
    ((hdf.comp hYc).mul hDc).comp continuous_real_toNNReal
  have hQc : Continuous (fun r : ℝ => iteratedDeriv 2 f (X r.toNNReal ω) * S.noise r.toNNReal ω ^ 2) :=
    ((hddf.comp hYc).mul (hNc'.pow 2)).comp continuous_real_toNNReal
  have hHc : Continuous H := hAc.add (continuous_const.mul hQc)
  have hSplit (v : ℝ≥0) :
      (∫ r in (0 : ℝ)..(v : ℝ), H r) =
      (∫ r in Ioc (0 : ℝ) (v : ℝ), deriv f (X r.toNNReal ω) * S.drift r.toNNReal ω) +
        (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (v : ℝ),
          iteratedDeriv 2 f (X r.toNNReal ω) * S.noise r.toNNReal ω ^ 2 := by
    dsimp only [H]
    rw [intervalIntegral.integral_add (hAc.intervalIntegrable _ _)
      ((hQc.const_mul (1 / 2 : ℝ)).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_of_le v.coe_nonneg]
  let g (v : ℝ≥0) := deriv f (S.path v ω)
  have hg : Continuous g := hdf.comp hPathC
  have hPath (v : ℝ≥0) (hv : v ≤ τ ω) :
      f (S.path v ω) - f (X 0 ω) = B v ω - B 0 ω + (∫ r in (0 : ℝ)..(v : ℝ), H r) +
        (∫ r in Icc 0 v, g r ∂(S.lowerPush ω).measure) -
        (∫ r in Icc 0 v, g r ∂(S.upperPush ω).measure) := by
    have he (k : StieltjesFunction ℝ≥0) :
        (∫ r in Icc 0 v, deriv f (X r ω) ∂k.measure) = ∫ r in Icc 0 v, g r ∂k.measure := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr
      change deriv f (S.auxiliaryPath r ω) = deriv f (S.path r ω)
      rw [hX r (hr.2.trans hv)]
    have h := hEq v
    have hXv : X v ω = S.path v ω := hX v hv
    rw [hXv,hBrown v hv,he (S.lowerPush ω),he (S.upperPush ω)] at h
    rw [hSplit]
    linarith only [h]
  have hPush (k : StieltjesFunction ℝ≥0) :
      (∫ r in Icc 0 t, g r ∂k.measure) =
        (∫ r in Icc 0 s, g r ∂k.measure) + (∫ r in Ioc s t, g r ∂k.measure) := by
    have hI (a b : ℝ≥0) : IntegrableOn g (Icc a b) k.measure :=
      hg.continuousOn.integrableOn_compact isCompact_Icc
    rw [← Icc_union_Ioc_eq_Icc (show (0:ℝ≥0) ≤ s from bot_le) hst]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ ha hb => not_lt_of_ge ha.2 hb.1) measurableSet_Ioc
      (hI 0 s) ((hI s t).mono_set Ioc_subset_Icc_self)
  have hInc : f (S.path t ω) - f (S.path s ω) - (B t ω - B s ω) -
      (∫ r in Ioc s t, g r ∂(S.lowerPush ω).measure) +
      (∫ r in Ioc s t, g r ∂(S.upperPush ω).measure) = ∫ r in (s : ℝ)..(t : ℝ), H r := by
    rw [← intervalIntegral.integral_interval_sub_left (hHc.intervalIntegrable 0 t) (hHc.intervalIntegrable 0 s)]
    have hh₁ := hPath s (hst.trans ht)
    have hh₂ := hPath t ht
    rw [hPush (S.lowerPush ω),hPush (S.upperPush ω)] at hh₂
    linarith only [hh₁,hh₂]
  change |f (S.path t ω) - f (S.path s ω) - (B t ω - B s ω) -
    (∫ r in Ioc s t, g r ∂(S.lowerPush ω).measure) +
    (∫ r in Ioc s t, g r ∂(S.upperPush ω).measure)| ≤ _
  rw [hInc]
  have hBnd : ∀ r ∈ uIcc (s : ℝ) (t : ℝ), ‖H r‖ ≤ (K : ℝ) := by
    rw [uIcc_of_le (show (s : ℝ) ≤ (t : ℝ) from hst)]
    intro r hr
    have hv := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    have he : H r = Gen (S.path r.toNNReal ω) := by
      dsimp only [H, Gen]
      have hXr : X r.toNNReal ω = S.path r.toNNReal ω := hX r.toNNReal hv
      rw [hXr, hD r.toNNReal hv, hNoise r.toNNReal hv]
      ring
    rw [he]
    exact (hR _ (hMem r.toNNReal hv)).trans (Real.le_coe_toNNReal R)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun r hr => hBnd r (uIoc_subset_uIcc hr))
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (t : ℝ) from hst))] using h

end MovingWalls

section FixedWalls

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 m}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u : ℝ} {τ : Ω → ℝ≥0}
  (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b
    (compactScalarOneWall true l u) (compactScalarOneWall false l u) τ)

/-- Apply actual scalar finite-variation Itô and normalize the stochastic
term on the reflected prefix. Compact continuity supplies the drift bound. -/
theorem ReflectedPrefixEquation.unitNoiseIncrementBound_of_C2
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hb : ContinuousOn b (Icc l u)) (hσ : ContinuousOn σ (Icc l u))
    (hNorm : ∀ x ∈ Icc l u, deriv f x * σ x = 1) :
    ∃ K : ℝ≥0, S.UnitNoiseIncrementBound f K := by
  have hRange : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, S.path t ω ∈ Icc l u := by
    filter_upwards [S.lower_bound,S.upper_bound] with ω hL hU t ht
    exact ⟨hL t ht,hU t ht⟩
  obtain ⟨K,h⟩ := S.unitNoiseMovingIncrementBound_of_C2 f hf hb hσ hNorm hRange
  refine ⟨K,?_⟩
  filter_upwards [h,S.lower_contact,S.upper_contact] with ω hω hL hU s t hst ht
  have hEq (k : StieltjesFunction ℝ≥0) (e : ℝ)
      (hc : ∀ᵐ v ∂k.measure.restrict (Iic (τ ω)), S.path v ω = e) :
      (∫ v in Ioc s t, deriv f (S.path v ω) ∂k.measure) =
        deriv f e * (k t-k s) := by
    have hs : Ioc s t ⊆ Iic (τ ω) := fun _ hv => hv.2.trans ht
    have hC := ae_restrict_of_ae_restrict_of_subset hs hc
    have hC' : (fun v => deriv f (S.path v ω)) =ᵐ[k.measure.restrict (Ioc s t)]
        (fun _ => deriv f e) := hC.mono fun _ hv => congrArg (deriv f) hv
    rw [integral_congr_ae hC',integral_const,Measure.real,Measure.restrict_apply_univ,
      k.measure_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (k.mono hst)),smul_eq_mul,mul_comm]
  simpa only [hEq (S.lowerPush ω) l hL,hEq (S.upperPush ω) u hU] using hω s t hst ht

/-- At every positive fixed time the actual surviving reflected prefix has
no atom. The statement includes both walls of the compact carrier. -/
theorem ReflectedPrefixEquation.fixedTime_null_of_C2_unitNoise
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hb : ContinuousOn b (Icc l u)) (hσ : ContinuousOn σ (Icc l u))
    (hσpos : ∀ x ∈ Icc l u, 0 < σ x)
    (hNorm : ∀ x ∈ Icc l u, deriv f x * σ x = 1)
    (hlu : l < u) {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    P {ω | t ≤ τ ω ∧ S.path t ω = y} = 0 := by
  obtain ⟨K, hK⟩ := S.unitNoiseIncrementBound_of_C2 f hf hb hσ hNorm
  have hd (x : ℝ) (hx : x ∈ Icc l u) : 0 < deriv f x := by
    apply pos_of_mul_pos_left _ (hσpos x hx).le
    rw [hNorm x hx]
    exact zero_lt_one
  have hm : MonotoneOn f (Icc l u) :=
    (strictMonoOn_of_deriv_pos (convex_Icc l u) hf.continuous.continuousOn
      (fun z hz => hd z (interior_subset hz))).monotoneOn
  by_cases hy : y ∈ Icc l u
  · rcases lt_or_eq_of_le hy.1 with hly | hly
    · rcases lt_or_eq_of_le hy.2 with hyu | hyu
      · exact S.fixedTime_interior_null_of_unitNoise hB f hf.continuous.measurable K.coe_nonneg hK ht
          ⟨hly, hyu⟩
      · subst y
        exact S.fixedTime_upper_null_of_unitNoise hB f hm (hd u ⟨hlu.le, le_rfl⟩).le hK hlu ht
    · subst y
      exact S.fixedTime_lower_null_of_unitNoise hB f hm (hd l ⟨le_rfl, hlu.le⟩).le hK hlu ht
  · have hNull : ∀ᵐ ω ∂P, ¬(t ≤ τ ω ∧ S.path t ω = y) := by
      filter_upwards [S.lower_bound, S.upper_bound] with ω hl hu hEq
      apply hy
      rw [← hEq.2]
      exact ⟨hl t hEq.1, hu t hEq.1⟩
    simpa only [ae_iff, not_not] using hNull

end FixedWalls

end InterlacingDiffusions.Stochastic
