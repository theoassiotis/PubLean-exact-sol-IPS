module

public import InterlacingDiffusions.Stochastic.ReflectedScalarLamperti
public import InterlacingDiffusions.Reflection.WeightedStieltjesRegulator
public import InterlacingDiffusions.Analysis.ScalarLamperti
public import InterlacingDiffusions.Analysis.ScalarDiffusionC2Extension

/-! Exact normalization of the physical reflected equation on a compact
prefix. Both individual Stieltjes regulators keep their physical support. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

section MovingWalls

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 m}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u : ℝ} {τ : Ω → ℝ≥0}
  {lower upper : Ω → C(ℝ≥0, ℝ)}
  (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper τ)

/-- The exact unit-noise equation on the real moving-wall prefix, with
both original Stieltjes measures weighted by the coordinate derivative.
The Brownian increment comes from the same original driver. -/
theorem ReflectedPrefixEquation.unitNoiseMovingEquation_of_C2
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hNorm : ∀ x ∈ Icc l u, deriv f x * σ x = 1)
    (hRange : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, S.path t ω ∈ Icc l u) :
    ∀ᵐ ω ∂P, ∀ t ≤ τ ω,
      f (S.path t ω) - f (S.path 0 ω) = B t ω - B 0 ω +
        (∫ r in Ioc (0 : ℝ) (t : ℝ), deriv f (S.path r.toNNReal ω) * b (S.path r.toNNReal ω) +
          (1 / 2 : ℝ) * (iteratedDeriv 2 f (S.path r.toNNReal ω) * σ (S.path r.toNNReal ω)^2)) +
        Reflection.stieltjesPrimitive (S.lowerPush ω) (fun v => deriv f (S.path v ω)) t -
        Reflection.stieltjesPrimitive (S.upperPush ω) (fun v => deriv f (S.path v ω)) t := by
  let X := S.auxiliaryPath
  have hXc := S.auxiliaryPath_continuous
  have hXa := S.auxiliaryPath_adapted
  have hdf : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hddf : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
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
  filter_upwards [S.auxiliaryPath_prefix, S.drift_prefix, S.noise_prefix,
    hRange, S.drift_continuous, S.noise_continuous, hXc, hN, hloc, hIto, hGprefix]
    with ω hX hD hNoise hMem hDc hNc' hYc hNω hLoc hEq hGω
  intro t ht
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
  have hXeq (r : ℝ≥0) (hr : r ≤ τ ω) : X r ω = S.path r ω := hX r hr
  let β (z : ℝ) := deriv f z * b z + (1 / 2 : ℝ) * (iteratedDeriv 2 f z * σ z ^ 2)
  let A (r : ℝ) := deriv f (X r.toNNReal ω) * S.drift r.toNNReal ω
  let V₂ (r : ℝ) := iteratedDeriv 2 f (X r.toNNReal ω) * S.noise r.toNNReal ω ^ 2
  have hAc : Continuous A := ((hdf.comp hYc).mul hDc).comp continuous_real_toNNReal
  have hQc : Continuous V₂ := ((hddf.comp hYc).mul (hNc'.pow 2)).comp continuous_real_toNNReal
  have hGen : (∫ r in Ioc (0 : ℝ) (t : ℝ), β (S.path r.toNNReal ω)) =
      (∫ r in Ioc (0 : ℝ) (t : ℝ), A r) + (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (t : ℝ), V₂ r := by
    rw [← integral_const_mul,← integral_add (hAc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hQc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul (1 / 2 : ℝ))]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrt := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    change β (S.path r.toNNReal ω) = A r + (1/2 : ℝ) * V₂ r
    unfold β A V₂
    rw [hXeq _ hrt,hD _ hrt,hNoise _ hrt]
  have hPush (k : StieltjesFunction ℝ≥0) :
      (∫ r in Icc 0 t, deriv f (X r ω) ∂k.measure) =
        ∫ r in Icc 0 t, deriv f (S.path r ω) ∂k.measure := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    change deriv f (X r ω) = deriv f (S.path r ω)
    rw [hXeq r (hr.2.trans ht)]
  have hfT := hEq t
  rw [hXeq t ht,hXeq 0 zero_le,hBrown t ht,hPush (S.lowerPush ω),hPush (S.upperPush ω)] at hfT
  change f (S.path t ω)-f (S.path 0 ω) = B t ω-B 0 ω +
    (∫ r in Ioc (0 : ℝ) (t : ℝ), β (S.path r.toNNReal ω)) +
    Reflection.stieltjesPrimitive (S.lowerPush ω) (fun v => deriv f (S.path v ω)) t -
    Reflection.stieltjesPrimitive (S.upperPush ω) (fun v => deriv f (S.path v ω)) t
  rw [hGen,Reflection.stieltjesPrimitive,Reflection.stieltjesPrimitive]
  dsimp only [A,V₂]
  linarith only [hfT]

end MovingWalls

section PhysicalChart

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 m}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {l u c : ℝ} {τ : Ω → ℝ≥0}
  {lower upper : Ω → C(ℝ≥0,ℝ)}

/-- The exact physical Lamperti equation on a compact chart. The same
Brownian driver and each actual moving-wall regulator appear in it. -/
theorem ReflectedPrefixEquation.lampertiMovingEquation_of_regular
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b lower upper τ)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hlu : l ≤ u) (hSeg : Icc l u ⊆ I)
    (hRange : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, S.path t ω ∈ Icc l u) :
    ∀ᵐ ω ∂P, ∀ t ≤ τ ω,
      scalarLampertiPrimitive a c (S.path t ω) - scalarLampertiPrimitive a c (S.path 0 ω) =
        B t ω-B 0 ω +
        (∫ r in Ioc (0 : ℝ) (t : ℝ),
          scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) (S.path r.toNNReal ω)) +
        Reflection.stieltjesPrimitive (S.lowerPush ω) (fun v => scalarLampertiSlope a (S.path v ω)) t -
        Reflection.stieltjesPrimitive (S.upperPush ω) (fun v => scalarLampertiSlope a (S.path v ω)) t := by
  let φ := scalarLampertiPrimitive a c
  obtain ⟨f,hf,_,_,hEq⟩ := exists_scalar_C2_segment_extension
    R.isOpen (R.lampertiPrimitive_contDiffOn hc) hlu hSeg
  have hNorm (z : ℝ) (hz : z ∈ Icc l u) : deriv f z * Real.sqrt (2*a z) = 1 := by
    rw [(hEq z hz).deriv_eq]
    exact R.lampertiPrimitive_normalizes_noise hc (hSeg hz)
  have h := S.unitNoiseMovingEquation_of_C2 f hf hNorm hRange
  have hd (z : ℝ) (hz : z ∈ Icc l u) : deriv f z = scalarLampertiSlope a z :=
    (hEq z hz).deriv_eq.trans (R.hasDerivAt_lampertiPrimitive hc (hSeg hz)).deriv
  have hJet (z : ℝ) (hz : z ∈ Icc l u) :
      deriv f z*b z+(1/2 : ℝ)*(iteratedDeriv 2 f z*(Real.sqrt (2*a z))^2) =
        scalarDiffusionGenerator a b φ z := by
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) (R.positive z (hSeg hz)).le)]
    have htwo : iteratedDeriv 2 f = deriv (deriv f) := by
      rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    rw [htwo,scalarDiffusionGenerator,(hEq z hz).deriv_eq,(hEq z hz).deriv.deriv_eq]
    ring
  filter_upwards [h,hRange] with ω hω hx t ht
  have h₁ := hω t ht
  have hDrift :
      (∫ r in Ioc (0 : ℝ) (t : ℝ), deriv f (S.path r.toNNReal ω) * b (S.path r.toNNReal ω) +
        (1/2 : ℝ)*(iteratedDeriv 2 f (S.path r.toNNReal ω)*(Real.sqrt (2*a (S.path r.toNNReal ω)))^2)) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator a b φ (S.path r.toNNReal ω) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact hJet _ (hx _ ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht))
  have hPush (k : StieltjesFunction ℝ≥0) :
      Reflection.stieltjesPrimitive k (fun v => deriv f (S.path v ω)) t =
        Reflection.stieltjesPrimitive k (fun v => scalarLampertiSlope a (S.path v ω)) t := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    exact hd _ (hx v (hv.2.trans ht))
  rw [(hEq _ (hx t ht)).self_of_nhds,(hEq _ (hx 0 zero_le)).self_of_nhds,
    hDrift,hPush,hPush] at h₁
  exact h₁

/-- Compact interior localization gives a positive lower bound on the
Lamperti derivative, uniformly on the same chart. -/
theorem _root_.InterlacingDiffusions.ScalarDiffusionRegularOn.exists_lampertiSlope_lower_bound
    (R : ScalarDiffusionRegularOn a b I) (hlu : l ≤ u) (hSeg : Icc l u ⊆ I) :
    ∃ C > 0, ∀ x ∈ Icc l u, C ≤ scalarLampertiSlope a x := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlu)
    (R.lampertiSlope_contDiffOn.continuousOn.mono hSeg)
  refine ⟨scalarLampertiSlope a x,inv_pos.mpr (Real.sqrt_pos.mpr ?_),?_⟩
  · exact mul_pos (by norm_num) (R.positive _ (hSeg hx))
  · exact fun y hy => hmin hy

end PhysicalChart

end InterlacingDiffusions.Stochastic
