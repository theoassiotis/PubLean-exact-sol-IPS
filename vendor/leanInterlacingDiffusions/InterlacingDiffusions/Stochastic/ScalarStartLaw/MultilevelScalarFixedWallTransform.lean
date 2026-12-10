module

public import InterlacingDiffusions.Stochastic.OneWallCoordinateTransform
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryReflectedRegulators

/-! Forward smooth transport of the supplied scalar equation with two
physical reflecting endpoints. Both original contact pushes are retained. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic.ReflectedPrefixEquation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u : ℝ} {T : ℝ≥0}
  (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b
    (scalarConstantWall l) (scalarConstantWall u) (fun _ => T))

set_option maxHeartbeats 1500000 in
/-- Both fixed contact regulators transform by the positive derivative
of the same smooth change of coordinates at their respective walls. -/
theorem exists_fixedWalls_C2_transform
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hlu : l < u) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hMono : MonotoneOn f (Icc l u)) (hDeriv : 0 ≤ deriv f l ∧ 0 ≤ deriv f u)
    (σ' b' : ℝ → ℝ)
    (hσ : ∀ z ∈ Icc l u, deriv f z * σ z = σ' (f z))
    (hb : ∀ z ∈ Icc l u, deriv f z * b z +
      (1 / 2 : ℝ) * (iteratedDeriv 2 f z * σ z ^ 2) = b' (f z)) :
    ∃ Q : ReflectedPrefixEquation P B hB ℱ hBa hind σ' b'
      (scalarConstantWall (f l)) (scalarConstantWall (f u)) (fun _ => T),
      Q.path = (fun t ω => f (S.path t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, Q.lowerPush ω t = deriv f l * S.lowerPush ω t ∧
        Q.upperPush ω t = deriv f u * S.upperPush ω t := by
  let X := S.auxiliaryPath
  have hX : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = S.path t ω := S.auxiliaryPath_prefix
  obtain ⟨J,hJa,hJc,hJSpec,hIto⟩ := scalar_ito_C2_finiteVariation_continuous
    hB ℱ hBa hind X S.drift S.noise S.auxiliaryPath_adapted S.auxiliaryPath_continuous S.drift_integrable
    S.noise_adapted S.noise_continuous S.lowerPush S.upperPush S.continuous_lower S.continuous_upper
    S.lower_zero S.upper_zero S.regulator_adapted S.toPrefixSolution.integral_equation f hf
  let K (t : ℝ≥0) (ω : Ω) := deriv f (X t ω) * S.noise t ω
  let D (t : ℝ≥0) (ω : Ω) := deriv f (X t ω) * S.drift t ω +
    (1 / 2 : ℝ) * (iteratedDeriv 2 f (X t ω) * S.noise t ω ^ 2)
  have hdf : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hddf := hf.continuous_iteratedDeriv' 2
  have hKa : StronglyAdapted ℱ K := fun t =>
    (hdf.comp_stronglyMeasurable (S.auxiliaryPath_adapted t)).mul (S.noise_adapted t)
  have hKc : ∀ᵐ ω ∂P, Continuous (K · ω) := by
    filter_upwards [S.auxiliaryPath_continuous,S.noise_continuous] with ω hc hn
    exact (hdf.comp hc).mul hn
  have hDa : StronglyAdapted ℱ D := fun t =>
    ((hdf.comp_stronglyMeasurable (S.auxiliaryPath_adapted t)).mul (S.drift_adapted t)).add
      (stronglyMeasurable_const.mul ((hddf.comp_stronglyMeasurable (S.auxiliaryPath_adapted t)).mul
        ((S.noise_adapted t).pow 2)))
  have hDc : ∀ᵐ ω ∂P, Continuous (D · ω) := by
    filter_upwards [S.auxiliaryPath_continuous,S.drift_continuous,S.noise_continuous] with ω hc hd hn
    exact ((hdf.comp hc).mul hd).add (continuous_const.mul ((hddf.comp hc).mul (hn.pow 2)))
  have hCan := scalar_canonicalLocalItoSpec_eq hB ℱ hBa hind K J hKa hKc ⟨hJa,hJc,hJSpec⟩
  obtain ⟨L,U,hLU,hLa,hUa,hReg⟩ := S.exists_adapted_frozen_regulators hnull hlu T (fun _ => le_rfl)
  let α : ℝ≥0 := (deriv f l).toNNReal
  let β : ℝ≥0 := (deriv f u).toNNReal
  let L' (ω : Ω) := α • L ω
  let U' (ω : Ω) := β • U ω
  have hL' (ω : Ω) (t : ℝ≥0) : L' ω t = deriv f l * L ω t := by
    change (α : ℝ) * L ω t = _
    rw [Real.coe_toNNReal _ hDeriv.1]
  have hU' (ω : Ω) (t : ℝ≥0) : U' ω t = deriv f u * U ω t := by
    change (β : ℝ) * U ω t = _
    rw [Real.coe_toNNReal _ hDeriv.2]
  have hPush : ∀ᵐ ω ∂P, ∀ t ≤ T, L' ω t = deriv f l * S.lowerPush ω t ∧
      U' ω t = deriv f u * S.upperPush ω t := by
    filter_upwards [hLU] with ω h t ht
    simp only [hL',hU',h.1,h.2,stoppedStieltjes_apply,min_eq_left ht,and_self]
  have hDom : ∀ᵐ ω ∂P, ∀ t ≤ T, S.path t ω ∈ Icc l u := by
    filter_upwards [S.lower_bound,S.upper_bound] with ω hl hu t ht
    exact ⟨hl t ht,hu t ht⟩
  refine ⟨{
    path := fun t ω => f (S.path t ω)
    noise := K
    drift := D
    lowerPush := L'
    upperPush := U'
    adapted := fun t => hf.continuous.comp_stronglyMeasurable (S.adapted t)
    continuous_path := S.continuous_path.mono fun _ h => hf.continuous.comp h
    continuous_lower := Eventually.of_forall fun ω => continuous_const.mul (hReg ω).1
    continuous_upper := Eventually.of_forall fun ω => continuous_const.mul (hReg ω).2.1
    lower_zero := Eventually.of_forall fun ω => by rw [hL',(hReg ω).2.2.1,mul_zero]
    upper_zero := Eventually.of_forall fun ω => by rw [hU',(hReg ω).2.2.2,mul_zero]
    regulator_adapted := ?_
    lower_bound := hDom.mono fun _ h t ht => hMono ⟨le_rfl,hlu.le⟩ (h t ht) (h t ht).1
    upper_bound := hDom.mono fun _ h t ht => hMono (h t ht) ⟨hlu.le,le_rfl⟩ (h t ht).2
    lower_contact := ?_
    upper_contact := ?_
    noise_adapted := hKa
    noise_continuous := hKc
    drift_adapted := hDa
    drift_continuous := hDc
    drift_integrable := hDc.mono fun _ h r t => (h.comp continuous_real_toNNReal).intervalIntegrable r t
    noise_prefix := ?_
    drift_prefix := ?_
    integral_equation := ?_ },rfl,hPush⟩
  · intro t
    simp_rw [hL',hU']
    exact (stronglyMeasurable_const.mul (hLa t)).sub (stronglyMeasurable_const.mul (hUa t))
  · filter_upwards [hLU,S.lower_contact] with ω h hContact
    rw [show L' ω = α • stoppedStieltjes (S.lowerPush ω) T from congrArg (α • ·) h.1,
      StieltjesFunction.measure_smul,Measure.restrict_smul,stoppedStieltjes_measure,
      Measure.restrict_restrict measurableSet_Iic,inter_self]
    exact Measure.ae_smul_measure (hContact.mono fun _ h => congrArg f h) α
  · filter_upwards [hLU,S.upper_contact] with ω h hContact
    rw [show U' ω = β • stoppedStieltjes (S.upperPush ω) T from congrArg (β • ·) h.2,
      StieltjesFunction.measure_smul,Measure.restrict_smul,stoppedStieltjes_measure,
      Measure.restrict_restrict measurableSet_Iic,inter_self]
    exact Measure.ae_smul_measure (hContact.mono fun _ h => congrArg f h) β
  · filter_upwards [hX,S.noise_prefix,hDom] with ω hx hn hd t ht
    dsimp only [K]
    rw [hx t ht,hn t ht]
    exact hσ _ (hd t ht)
  · filter_upwards [hX,S.noise_prefix,S.drift_prefix,hDom] with ω hx hn hd hDom t ht
    dsimp only [D]
    rw [hx t ht,hn t ht,hd t ht]
    exact hb _ (hDom t ht)
  · filter_upwards [hIto,hCan,hX,S.auxiliaryPath_continuous,S.noise_continuous,S.drift_continuous,
      S.lower_zero,S.upper_zero,S.lower_contact,S.upper_contact,hPush]
      with ω hi hcan hx hxc hn hd hL0 hU0 hLC hUC hp t ht
    let v (r : ℝ) := deriv f (X r.toNNReal ω) * S.drift r.toNNReal ω
    let q (r : ℝ) := iteratedDeriv 2 f (X r.toNNReal ω) * S.noise r.toNNReal ω ^ 2
    have hv : IntegrableOn v (Ioc (0 : ℝ) (t : ℝ)) volume :=
      ((((hdf.comp hxc).mul hd).comp continuous_real_toNNReal).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hq : IntegrableOn q (Ioc (0 : ℝ) (t : ℝ)) volume :=
      ((((hddf.comp hxc).mul (hn.pow 2)).comp continuous_real_toNNReal).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have hSum : (∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal ω) =
        (∫ r in Ioc (0 : ℝ) (t : ℝ), v r) + (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (t : ℝ), q r) := by
      change (∫ r in Ioc (0 : ℝ) (t : ℝ), v r + (1/2 : ℝ) * q r) = _
      rw [integral_add hv (hq.const_mul _),integral_const_mul]
    have hL := wall_integral_eq_push (S.lowerPush ω) (S.path · ω) (X · ω) (deriv f) l ht hL0 hx hLC
    have hU := wall_integral_eq_push (S.upperPush ω) (S.path · ω) (X · ω) (deriv f) u ht hU0 hx hUC
    have h := hi t
    rw [hx t ht,hx 0 bot_le,hcan t,hL,hU,← (hp t ht).1,← (hp t ht).2] at h
    change f (S.path t ω) - f (S.path 0 ω) =
      continuousLocalIto hB ℱ hBa hind K hKa hKc t ω + (∫ r in Ioc (0 : ℝ) (t : ℝ), v r) +
      (L' ω t - U' ω t) + (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (t : ℝ), q r at h
    change f (S.path t ω) - f (S.path 0 ω) - (∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal ω) -
      (L' ω t - U' ω t) = continuousLocalIto hB ℱ hBa hind K hKa hKc t ω
    rw [hSum]
    linarith only [h]

end InterlacingDiffusions.Stochastic.ReflectedPrefixEquation
