module

public import InterlacingDiffusions.Stochastic.ReflectedScalarLamperti
public import InterlacingDiffusions.Analysis.ScalarDiffusionUnreflectedTransform
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryReflectedScale

/-! Actual C² coordinate transport across a fixed reflecting wall. The
normalization of the pushed process is the positive derivative at that
wall; the Brownian integral keeps its canonical prefix-local identity. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallPrefixEquation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {isLower : Bool} {w l u : ℝ} {τ : Ω → ℝ≥0}
  (S : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower (scalarConstantWall w) τ)

theorem exists_fixedWall_C2_transform (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hMono : MonotoneOn f (Icc l u)) (hw : w ∈ Icc l u) (hScale : 0 ≤ deriv f w)
    (hMem : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, S.path t ω ∈ Icc l u)
    (σ' b' : ℝ → ℝ)
    (hσ : ∀ z ∈ Icc l u, deriv f z * σ z = σ' (f z))
    (hb : ∀ z ∈ Icc l u, deriv f z * b z +
      (1 / 2 : ℝ) * (iteratedDeriv 2 f z * σ z ^ 2) = b' (f z)) :
    ∃ Q : OneWallPrefixEquation P B hB ℱ hBa hind σ' b' isLower (scalarConstantWall (f w)) τ,
      Q.path = (fun t ω => f (S.path t ω)) ∧
      ∀ ω t, Q.push ω t = deriv f w * S.push ω t := by
  let lo : Ω → C(ℝ≥0, ℝ) := scalarConstantWall l
  let hi : Ω → C(ℝ≥0, ℝ) := scalarConstantWall u
  have hlo : ∀ᵐ ω ∂P, ∀ t, t ≤ τ ω → lo ω t ≤ S.path t ω :=
    hMem.mono fun _ h t ht => (h t ht).1
  have hhi : ∀ᵐ ω ∂P, ∀ t, t ≤ τ ω → S.path t ω ≤ hi ω t :=
    hMem.mono fun _ h t ht => (h t ht).2
  let A := S.toTwoWall lo hi hlo hhi
  have hA : A.path = S.path := S.toTwoWall_path lo hi hlo hhi
  let X := A.auxiliaryPath
  have hX : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, X t ω = S.path t ω := by
    have h := A.auxiliaryPath_prefix
    change ∀ᵐ ω ∂P, ∀ t ≤ τ ω, X t ω = A.path t ω at h
    rw [hA] at h
    exact h
  obtain ⟨J,hJa,hJc,hJSpec,hIto⟩ := scalar_ito_C2_finiteVariation_continuous
    hB ℱ hBa hind X A.drift A.noise A.auxiliaryPath_adapted A.auxiliaryPath_continuous A.drift_integrable
    A.noise_adapted A.noise_continuous A.lowerPush A.upperPush A.continuous_lower A.continuous_upper
    A.lower_zero A.upper_zero A.regulator_adapted A.toPrefixSolution.integral_equation f hf
  let K (t : ℝ≥0) (ω : Ω) := deriv f (X t ω) * A.noise t ω
  let D (t : ℝ≥0) (ω : Ω) := deriv f (X t ω) * A.drift t ω +
    (1 / 2 : ℝ) * (iteratedDeriv 2 f (X t ω) * A.noise t ω ^ 2)
  have hdf : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hddf := hf.continuous_iteratedDeriv' 2
  have hKa : StronglyAdapted ℱ K := fun t =>
    (hdf.comp_stronglyMeasurable (A.auxiliaryPath_adapted t)).mul (A.noise_adapted t)
  have hKc : ∀ᵐ ω ∂P, Continuous (K · ω) := by
    filter_upwards [A.auxiliaryPath_continuous,A.noise_continuous] with ω hXc hNc
    exact (hdf.comp hXc).mul hNc
  have hDa : StronglyAdapted ℱ D := fun t =>
    ((hdf.comp_stronglyMeasurable (A.auxiliaryPath_adapted t)).mul (A.drift_adapted t)).add
      (stronglyMeasurable_const.mul ((hddf.comp_stronglyMeasurable (A.auxiliaryPath_adapted t)).mul
        ((A.noise_adapted t).pow 2)))
  have hDc : ∀ᵐ ω ∂P, Continuous (D · ω) := by
    filter_upwards [A.auxiliaryPath_continuous,A.drift_continuous,A.noise_continuous] with ω hc hd hn
    exact ((hdf.comp hc).mul hd).add (continuous_const.mul ((hddf.comp hc).mul (hn.pow 2)))
  have hCan := scalar_canonicalLocalItoSpec_eq hB ℱ hBa hind K J hKa hKc ⟨hJa,hJc,hJSpec⟩
  let α : ℝ≥0 := (deriv f w).toNNReal
  let P' : Ω → StieltjesFunction ℝ≥0 := fun ω => α • S.push ω
  have hα : (α : ℝ) = deriv f w := Real.coe_toNNReal _ hScale
  have hP' (ω : Ω) (t : ℝ≥0) : P' ω t = deriv f w * S.push ω t := by
    change (α : ℝ) * S.push ω t = _
    rw [hα]
  have hBound : ∀ᵐ ω ∂P, ∀ t, t ≤ τ ω → if isLower then f w ≤ f (S.path t ω) else f (S.path t ω) ≤ f w := by
    filter_upwards [hMem,S.wall_bound] with ω hm h t ht
    have h' := h t ht
    cases isLower
    · exact hMono (hm t ht) hw h'
    · exact hMono hw (hm t ht) h'
  have hContact : ∀ᵐ ω ∂P, ∀ᵐ t ∂(P' ω).measure.restrict (Iic (τ ω)),
      f (S.path t ω) = f w := by
    filter_upwards [S.contact] with ω he
    rw [show P' ω = α • S.push ω from rfl,StieltjesFunction.measure_smul,Measure.restrict_smul]
    apply Measure.ae_smul_measure _ α
    exact he.mono fun _ h => congrArg f h
  refine ⟨{
    path := fun t ω => f (S.path t ω)
    noise := K
    drift := D
    push := P'
    adapted := fun t => hf.continuous.comp_stronglyMeasurable (S.adapted t)
    continuous_path := S.continuous_path.mono fun _ h => hf.continuous.comp h
    continuous_push := S.continuous_push.mono fun _ h => continuous_const.mul h
    push_zero := S.push_zero.mono fun ω h => by rw [hP',h,mul_zero]
    push_adapted := by
      intro t
      have he : (fun ω => P' ω t) = fun ω => deriv f w * S.push ω t := funext fun ω => hP' ω t
      change StronglyMeasurable[ℱ t] (fun ω => P' ω t)
      rw [he]
      exact stronglyMeasurable_const.mul (S.push_adapted t)
    wall_bound := hBound
    contact := hContact
    noise_adapted := hKa
    noise_continuous := hKc
    drift_adapted := hDa
    drift_continuous := hDc
    drift_integrable := hDc.mono fun _ h p q => (h.comp continuous_real_toNNReal).intervalIntegrable p q
    noise_prefix := ?_
    drift_prefix := ?_
    integral_equation := ?_ },rfl,hP'⟩
  · filter_upwards [hX,A.noise_prefix,hMem] with ω hX hN hM t ht
    dsimp only [K]
    rw [hX t ht,hN t ht,hA]
    exact hσ _ (hM t ht)
  · filter_upwards [hX,A.noise_prefix,A.drift_prefix,hMem] with ω hX hN hD hM t ht
    dsimp only [D]
    rw [hX t ht,hN t ht,hD t ht,hA]
    exact hb _ (hM t ht)
  · filter_upwards [hIto,hCan,hX,A.auxiliaryPath_continuous,A.noise_continuous,A.drift_continuous,
      S.push_zero,S.contact] with ω hIto hCan hX hXc hN hD hP0 hContact t ht
    let d (r : ℝ) := deriv f (X r.toNNReal ω) * A.drift r.toNNReal ω
    let q (r : ℝ) := iteratedDeriv 2 f (X r.toNNReal ω) * A.noise r.toNNReal ω ^ 2
    have hd : IntegrableOn d (Ioc (0 : ℝ) (t : ℝ)) volume :=
      ((((hdf.comp hXc).mul hD).comp continuous_real_toNNReal).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hq : IntegrableOn q (Ioc (0 : ℝ) (t : ℝ)) volume :=
      ((((hddf.comp hXc).mul (hN.pow 2)).comp continuous_real_toNNReal).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have hSum : (∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal ω) =
        (∫ r in Ioc (0 : ℝ) (t : ℝ), d r) + (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (t : ℝ), q r) := by
      change (∫ r in Ioc (0 : ℝ) (t : ℝ), d r + (1/2 : ℝ) * q r) = _
      rw [integral_add hd (hq.const_mul _),integral_const_mul]
    have hSt := wall_integral_eq_push (S.push ω) (S.path · ω) (X · ω) (deriv f) w ht hP0 hX hContact
    have hReg :
        (∫ r in Icc (0 : ℝ≥0) t, deriv f (X r ω) ∂(A.lowerPush ω).measure) -
          (∫ r in Icc (0 : ℝ≥0) t, deriv f (X r ω) ∂(A.upperPush ω).measure) =
        (if isLower then P' ω t else -P' ω t) := by
      cases isLower
      · have hL : A.lowerPush ω = 0 := rfl
        have hU : A.upperPush ω = S.push ω := rfl
        simp only [hL,hU,StieltjesFunction.measure_zero,Measure.restrict_zero,integral_zero_measure,zero_sub,
          Bool.false_eq_true,ite_false,hSt,hP']
      · have hL : A.lowerPush ω = S.push ω := rfl
        have hU : A.upperPush ω = 0 := rfl
        simp only [hL,hU,StieltjesFunction.measure_zero,Measure.restrict_zero,integral_zero_measure,sub_zero,
          ite_true,hSt,hP']
    have hi := hIto t
    rw [hX t ht,hX 0 bot_le,hCan t,hReg] at hi
    change f (S.path t ω) - f (S.path 0 ω) =
      continuousLocalIto hB ℱ hBa hind K hKa hKc t ω + (∫ r in Ioc (0 : ℝ) (t : ℝ), d r) +
      (if isLower then P' ω t else -P' ω t) + (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (t : ℝ), q r at hi
    change f (S.path t ω) - f (S.path 0 ω) - (∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal ω) -
      (if isLower then P' ω t else -P' ω t) = continuousLocalIto hB ℱ hBa hind K hKa hKc t ω
    rw [hSum]
    linarith only [hi]

end InterlacingDiffusions.Stochastic.OneWallPrefixEquation
