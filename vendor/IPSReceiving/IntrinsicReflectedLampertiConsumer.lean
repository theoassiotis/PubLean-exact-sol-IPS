import IntrinsicLampertiLawConsumer
import ActualEdgeLawConsumer
import InterlacingDiffusions.Reflection.OneWall
import InterlacingDiffusions.Reflection.Stopped
import InterlacingDiffusions.Reflection.WeightedStieltjesRegulator
import InterlacingDiffusions.Stochastic.ReflectedScalarUnitEquation
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeChain
import InterlacingDiffusions.Stochastic.RandomInitialDualTraceGeometry
import InterlacingDiffusions.Stochastic.RandomInitialReflectedWindowContacts
import InterlacingDiffusions.Analysis.ScalarDiffusionCompactEscape

/-! Deterministic comparison for the actual one-sided Lamperti equation. -/

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Reflection LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

private theorem oneWall_path_eq_map_on_prefix
    (upper : Bool) (Y W Z : C(ℝ≥0, ℝ)) (K : StieltjesFunction ℝ≥0)
    (hK : Continuous K) (hK0 : K 0 = 0) (T : ℝ≥0)
    (hWall : ∀ t ≤ T, if upper then Y t ≤ W t else W t ≤ Y t)
    (hContact : ∀ᵐ t ∂K.measure.restrict (Iic T), Y t = W t)
    (hEq : ∀ t ≤ T, Y t = Z t + if upper then -K t else K t) :
    ∀ t ≤ T, Y t = if upper then upperPath (stoppedContinuous Z T) (stoppedContinuous W T) t
      else lowerPath (stoppedContinuous Z T) (stoppedContinuous W T) t := by
  let Ys := stoppedContinuous Y T
  let Ws := stoppedContinuous W T
  let Zs := stoppedContinuous Z T
  let Ks : C(ℝ≥0, ℝ) := ⟨stoppedStieltjes K T, continuous_stoppedStieltjes _ hK T⟩
  have hKsm : Monotone Ks := (stoppedStieltjes K T).mono
  have hKs0 : Ks 0 = 0 := by simpa [Ks] using hK0
  have hKmeas : (continuousCorrectionStieltjes Ks hKsm).measure = K.measure.restrict (Iic T) := by
    have he : continuousCorrectionStieltjes Ks hKsm = stoppedStieltjes K T := by
      ext s
      rfl
    rw [he, stoppedStieltjes_measure]
  have hOff : (continuousCorrectionStieltjes Ks hKsm).measure {r | Ys r ≠ Ws r} = 0 := by
    apply ae_iff.mp
    rw [hKmeas]
    filter_upwards [hContact, ae_restrict_mem measurableSet_Iic] with r hr hrT
    have hrle : r ≤ T := hrT
    simpa only [Ys, Ws, stoppedContinuous_apply, min_eq_left hrle] using hr
  have hWs (t : ℝ≥0) : if upper then Ys t ≤ Ws t else Ws t ≤ Ys t :=
    hWall (min t T) (min_le_right _ _)
  have hZs (t : ℝ≥0) : Ys t = Zs t + if upper then -Ks t else Ks t :=
    hEq (min t T) (min_le_right _ _)
  cases upper with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hWs hZs ⊢
    have hk := lowerRegulator_unique Zs Ws Ks hKsm hKs0
      (fun r => hZs r ▸ hWs r) (measure_mono_null (fun r hr => by
        change Ys r ≠ Ws r
        rw [hZs r]
        exact ne_of_gt hr) hOff)
    intro t ht
    have h := hZs t
    change Y (min t T) = Zs t + Ks t at h
    rw [min_eq_left ht, congrFun hk t] at h
    exact h
  | true =>
    simp only [ite_true, ← sub_eq_add_neg] at hWs hZs ⊢
    have hk := upperRegulator_unique Zs Ws Ks hKsm hKs0
      (fun r => hZs r ▸ hWs r) (measure_mono_null (fun r hr => by
        change Ys r ≠ Ws r
        rw [hZs r]
        exact ne_of_lt hr) hOff)
    intro t ht
    have h := hZs t
    change Y (min t T) = Zs t - Ks t at h
    rw [min_eq_left ht, congrFun hk t] at h
    exact h

/-- Two deterministic additive solutions on the same one-sided moving wall
and driven by the same continuous input agree on the entire closed prefix.
The regulator is a positive magnitude in both orientations. -/
theorem oneWall_additive_same_driver_eq
    {β : ℝ → ℝ} {L : ℝ≥0} (hβ : LipschitzWith L β) (upper : Bool)
    (B W X Y : C(ℝ≥0, ℝ)) (KX KY : StieltjesFunction ℝ≥0)
    (hKX : Continuous KX) (hKY : Continuous KY) (hKX0 : KX 0 = 0) (hKY0 : KY 0 = 0)
    (T : ℝ≥0) (h0 : X 0 = Y 0)
    (hWallX : ∀ t ≤ T, if upper then X t ≤ W t else W t ≤ X t)
    (hWallY : ∀ t ≤ T, if upper then Y t ≤ W t else W t ≤ Y t)
    (hContactX : ∀ᵐ t ∂KX.measure.restrict (Iic T), X t = W t)
    (hContactY : ∀ᵐ t ∂KY.measure.restrict (Iic T), Y t = W t)
    (hEqX : ∀ t : ℝ≥0, t ≤ T → X t = X 0 + (B t - B 0) +
      (∫ r in (0 : ℝ)..(t : ℝ), β (X r.toNNReal)) + if upper then -KX t else KX t)
    (hEqY : ∀ t : ℝ≥0, t ≤ T → Y t = Y 0 + (B t - B 0) +
      (∫ r in (0 : ℝ)..(t : ℝ), β (Y r.toNNReal)) + if upper then -KY t else KY t) :
    ∀ t ≤ T, X t = Y t ∧ KX t = KY t := by
  let g (r : ℝ) := |X r.toNNReal - Y r.toNNReal|
  let e (v : ℝ) := ∫ r in (0 : ℝ)..v, g r
  have hg : Continuous g :=
    ((X.continuous.sub Y.continuous).comp continuous_real_toNNReal).abs
  have heNonneg (v : ℝ) (hv : 0 ≤ v) : 0 ≤ e v :=
    intervalIntegral.integral_nonneg_of_forall hv (fun _ => abs_nonneg _)
  have hDrift (A : C(ℝ≥0, ℝ)) : Continuous (fun r : ℝ => β (A r.toNNReal)) :=
    hβ.continuous.comp (A.continuous.comp continuous_real_toNNReal)
  have hIntegral (A : C(ℝ≥0, ℝ)) :
      Continuous (fun v : ℝ => ∫ r in (0 : ℝ)..v, β (A r.toNNReal)) :=
    intervalIntegral.continuous_primitive (fun s t => (hDrift A).intervalIntegrable s t) 0
  let Z (A : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
    ⟨fun t => A 0 + (B t - B 0) + ∫ r in (0 : ℝ)..(t : ℝ), β (A r.toNNReal),
      (continuous_const.add (B.continuous.sub continuous_const)).add
        ((hIntegral A).comp NNReal.continuous_coe)⟩
  have hXMap := oneWall_path_eq_map_on_prefix upper X W (Z X) KX hKX hKX0 T
    hWallX hContactX hEqX
  have hYMap := oneWall_path_eq_map_on_prefix upper Y W (Z Y) KY hKY hKY0 T
    hWallY hContactY hEqY
  have hInput (v : ℝ≥0) (hv : v ≤ T) (s : ℝ≥0) (hs : s ≤ v) :
      |stoppedContinuous (Z X) T s - stoppedContinuous (Z Y) T s| ≤ (L : ℝ) * e v := by
    rw [stoppedContinuous_apply, stoppedContinuous_apply, min_eq_left (hs.trans hv)]
    have hD : Z X s - Z Y s =
        ∫ r in (0 : ℝ)..(s : ℝ), β (X r.toNNReal) - β (Y r.toNNReal) := by
      rw [intervalIntegral.integral_sub ((hDrift X).intervalIntegrable 0 (s : ℝ))
        ((hDrift Y).intervalIntegrable 0 (s : ℝ))]
      change X 0 + _ + _ - (Y 0 + _ + _) = _
      rw [h0]
      ring
    rw [hD, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ r in (0 : ℝ)..(s : ℝ), (L : ℝ) * g r := by
        apply intervalIntegral.norm_integral_le_of_norm_le
          (g := fun r => (L : ℝ) * g r) s.coe_nonneg
          (Eventually.of_forall fun r _ => ?_) ((continuous_const.mul hg).intervalIntegrable _ _)
        simpa only [g, Real.norm_eq_abs, Real.dist_eq] using
          (hβ.dist_le_mul (X r.toNNReal) (Y r.toNNReal))
      _ = (L : ℝ) * e s := intervalIntegral.integral_const_mul _ g
      _ ≤ (L : ℝ) * e v := mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval le_rfl s.coe_nonneg (NNReal.coe_le_coe.mpr hs)
          (Eventually.of_forall fun _ => abs_nonneg _) (hg.intervalIntegrable 0 (v : ℝ))) L.coe_nonneg
  have hEstimate (t : ℝ≥0) (ht : t ≤ T) : |X t - Y t| ≤ 2 * (L : ℝ) * e t := by
    rw [hXMap t ht, hYMap t ht]
    have hBound : 0 ≤ (L : ℝ) * e t := mul_nonneg L.coe_nonneg (heNonneg t t.coe_nonneg)
    have hSame (s : ℝ≥0) (_ : s ≤ t) : |stoppedContinuous W T s - stoppedContinuous W T s| ≤ 0 := by
      simp
    cases upper with
    | false =>
      simpa only [Bool.false_eq_true, ite_false, add_zero, ← mul_assoc] using
        lowerPath_stability (stoppedContinuous (Z X) T) (stoppedContinuous W T)
          (stoppedContinuous (Z Y) T) (stoppedContinuous W T) t hBound le_rfl (hInput t ht) hSame
    | true =>
      simpa only [ite_true, add_zero, ← mul_assoc] using
        upperPath_stability (stoppedContinuous (Z X) T) (stoppedContinuous W T)
          (stoppedContinuous (Z Y) T) (stoppedContinuous W T) t hBound le_rfl (hInput t ht) hSame
  let k : ℝ := 2 * (L : ℝ)
  let q (v : ℝ) := Real.exp (-k * v) * e v
  have hDerivative (v : ℝ) :
      HasDerivAt q (Real.exp (-k * v) * (g v - k * e v)) v := by
    have hPrimitive := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 v)
      (hg.stronglyMeasurableAtFilter volume _) hg.continuousAt
    have hd : HasDerivAt q (Real.exp (-k * v) * (-k * 1) * e v +
        Real.exp (-k * v) * g v) v := by
      simpa only [q, e, Pi.mul_def] using
        ((hasDerivAt_id' v).const_mul (-k)).exp.mul hPrimitive
    have heq : Real.exp (-k * v) * (-k * 1) * e v + Real.exp (-k * v) * g v =
        Real.exp (-k * v) * (g v - k * e v) := by ring
    rwa [heq] at hd
  have hDecr : AntitoneOn q (Icc (0 : ℝ) (T : ℝ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      ((continuous_iff_continuousAt.mpr fun v => (hDerivative v).continuousAt).continuousOn)
      (fun v _ => (hDerivative v).hasDerivWithinAt)
    intro v hv
    have hv' : v ∈ Icc 0 (T : ℝ) := interior_subset hv
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    apply sub_nonpos.mpr
    have hcast : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ hv'.1
    have ht : v.toNNReal ≤ T := NNReal.coe_le_coe.mp (hcast.symm ▸ hv'.2)
    simpa only [g, k, hcast] using hEstimate v.toNNReal ht
  have hPath (t : ℝ≥0) (ht : t ≤ T) : X t = Y t := by
    have hq := hDecr (show (0 : ℝ) ∈ Icc 0 (T : ℝ) from ⟨le_rfl, T.coe_nonneg⟩)
      ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩ t.coe_nonneg
    have h0q : q 0 = 0 := by simp [q, e]
    rw [h0q] at hq
    change Real.exp (-k * (t : ℝ)) * e (t : ℝ) ≤ 0 at hq
    have hE : e (t : ℝ) = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right hq (Real.exp_pos _)) (heNonneg _ t.coe_nonneg)
    have h := hEstimate t ht
    rw [hE, mul_zero, abs_nonpos_iff, sub_eq_zero] at h
    exact h
  intro t ht
  refine ⟨hPath t ht, ?_⟩
  have hInt : (∫ r in (0 : ℝ)..(t : ℝ), β (X r.toNNReal)) =
      ∫ r in (0 : ℝ)..(t : ℝ), β (Y r.toNNReal) := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact congrArg β (hPath _ ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht))
  have hx := hEqX t ht
  have hy := hEqY t ht
  rw [hPath t ht, h0, hInt] at hx
  cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hx hy <;> linarith

/-- Compare the physical paths on one closed chart when the normalized
Lamperti equations contain the Stieltjes-weighted physical regulators. -/
theorem oneWall_physical_lamperti_same_driver_eq
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {Cb Cd : ℝ≥0} (hb : LipschitzOnWith Cb b I)
    (hd : LipschitzOnWith Cd (fun z => deriv a z - b z) I)
    {c l u : ℝ} (hc : c ∈ I) (hlu : l ≤ u) (hseg : Icc l u ⊆ I)
    (upper : Bool) (B W X Y : C(ℝ≥0, ℝ)) (KX KY : StieltjesFunction ℝ≥0)
    (hKX : Continuous KX) (hKY : Continuous KY) (T : ℝ≥0) (h0 : X 0 = Y 0)
    (hRangeX : ∀ t ≤ T, X t ∈ Icc l u) (hRangeY : ∀ t ≤ T, Y t ∈ Icc l u)
    (hRangeW : ∀ t ≤ T, W t ∈ Icc l u)
    (hWallX : ∀ t ≤ T, if upper then X t ≤ W t else W t ≤ X t)
    (hWallY : ∀ t ≤ T, if upper then Y t ≤ W t else W t ≤ Y t)
    (hContactX : ∀ᵐ t ∂KX.measure.restrict (Iic T), X t = W t)
    (hContactY : ∀ᵐ t ∂KY.measure.restrict (Iic T), Y t = W t)
    (hEqX : ∀ t : ℝ≥0, t ≤ T →
      scalarLampertiPrimitive a c (X t) = scalarLampertiPrimitive a c (X 0) + (B t - B 0) +
        (∫ r in Ioc (0 : ℝ) (t : ℝ),
          scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) (X r.toNNReal)) +
        if upper then -stieltjesPrimitive KX (fun r => scalarLampertiSlope a (X r)) t
        else stieltjesPrimitive KX (fun r => scalarLampertiSlope a (X r)) t)
    (hEqY : ∀ t : ℝ≥0, t ≤ T →
      scalarLampertiPrimitive a c (Y t) = scalarLampertiPrimitive a c (Y 0) + (B t - B 0) +
        (∫ r in Ioc (0 : ℝ) (t : ℝ),
          scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) (Y r.toNNReal)) +
        if upper then -stieltjesPrimitive KY (fun r => scalarLampertiSlope a (Y r)) t
        else stieltjesPrimitive KY (fun r => scalarLampertiSlope a (Y r)) t) :
    ∀ t ≤ T, X t = Y t := by
  obtain ⟨β, L, _, hβ, _, hβeq⟩ := R.exists_bounded_lipschitz_lamperti_drift hb hd hc hlu hseg
  let φ := scalarLampertiPrimitive a c
  let ψ := scalarLampertiSlope a
  have hφ : ContinuousOn φ I := (R.lampertiPrimitive_contDiffOn hc).continuousOn
  have hψ : ContinuousOn ψ I := R.lampertiSlope_contDiffOn.continuousOn
  have hMono : StrictMonoOn φ I := by
    apply strictMonoOn_of_deriv_pos R.ordConnected.convex hφ
    intro z hz
    rw [(R.hasDerivAt_lampertiPrimitive hc (interior_subset hz)).deriv]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive z (interior_subset hz))))
  have hCont (f : ℝ → ℝ) (hf : ContinuousOn f I) (Z : C(ℝ≥0, ℝ))
      (hRange : ∀ t ≤ T, Z t ∈ Icc l u) : Continuous (fun t => f (Z (min t T))) :=
    (hf.mono hseg).comp_continuous (Z.continuous.comp (continuous_id.min continuous_const))
      (fun t => hRange _ (min_le_right _ _))
  let lift (Z : C(ℝ≥0, ℝ)) (hRange : ∀ t ≤ T, Z t ∈ Icc l u) : C(ℝ≥0, ℝ) :=
    ⟨fun t => φ (Z (min t T)), hCont φ hφ Z hRange⟩
  have hLift (Z : C(ℝ≥0, ℝ)) (hRange : ∀ t ≤ T, Z t ∈ Icc l u) (t : ℝ≥0) (ht : t ≤ T) :
      lift Z hRange t = φ (Z t) := by simp only [lift, ContinuousMap.coe_mk, min_eq_left ht]
  let weight (Z : C(ℝ≥0, ℝ)) (t : ℝ≥0) := ψ (Z (min t T))
  have hWeight (Z : C(ℝ≥0, ℝ)) (t : ℝ≥0) : 0 ≤ weight Z t :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  let push (Z : C(ℝ≥0, ℝ)) (hRange : ∀ t ≤ T, Z t ∈ Icc l u)
      (K : StieltjesFunction ℝ≥0) (hK : Continuous K) :=
    weightedStieltjesRegulator K hK (weight Z) (hCont ψ hψ Z hRange) (hWeight Z)
  have hPushC (Z : C(ℝ≥0, ℝ)) (hRange : ∀ t ≤ T, Z t ∈ Icc l u)
      (K : StieltjesFunction ℝ≥0) (hK : Continuous K) : Continuous (push Z hRange K hK) :=
    continuous_weightedStieltjesRegulator K hK _ _ _
  have hPush0 (Z : C(ℝ≥0, ℝ)) (hRange : ∀ t ≤ T, Z t ∈ Icc l u)
      (K : StieltjesFunction ℝ≥0) (hK : Continuous K) : push Z hRange K hK 0 = 0 := by
    simp [push]
  have hContact (Z : C(ℝ≥0, ℝ)) (hRange : ∀ t ≤ T, Z t ∈ Icc l u)
      (K : StieltjesFunction ℝ≥0) (hK : Continuous K)
      (hCon : ∀ᵐ t ∂K.measure.restrict (Iic T), Z t = W t) :
      ∀ᵐ t ∂(push Z hRange K hK).measure.restrict (Iic T), lift Z hRange t = lift W hRangeW t := by
    have hAC : (push Z hRange K hK).measure ≪ K.measure := by
      dsimp only [push]
      rw [weightedStieltjesRegulator_measure]
      exact withDensity_absolutelyContinuous _ _
    filter_upwards [(hAC.restrict _).ae_le hCon, ae_restrict_mem measurableSet_Iic] with t h ht
    rw [hLift Z hRange t ht, hLift W hRangeW t ht, h]
  have hWall (Z : C(ℝ≥0, ℝ)) (hRange : ∀ t ≤ T, Z t ∈ Icc l u)
      (hBound : ∀ t ≤ T, if upper then Z t ≤ W t else W t ≤ Z t) (t : ℝ≥0) (ht : t ≤ T) :
      if upper then lift Z hRange t ≤ lift W hRangeW t else lift W hRangeW t ≤ lift Z hRange t := by
    rw [hLift Z hRange t ht, hLift W hRangeW t ht]
    have hz := hseg (hRange t ht)
    have hw := hseg (hRangeW t ht)
    have h := hBound t ht
    cases upper
    · exact hMono.monotoneOn hw hz h
    · exact hMono.monotoneOn hz hw h
  have hEquation (Z : C(ℝ≥0, ℝ)) (hRange : ∀ t ≤ T, Z t ∈ Icc l u)
      (K : StieltjesFunction ℝ≥0) (hK : Continuous K)
      (hEq : ∀ t : ℝ≥0, t ≤ T → φ (Z t) = φ (Z 0) + (B t - B 0) +
        (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator a b φ (Z r.toNNReal)) +
        if upper then -stieltjesPrimitive K (fun r => ψ (Z r)) t
        else stieltjesPrimitive K (fun r => ψ (Z r)) t) (t : ℝ≥0) (ht : t ≤ T) :
      lift Z hRange t = lift Z hRange 0 + (B t - B 0) +
        (∫ r in (0 : ℝ)..(t : ℝ), β (lift Z hRange r.toNNReal)) +
        if upper then -(push Z hRange K hK) t else (push Z hRange K hK) t := by
    have hDrift : (∫ r in (0 : ℝ)..(t : ℝ), β (lift Z hRange r.toNNReal)) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator a b φ (Z r.toNNReal) := by
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hr' := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
      change β (lift Z hRange r.toNNReal) = scalarDiffusionGenerator a b φ (Z r.toNNReal)
      rw [hLift Z hRange _ hr']
      exact hβeq _ (hRange _ hr')
    have hReg : push Z hRange K hK t = stieltjesPrimitive K (fun r => ψ (Z r)) t := by
      dsimp only [push]
      rw [weightedStieltjesRegulator_apply, stieltjesPrimitive, stieltjesPrimitive]
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr
      change ψ (Z (min r T)) = ψ (Z r)
      rw [min_eq_left (hr.2.trans ht)]
    rw [hLift Z hRange t ht, hLift Z hRange 0 zero_le, hDrift, hReg]
    exact hEq t ht
  have hStart : lift X hRangeX 0 = lift Y hRangeY 0 := by
    rw [hLift X hRangeX 0 zero_le, hLift Y hRangeY 0 zero_le, h0]
  have hSame := oneWall_additive_same_driver_eq hβ upper B (lift W hRangeW)
    (lift X hRangeX) (lift Y hRangeY) (push X hRangeX KX hKX) (push Y hRangeY KY hKY)
    (hPushC X hRangeX KX hKX) (hPushC Y hRangeY KY hKY) (hPush0 X hRangeX KX hKX)
    (hPush0 Y hRangeY KY hKY) T hStart (hWall X hRangeX hWallX) (hWall Y hRangeY hWallY)
    (hContact X hRangeX KX hKX hContactX) (hContact Y hRangeY KY hKY hContactY)
    (hEquation X hRangeX KX hKX hEqX) (hEquation Y hRangeY KY hKY hEqY)
  intro t ht
  have h := (hSame t ht).1
  rw [hLift X hRangeX t ht, hLift Y hRangeY t ht] at h
  exact hMono.injOn (hseg (hRangeX t ht)) (hseg (hRangeY t ht)) h

/-- The compact pathwise normalization of the one-sided equations.
The positive physical push is local time divided by two; its sign is
determined by the orientation. -/
structure EdgeLampertiPrefixData {n : ℕ} (a : ℝ → ℝ) (b : Fin (n+1) → ℝ → ℝ)
    (c : ℝ) (upper : Bool) (T : ℝ≥0) (B X : Fin (n+1) → C(ℝ≥0, ℝ)) where
  push : Fin (n+1) → StieltjesFunction ℝ≥0
  push_continuous : ∀ i, Continuous (push i)
  push_zero : ∀ i, push i 0 = 0
  base_push : push 0 T = 0
  ordered : ∀ i : Fin n, ∀ t ≤ T,
    if upper then X i.succ t ≤ X i.castSucc t else X i.castSucc t ≤ X i.succ t
  contact : ∀ i : Fin n, ∀ᵐ t ∂(push i.succ).measure.restrict (Iic T),
    X i.succ t = X i.castSucc t
  equation : ∀ i (t : ℝ≥0), t ≤ T →
    scalarLampertiPrimitive a c (X i t) = scalarLampertiPrimitive a c (X i 0) +
      (B i t - B i 0) +
      (∫ r in Ioc (0 : ℝ) (t : ℝ),
        scalarDiffusionGenerator a (b i) (scalarLampertiPrimitive a c) (X i r.toNNReal)) +
      if upper then -stieltjesPrimitive (push i) (fun r => scalarLampertiSlope a (X i r)) t
      else stieltjesPrimitive (push i) (fun r => scalarLampertiSlope a (X i r)) t

/-- Induction on the physical ranks. The moving wall at each successor
is the predecessor path already identified on the same closed prefix. -/
theorem EdgeLampertiPrefixData.path_eq
    {n : ℕ} {a : ℝ → ℝ} {b : Fin (n+1) → ℝ → ℝ} {I : Set ℝ}
    (R : ∀ i, ScalarDiffusionRegularOn a (b i) I)
    {Cb Cd : Fin (n+1) → ℝ≥0}
    (hb : ∀ i, LipschitzOnWith (Cb i) (b i) I)
    (hd : ∀ i, LipschitzOnWith (Cd i) (fun z => deriv a z - b i z) I)
    {c l u : ℝ} (hc : c ∈ I) (hlu : l ≤ u) (hseg : Icc l u ⊆ I)
    {upper : Bool} {T : ℝ≥0} {B X Y : Fin (n+1) → C(ℝ≥0, ℝ)}
    (S : EdgeLampertiPrefixData a b c upper T B X) (Q : EdgeLampertiPrefixData a b c upper T B Y)
    (h0 : ∀ i, X i 0 = Y i 0)
    (hRangeX : ∀ i t, t ≤ T → X i t ∈ Icc l u)
    (hRangeY : ∀ i t, t ≤ T → Y i t ∈ Icc l u) :
    ∀ i t, t ≤ T → X i t = Y i t := by
  refine Fin.induction ?_ (fun i hi => ?_)
  · let w : C(ℝ≥0, ℝ) := ContinuousMap.const _ (if upper then u else l)
    have hWall (t : ℝ≥0) (_ht : t ≤ T) : w t ∈ Icc l u := by
      change (if upper then u else l) ∈ Icc l u
      cases upper
      · exact ⟨le_rfl, hlu⟩
      · exact ⟨hlu, le_rfl⟩
    have hBound (v : ℝ) (hv : v ∈ Icc l u) (t : ℝ≥0) :
        if upper then v ≤ w t else w t ≤ v := by
      change if upper then v ≤ (if upper then u else l) else (if upper then u else l) ≤ v
      cases upper
      · exact hv.1
      · exact hv.2
    have hContact (K : StieltjesFunction ℝ≥0) (hK0 : K 0 = 0) (hKT : K T = 0)
        (V : C(ℝ≥0, ℝ)) : ∀ᵐ t ∂K.measure.restrict (Iic T), V t = w t := by
      have he : K.measure (Iic T) = 0 := by
        rw [stieltjes_measure_Iic_nnreal, hK0, hKT, sub_zero, ENNReal.ofReal_zero]
      rw [Measure.restrict_eq_zero.mpr he]
      simp
    exact oneWall_physical_lamperti_same_driver_eq (R 0) (hb 0) (hd 0) hc hlu hseg upper
      (B 0) w (X 0) (Y 0) (S.push 0) (Q.push 0) (S.push_continuous 0)
      (Q.push_continuous 0) T (h0 0) (hRangeX 0) (hRangeY 0) hWall
      (fun t ht => hBound _ (hRangeX 0 t ht) t) (fun t ht => hBound _ (hRangeY 0 t ht) t)
      (hContact (S.push 0) (S.push_zero 0) S.base_push (X 0))
      (hContact (Q.push 0) (Q.push_zero 0) Q.base_push (Y 0)) (S.equation 0) (Q.equation 0)
  · have hWallY (t : ℝ≥0) (ht : t ≤ T) :
        if upper then Y i.succ t ≤ X i.castSucc t else X i.castSucc t ≤ Y i.succ t := by
      rw [hi t ht]
      exact Q.ordered i t ht
    have hContactY : ∀ᵐ t ∂(Q.push i.succ).measure.restrict (Iic T),
        Y i.succ t = X i.castSucc t := by
      filter_upwards [Q.contact i, ae_restrict_mem measurableSet_Iic] with t he ht
      exact he.trans (hi t ht).symm
    exact oneWall_physical_lamperti_same_driver_eq (R i.succ) (hb i.succ) (hd i.succ)
      hc hlu hseg upper (B i.succ) (X i.castSucc) (X i.succ) (Y i.succ) (S.push i.succ)
      (Q.push i.succ) (S.push_continuous i.succ) (Q.push_continuous i.succ) T (h0 i.succ)
      (hRangeX i.succ) (hRangeY i.succ) (hRangeX i.castSucc) (S.ordered i) hWallY (S.contact i)
      hContactY (S.equation i.succ) (Q.equation i.succ)

private theorem stieltjesPrimitive_eq_zero_of_zero_endpoints
    (K : StieltjesFunction ℝ≥0) (w : ℝ≥0 → ℝ) (t : ℝ≥0)
    (h0 : K 0 = 0) (ht : K t = 0) : stieltjesPrimitive K w t = 0 := by
  have hMeasure : K.measure (Icc 0 t) = 0 := by
    rw [show Icc (0 : ℝ≥0) t = Iic t by ext r; simp,
      stieltjes_measure_Iic_nnreal, h0, ht, sub_zero, ENNReal.ofReal_zero]
  simp [stieltjesPrimitive, Measure.restrict_eq_zero.mpr hMeasure]

section Actual

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) μ} {hBa : ∀ i, StronglyAdapted F (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (F s) μ}
  {a : ℝ → ℝ} {b : Fin (n+1) → ℝ → ℝ} {I : Set ℝ} {upper : Bool}
  {ξ : Ω → Fin (n+1) → ℝ}

/-- Admissible intrinsic coordinates with the exact normalized compact
equations agree with the actual edge chain on the same Brownian basis.
The Brownian integral is used only through its checked Lamperti identity. -/
theorem actualEdgeChain_path_eq_of_lampertiPrefix
    (S : ActualEdgeChain hB hBa hind I a b upper ξ)
    (R : ∀ i, ScalarDiffusionRegularOn a (b i) I)
    {Cb Cd : Fin (n+1) → ℝ≥0}
    (hb : ∀ i, LipschitzOnWith (Cb i) (b i) I)
    (hd : ∀ i, LipschitzOnWith (Cd i) (fun z => deriv a z - b i z) I)
    {c l u : ℝ} (hc : c ∈ I) (hlu : l ≤ u) (hseg : Icc l u ⊆ I)
    (ρ : Ω → ℝ≥0) (X : ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (K : Fin (n+1) → Ω → StieltjesFunction ℝ≥0)
    (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = ξ ω)
    (hRangeX : ∀ᵐ ω ∂μ, ∀ i t, t ≤ ρ ω → X t ω i ∈ Icc l u)
    (hRangeS : ∀ᵐ ω ∂μ, ∀ i t, t ≤ ρ ω → S.path t ω i ∈ Icc l u)
    (hK : ∀ᵐ ω ∂μ, (∀ i, Continuous (K i ω) ∧ K i ω 0 = 0) ∧ K 0 ω (ρ ω) = 0)
    (hOrder : ∀ᵐ ω ∂μ, ∀ (i : Fin n) t, t ≤ ρ ω →
      if upper then X t ω i.succ ≤ X t ω i.castSucc else X t ω i.castSucc ≤ X t ω i.succ)
    (hContact : ∀ᵐ ω ∂μ, ∀ i : Fin n, ∀ᵐ t ∂(K i.succ ω).measure.restrict (Iic (ρ ω)),
      X t ω i.succ = X t ω i.castSucc)
    (hEquation : ∀ᵐ ω ∂μ, ∀ i (t : ℝ≥0), t ≤ ρ ω →
      scalarLampertiPrimitive a c (X t ω i) = scalarLampertiPrimitive a c (X 0 ω i) +
        (B i t ω - B i 0 ω) +
        (∫ r in Ioc (0 : ℝ) (t : ℝ),
          scalarDiffusionGenerator a (b i) (scalarLampertiPrimitive a c) (X r.toNNReal ω i)) +
        if upper then -stieltjesPrimitive (K i ω) (fun r => scalarLampertiSlope a (X r ω i)) t
        else stieltjesPrimitive (K i ω) (fun r => scalarLampertiSlope a (X r ω i)) t) :
    ∀ᵐ ω ∂μ, ∀ t ≤ ρ ω, X t ω = S.path t ω := by
  obtain ⟨Q⟩ := S.finitePrefix ρ
  have hQRange (i : Fin (n+1)) : ∀ᵐ ω ∂μ, ∀ t ≤ ρ ω, (Q.equation i).path t ω ∈ Icc l u := by
    filter_upwards [hRangeS, Q.path_eq] with ω hr hp t ht
    rw [hp t ht i]
    exact hr i t ht
  have hQEquation := ae_all_iff.mpr fun i =>
    (Q.equation i).lampertiMovingEquation_of_regular (R i) hc hlu hseg (hQRange i)
  have hBc := ae_all_iff.mpr fun i => (hB i).cont
  have hQLc := ae_all_iff.mpr fun i => (Q.equation i).continuous_lower
  have hQUc := ae_all_iff.mpr fun i => (Q.equation i).continuous_upper
  have hQL0 := ae_all_iff.mpr fun i => (Q.equation i).lower_zero
  have hQU0 := ae_all_iff.mpr fun i => (Q.equation i).upper_zero
  have hQLb := ae_all_iff.mpr fun i => (Q.equation i).lower_bound
  have hQUb := ae_all_iff.mpr fun i => (Q.equation i).upper_bound
  have hQLs := ae_all_iff.mpr fun i => (Q.equation i).lower_contact
  have hQUs := ae_all_iff.mpr fun i => (Q.equation i).upper_contact
  filter_upwards [hBc, hXc, S.continuous, hX0, S.initial, hRangeX, hRangeS, hK, hOrder,
    hContact, hEquation, Q.path_eq, Q.push_eq, Q.successor_walls, Q.inactive_pushes, hQEquation,
    hQLc, hQUc, hQL0, hQU0, hQLb, hQUb, hQLs, hQUs]
    with ω hBcω hXcω hSc hXi hSi hXR hSR hKω hO hC hEq hPath hPush hWalls hInactive hQEq
      hLc hUc hL0 hU0 hLb hUb hLs hUs
  let Bw (i : Fin (n+1)) : C(ℝ≥0, ℝ) := ⟨fun t => B i t ω, hBcω i⟩
  let Xw (i : Fin (n+1)) : C(ℝ≥0, ℝ) := ⟨fun t => X t ω i, (continuous_apply i).comp hXcω⟩
  let Sw (i : Fin (n+1)) : C(ℝ≥0, ℝ) := ⟨fun t => S.path t ω i, (continuous_apply i).comp hSc⟩
  let L (i : Fin (n+1)) := (Q.equation i).lowerPush ω
  let U (i : Fin (n+1)) := (Q.equation i).upperPush ω
  let J (i : Fin (n+1)) := if upper then U i else L i
  have hLbase (t : ℝ≥0) (ht : t ≤ ρ ω) : L 0 t = 0 :=
    ((hPush t ht 0).1).trans (hInactive t ht).1
  have hUbase (t : ℝ≥0) (ht : t ≤ ρ ω) : U 0 t = 0 :=
    ((hPush t ht 0).2).trans (hInactive t ht).2.1
  have hOther (i : Fin n) (t : ℝ≥0) (ht : t ≤ ρ ω) :
      if upper then L i.succ t = 0 else U i.succ t = 0 := by
    have h := (hInactive t ht).2.2 i
    cases upper
    · exact ((hPush t ht i.succ).2).trans h
    · exact ((hPush t ht i.succ).1).trans h
  have hSWall (i : Fin n) (t : ℝ≥0) (ht : t ≤ ρ ω) :
      if upper then Sw i.succ t ≤ Sw i.castSucc t else Sw i.castSucc t ≤ Sw i.succ t := by
    have h := (hWalls t ht i).1
    have hl := hLb i.succ t ht
    have hu := hUb i.succ t ht
    rw [hPath t ht i.succ] at hl hu
    cases upper
    · exact h.symm.le.trans hl
    · exact hu.trans_eq h
  have hSContact (i : Fin n) :
      ∀ᵐ t ∂(J i.succ).measure.restrict (Iic (ρ ω)), Sw i.succ t = Sw i.castSucc t := by
    cases upper with
    | false =>
      change ∀ᵐ t ∂(L i.succ).measure.restrict (Iic (ρ ω)), _
      filter_upwards [hLs i.succ, ae_restrict_mem measurableSet_Iic] with t he ht
      exact (hPath t ht i.succ).symm.trans (he.trans (hWalls t ht i).1)
    | true =>
      change ∀ᵐ t ∂(U i.succ).measure.restrict (Iic (ρ ω)), _
      filter_upwards [hUs i.succ, ae_restrict_mem measurableSet_Iic] with t he ht
      exact (hPath t ht i.succ).symm.trans (he.trans (hWalls t ht i).1)
  let φ := scalarLampertiPrimitive a c
  let φ' := scalarLampertiSlope a
  have hSQ (i : Fin (n+1)) (t : ℝ≥0) (ht : t ≤ ρ ω) :
      φ (Sw i t) - φ (Sw i 0) = (Bw i t - Bw i 0) +
        (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator a (b i) φ (Sw i r.toNNReal)) +
        stieltjesPrimitive (L i) (fun r => φ' (Sw i r)) t -
        stieltjesPrimitive (U i) (fun r => φ' (Sw i r)) t := by
    have hDrift : (∫ r in Ioc (0 : ℝ) (t : ℝ),
        scalarDiffusionGenerator a (b i) φ ((Q.equation i).path r.toNNReal ω)) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator a (b i) φ (Sw i r.toNNReal) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      exact congrArg _ (hPath r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht) i)
    have hReg (k : StieltjesFunction ℝ≥0) :
        stieltjesPrimitive k (fun r => φ' ((Q.equation i).path r ω)) t =
          stieltjesPrimitive k (fun r => φ' (Sw i r)) t := by
      unfold stieltjesPrimitive
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr
      exact congrArg φ' (hPath r (hr.2.trans ht) i)
    have h := hQEq i t ht
    rw [hPath t ht i, hPath 0 zero_le i, hDrift, hReg, hReg] at h
    exact h
  have hSEquation (i : Fin (n+1)) (t : ℝ≥0) (ht : t ≤ ρ ω) :
      φ (Sw i t) = φ (Sw i 0) + (Bw i t - Bw i 0) +
        (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator a (b i) φ (Sw i r.toNNReal)) +
        if upper then -stieltjesPrimitive (J i) (fun r => φ' (Sw i r)) t
        else stieltjesPrimitive (J i) (fun r => φ' (Sw i r)) t := by
    refine Fin.cases ?_ (fun j => ?_) i
    · have h1 := stieltjesPrimitive_eq_zero_of_zero_endpoints (L 0) (fun r => φ' (Sw 0 r))
        t (hL0 0) (hLbase t ht)
      have h2 := stieltjesPrimitive_eq_zero_of_zero_endpoints (U 0) (fun r => φ' (Sw 0 r))
        t (hU0 0) (hUbase t ht)
      have h := hSQ 0 t ht
      rw [h1, h2] at h
      cases upper <;> simp only [J, Bool.false_eq_true, ite_false, ite_true, h1, h2, neg_zero, add_zero] <;>
        linarith only [h]
    · have h := hSQ j.succ t ht
      cases upper with
      | false =>
        have hz := stieltjesPrimitive_eq_zero_of_zero_endpoints (U j.succ)
          (fun r => φ' (Sw j.succ r)) t (hU0 j.succ) (hOther j t ht)
        simp only [J, Bool.false_eq_true, ite_false]
        rw [hz] at h
        linarith only [h]
      | true =>
        have hz := stieltjesPrimitive_eq_zero_of_zero_endpoints (L j.succ)
          (fun r => φ' (Sw j.succ r)) t (hL0 j.succ) (hOther j t ht)
        simp only [J, ite_true]
        rw [hz] at h
        linarith only [h]
  let A : EdgeLampertiPrefixData a b c upper (ρ ω) Bw Xw :=
    ⟨fun i => K i ω, fun i => (hKω.1 i).1, fun i => (hKω.1 i).2, hKω.2, hO, hC, hEq⟩
  let A' : EdgeLampertiPrefixData a b c upper (ρ ω) Bw Sw :=
    ⟨J, fun i => by cases upper; exact hLc i; exact hUc i,
      fun i => by cases upper; exact hL0 i; exact hU0 i,
      by cases upper; exact hLbase _ le_rfl; exact hUbase _ le_rfl,
      hSWall, hSContact, hSEquation⟩
  have h0 (i : Fin (n+1)) : Xw i 0 = Sw i 0 :=
    congrFun (hXi.trans hSi.symm) i
  have hSame := EdgeLampertiPrefixData.path_eq R hb hd hc hlu hseg A A' h0 hXR hSR
  intro t ht
  exact funext fun i => hSame i t ht

/-- An actual globally interior trajectory with the normalized reflected
Lamperti equations equals the edge chain through all finite times.
The exhaustion takes the closed exit time of both paths at all ranks. -/
theorem actualEdgeChain_path_eq_of_lampertiEquations
    {x : Fin (n+1) → ℝ}
    (S : ActualEdgeChain hB hBa hind I a b upper (fun _ => x))
    (R : ∀ i, ScalarDiffusionRegularOn a (b i) I)
    {Cb Cd : Fin (n+1) → ℝ≥0}
    (hb : ∀ i, LipschitzOnWith (Cb i) (b i) I)
    (hd : ∀ i, LipschitzOnWith (Cd i) (fun z => deriv a z - b i z) I)
    {c : ℝ} (hc : c ∈ I) (hx : ∀ i, x i ∈ I)
    (X : ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (K : Fin (n+1) → Ω → StieltjesFunction ℝ≥0)
    (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = x)
    (hInside : ∀ᵐ ω ∂μ, ∀ t i, X t ω i ∈ I)
    (hK : ∀ᵐ ω ∂μ, (∀ i, Continuous (K i ω) ∧ K i ω 0 = 0) ∧ ∀ t, K 0 ω t = 0)
    (hOrder : ∀ᵐ ω ∂μ, ∀ (i : Fin n) t,
      if upper then X t ω i.succ ≤ X t ω i.castSucc else X t ω i.castSucc ≤ X t ω i.succ)
    (hContact : ∀ᵐ ω ∂μ, ∀ i : Fin n, ∀ᵐ t ∂(K i.succ ω).measure,
      X t ω i.succ = X t ω i.castSucc)
    (hEquation : ∀ᵐ ω ∂μ, ∀ i (t : ℝ≥0),
      scalarLampertiPrimitive a c (X t ω i) = scalarLampertiPrimitive a c (X 0 ω i) +
        (B i t ω - B i 0 ω) +
        (∫ r in Ioc (0 : ℝ) (t : ℝ),
          scalarDiffusionGenerator a (b i) (scalarLampertiPrimitive a c) (X r.toNNReal ω i)) +
        if upper then -stieltjesPrimitive (K i ω) (fun r => scalarLampertiSlope a (X r ω i)) t
        else stieltjesPrimitive (K i ω) (fun r => scalarLampertiSlope a (X r ω i)) t) :
    ∀ᵐ ω ∂μ, ∀ t, X t ω = S.path t ω := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion (R 0).isOpen (R 0).ordConnected hc
  obtain ⟨D, hD0⟩ := E.exists_with_initial_compact (Set.finite_range x).isCompact
    (show range x ⊆ I from by rintro _ ⟨i, rfl⟩; exact hx i)
  have hInit (j : ℕ) (i : Fin (n+1)) : x i ∈ Ioo (D.lower j) (D.upper j) :=
    Ioo_subset_Ioo (D.lower_antitone (Nat.zero_le j)) (D.upper_monotone (Nat.zero_le j))
      (hD0 (mem_range_self i))
  let τ (Z : ℝ≥0 → Ω → Fin (n+1) → ℝ) (j : ℕ) (i : Fin (n+1)) :=
    scalarInteriorExit (fun t ω => Z t ω i) (D.lower j) (D.upper j) (scalarInteriorHorizon j)
  let ρ (j : ℕ) (ω : Ω) := Finset.univ.inf' Finset.univ_nonempty
    (fun i => min (τ X j i ω) (τ S.path j i ω))
  have hCut (j : ℕ) (ω : Ω) (i : Fin (n+1)) :
      ρ j ω ≤ τ X j i ω ∧ ρ j ω ≤ τ S.path j i ω := by
    have h := Finset.inf'_le (fun i => min (τ X j i ω) (τ S.path j i ω)) (Finset.mem_univ i)
    exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
  have hRange (Z : ℝ≥0 → Ω → Fin (n+1) → ℝ)
      (hZc : ∀ᵐ ω ∂μ, Continuous (fun t => Z t ω)) (hZ0 : ∀ᵐ ω ∂μ, Z 0 ω = x)
      (j : ℕ) (hCutZ : ∀ ω i, ρ j ω ≤ τ Z j i ω) :
      ∀ᵐ ω ∂μ, ∀ i t, t ≤ ρ j ω → Z t ω i ∈ Icc (D.lower j) (D.upper j) := by
    filter_upwards [hZc, hZ0] with ω hC h0 i t ht
    exact scalarInteriorExit_bounds (fun t ω => Z t ω i) (D.lower j) (D.upper j)
      (scalarInteriorHorizon j) ω ((continuous_apply i).comp hC) (scalarInteriorHorizon_pos j)
      (by simpa only [h0] using (hInit j i).1) (by simpa only [h0] using (hInit j i).2)
      (ht.trans (hCutZ ω i))
  have hAll : ∀ᵐ ω ∂μ, ∀ j t, t ≤ ρ j ω → X t ω = S.path t ω := by
    apply ae_all_iff.mpr
    intro j
    exact actualEdgeChain_path_eq_of_lampertiPrefix S R hb hd hc
      ((D.lower_initial j).trans (D.upper_initial j)).le (D.inside j) (ρ j) X K
      hXc hX0 (hRange X hXc hX0 j (fun ω i => (hCut j ω i).1))
      (hRange S.path S.continuous S.initial j (fun ω i => (hCut j ω i).2))
      (hK.mono fun ω h => ⟨h.1, h.2 (ρ j ω)⟩)
      (hOrder.mono fun _ h i t _ => h i t)
      (hContact.mono fun _ h i => ae_restrict_of_ae (h i))
      (hEquation.mono fun _ h i t _ => h i t)
  filter_upwards [hAll, hXc, S.continuous, hInside, S.interior] with ω hEq hX hS hXI hSI
  intro t
  let A := ⋃ i : Fin (n+1), (fun r => X r ω i) '' Icc (0 : ℝ≥0) t
  let C := ⋃ i : Fin (n+1), (fun r => S.path r ω i) '' Icc (0 : ℝ≥0) t
  have hA : IsCompact A := isCompact_iUnion fun i =>
    isCompact_Icc.image ((continuous_apply i).comp hX)
  have hC : IsCompact C := isCompact_iUnion fun i =>
    isCompact_Icc.image ((continuous_apply i).comp hS)
  have hAC : A ∪ C ⊆ I := by
    intro z hz
    rcases hz with hz | hz
    · obtain ⟨i, r, _, rfl⟩ := mem_iUnion.mp hz
      exact hXI r i
    · obtain ⟨i, r, _, rfl⟩ := mem_iUnion.mp hz
      exact hSI r i
  obtain ⟨j, hj⟩ := D.eventually_contains_compact (hA.union hC) hAC
  obtain ⟨h, hh⟩ := scalarInteriorHorizon_covers t
  let k := max j h
  have hTime : t < scalarInteriorHorizon k := hh.trans_le (scalarInteriorHorizon_monotone (le_max_right _ _))
  have hComp := hj k (le_max_left _ _)
  have hClock : t < ρ k ω := by
    apply (Finset.lt_inf'_iff _).mpr
    intro i _
    apply lt_min
    · apply (scalarInteriorExit_survives_iff (fun t ω => X t ω i) _ _ hTime ω
        ((continuous_apply i).comp hX)).mpr
      intro r hr
      exact hComp (Or.inl (mem_iUnion.mpr ⟨i, r, ⟨zero_le, hr⟩, rfl⟩))
    · apply (scalarInteriorExit_survives_iff (fun t ω => S.path t ω i) _ _ hTime ω
        ((continuous_apply i).comp hS)).mpr
      intro r hr
      exact hComp (Or.inr (mem_iUnion.mpr ⟨i, r, ⟨zero_le, hr⟩, rfl⟩))
  exact hEq k t hClock.le

end Actual

/-- The physical nonnegative push magnitude is the Stieltjes function
associated with exactly half the specified local time. -/
def physicalPushOfLocalTime {Ω : Type*} {n : ℕ}
    (localTime : Fin (n+1) → ℝ≥0 → Ω → ℝ) (i : Fin (n+1)) (ω : Ω) :
    StieltjesFunction ℝ≥0 := by
  classical
  exact if h : Continuous (fun t => localTime i t ω) ∧ Monotone (fun t => localTime i t ω) then
    continuousCorrectionStieltjes ⟨fun t => localTime i t ω / 2, h.1.div_const _⟩
      (fun _ _ ht => div_le_div_of_nonneg_right (h.2 ht) (by norm_num))
  else 0

theorem physicalPushOfLocalTime_apply {Ω : Type*} {n : ℕ}
    (localTime : Fin (n+1) → ℝ≥0 → Ω → ℝ) (i : Fin (n+1)) (ω : Ω)
    (hc : Continuous (fun t => localTime i t ω)) (hm : Monotone (fun t => localTime i t ω))
    (t : ℝ≥0) : physicalPushOfLocalTime localTime i ω t = localTime i t ω / 2 := by
  unfold physicalPushOfLocalTime
  rw [dite_eq_left ⟨hc, hm⟩]
  rfl

attribute [local instance] Process.probabilityLaw

/-- Apply the normalized comparison to the exact IPS one-sided regulator
contract. The sign in the residual is the `Direction.sign` and
the physical push is `localTime/2`. -/
theorem ipsEdge_path_eq_of_lampertiEquations
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} (P : Process Ω (n+1))
    {I : Interval} {C : Coefficients} (h : Standing I C (n+1))
    (d : Direction) (x : Fin (n+1) → ℝ) (hx : d.chamber I x)
    {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P.law}
    {F : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted F (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (F s) P.law}
    (S : ActualEdgeChain hB hBa hind I.carrier C.a
      (fun i => (C.atLevel (n+1) (i.val+1)).b) (ipsEdgeSide d) (fun _ => x))
    {c : ℝ} (hc : c ∈ I.carrier) (localTime : Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (hLocal : ∀ᵐ ω ∂P.law, P.path 0 ω = x ∧ (∀ t, d.chamber I (P.path t ω)) ∧
      ∀ i, localTime i 0 ω = 0 ∧ Continuous (fun t => localTime i t ω) ∧
        Monotone (fun t => localTime i t ω) ∧
        (i.val = 0 → ∀ t, localTime i t ω = 0) ∧
        ∀ j : Fin (n+1), j.val + 1 = i.val → ∀ s t, s ≤ t →
          (∀ u ∈ Icc s t, P.path u ω i ≠ P.path u ω j) → localTime i t ω = localTime i s ω)
    (hEquation : ∀ᵐ ω ∂P.law, ∀ i (t : ℝ≥0),
      let φ := scalarLampertiPrimitive C.a c
      φ (P.path t ω i) = φ (P.path 0 ω i) + (B i t ω - B i 0 ω) +
        (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator C.a
          (C.atLevel (n+1) (i.val+1)).b φ (P.path r.toNNReal ω i)) +
        d.sign * stieltjesPrimitive (physicalPushOfLocalTime localTime i ω)
          (fun r => scalarLampertiSlope C.a (P.path r ω i)) t) :
    ∀ᵐ ω ∂P.law, ∀ t, P.path t ω = S.path t ω := by
  let K := physicalPushOfLocalTime localTime
  let Cᵢ (i : Fin (n+1)) := C.atLevel (n+1) (i.val+1)
  have hK (ω : Ω) (i : Fin (n+1)) (hcont : Continuous (fun t => localTime i t ω))
      (hmono : Monotone (fun t => localTime i t ω)) :
      (K i ω : ℝ≥0 → ℝ) = fun t => localTime i t ω / 2 :=
    funext (physicalPushOfLocalTime_apply localTime i ω hcont hmono)
  have hKdata : ∀ᵐ ω ∂P.law, (∀ i, Continuous (K i ω) ∧ K i ω 0 = 0) ∧
      ∀ t, K 0 ω t = 0 := by
    filter_upwards [hLocal] with ω hω
    refine ⟨fun i => ?_, fun t => ?_⟩
    · have h := hω.2.2 i
      rw [hK ω i h.2.1 h.2.2.1]
      exact ⟨h.2.1.div_const _, by simp [h.1]⟩
    · have h := hω.2.2 0
      change (K 0 ω : ℝ≥0 → ℝ) t = 0
      simp [hK ω 0 h.2.1 h.2.2.1, h.2.2.2.1 rfl]
  have hContact : ∀ᵐ ω ∂P.law, ∀ i : Fin n, ∀ᵐ t ∂(K i.succ ω).measure,
      P.path t ω i.succ = P.path t ω i.castSucc := by
    filter_upwards [P.continuous, hLocal, hKdata] with ω hPc hω hKd i
    have h := hω.2.2 i.succ
    have hGap : Continuous (fun t => P.path t ω i.succ - P.path t ω i.castSucc) :=
      ((continuous_apply i.succ).comp hPc).sub ((continuous_apply i.castSucc).comp hPc)
    apply (ae_contact_of_stieltjes_eq_on_intervals (K i.succ ω) ((hKd.1 i.succ).1) hGap ?_).mono
    · exact fun _ he => sub_eq_zero.mp he
    · intro s t hst hAvoid
      have hConst := h.2.2.2.2 i.castSucc (by simp) s t hst
        (fun u hu hEq => hAvoid u hu (sub_eq_zero.mpr hEq))
      change (K i.succ ω : ℝ≥0 → ℝ) s = (K i.succ ω : ℝ≥0 → ℝ) t
      simp [hK ω i.succ h.2.1 h.2.2.1, hConst]
  have hOrder : ∀ᵐ ω ∂P.law, ∀ (i : Fin n) t,
      if ipsEdgeSide d then P.path t ω i.succ ≤ P.path t ω i.castSucc
      else P.path t ω i.castSucc ≤ P.path t ω i.succ := by
    filter_upwards [hLocal] with ω hω i t
    have h := (hω.2.1 t).2
    cases d
    · exact h i.castSucc_le_succ
    · exact h i.castSucc_le_succ
  apply actualEdgeChain_path_eq_of_lampertiEquations S
    (fun i => scalarRegularOfPositive I (Cᵢ i) h.1)
    (fun i => (CanonicalCommonEntrance.drift_lipschitz (Cᵢ i)).lipschitzOnWith)
    (fun i => (CanonicalCommonEntrance.dualDrift_lipschitz (Cᵢ i)).lipschitzOnWith)
    hc hx.1 P.path K P.continuous (hLocal.mono fun _ hω => hω.1)
    (hLocal.mono fun _ hω t => (hω.2.1 t).1)
    hKdata hOrder hContact
  filter_upwards [hEquation] with ω hEq i t
  cases d <;> simpa only [ipsEdgeSide, Direction.sign, Bool.false_eq_true, ite_false, ite_true,
    one_mul, neg_one_mul] using hEq i t

#print axioms oneWall_additive_same_driver_eq
#print axioms oneWall_physical_lamperti_same_driver_eq
#print axioms EdgeLampertiPrefixData.path_eq
#print axioms actualEdgeChain_path_eq_of_lampertiPrefix
#print axioms actualEdgeChain_path_eq_of_lampertiEquations
#print axioms ipsEdge_path_eq_of_lampertiEquations

end ExactSolIPS
