module

public import InterlacingDiffusions.Analysis.EdgeDeterminantBoundary
public import InterlacingDiffusions.Analysis.ScalarDiffusionExhaustion
import InterlacingDiffusions.Analysis.ScalarSpeedCumulative
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod

/-! Terminal primitives for the edge determinants. The primitive
recurrence uses actual integrability at the potentially infinite
state-space endpoint. -/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped Interval Topology ContDiff

namespace InterlacingDiffusions

private theorem integral_edgePrimitiveWeight_from {w y : ℝ} (hwy : w ≤ y) (d : ℕ) :
    (∫ v in Icc w y, edgePrimitiveWeight d v w) = edgePrimitiveWeight (d + 1) y w := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hwy]
  unfold edgePrimitiveWeight
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun z : ℝ => z ^ d) w, sub_self, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero d), sub_zero, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ]
  rw [div_div]

/-- Integration of each lower-tail terminal primitive gives the next one.
The assumed polynomial moment is the whole absolute Fubini bound. -/
theorem integral_edgeLowerScalarEntry_nat_add_one
    {I : Set ℝ} (hI : MeasurableSet I) (hIC : OrdConnected I)
    (p : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) (hp : Measurable (p t x))
    (d : ℕ) {y : ℝ} (hy : y ∈ I)
    (hmom : IntegrableOn (fun w => edgePrimitiveWeight (d + 1) y w * p t x w) (I ∩ Iic y)) :
    IntegrableOn (edgeLowerScalarEntry I p ((d : ℤ) + 1) t x) (I ∩ Iic y) ∧
    (∫ z in I ∩ Iic y, edgeLowerScalarEntry I p ((d : ℤ) + 1) t x z) =
      edgeLowerScalarEntry I p (((d+1 : ℕ) : ℤ) + 1) t x y := by
  let U := I ∩ Iic y
  let μ := volume.restrict U
  let G (q : ℝ × ℝ) :=
    {q : ℝ × ℝ | q.1 ≤ q.2}.indicator (fun q => edgePrimitiveWeight d q.2 q.1 * p t x q.1) q
  have hU : MeasurableSet U := hI.inter measurableSet_Iic
  have hM : Measurable G :=
    ((show Continuous fun q : ℝ × ℝ => edgePrimitiveWeight d q.2 q.1 by
      unfold edgePrimitiveWeight
      fun_prop).measurable.mul (hp.comp measurable_fst)).indicator
      (measurableSet_le measurable_fst measurable_snd)
  have hRow (w z : ℝ) :
      G (w,z) = (Ici w).indicator (fun z => edgePrimitiveWeight d z w * p t x w) z := rfl
  have hCol (w z : ℝ) :
      G (w,z) = (Iic z).indicator (fun w => edgePrimitiveWeight d z w * p t x w) w := rfl
  have hcc (w : ℝ) (hw : w ∈ U) : Ici w ∩ U = Icc w y := by
    ext z
    exact ⟨fun hz => ⟨hz.1,hz.2.2⟩,fun hz => ⟨hz.1,hIC.out hw.1 hy hz,hz.2⟩⟩
  have hTail (w : ℝ) (hw : w ∈ U) (c : ℝ) :
      (∫ z, (Ici w).indicator (fun z => edgePrimitiveWeight d z w * c) z ∂μ) =
        edgePrimitiveWeight (d + 1) y w * c := by
    dsimp only [μ]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      hcc w hw, integral_mul_const, integral_edgePrimitiveWeight_from hw.2]
  have hWeight (k : ℕ) {w z : ℝ} (hwz : w ≤ z) : 0 ≤ edgePrimitiveWeight k z w :=
    div_nonneg (pow_nonneg (sub_nonneg.mpr hwz) _) (by positivity)
  have hNorm (w z : ℝ) :
      ‖G (w,z)‖ = (Ici w).indicator (fun z => edgePrimitiveWeight d z w * ‖p t x w‖) z := by
    rw [hRow]
    by_cases hwz : z ∈ Ici w
    · simp only [indicator_of_mem hwz,norm_mul,Real.norm_of_nonneg (hWeight _ hwz)]
    · simp only [indicator_of_notMem hwz,norm_zero]
  have hG : Integrable G (μ.prod μ) := by
    refine (integrable_prod_iff hM.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) hU] with w hw
      simp_rw [hRow]
      apply (integrable_indicator_iff measurableSet_Ici).2
      unfold IntegrableOn
      dsimp only [μ]
      rw [Measure.restrict_restrict measurableSet_Ici, hcc w hw]
      exact (show Continuous (fun z => edgePrimitiveWeight d z w * p t x w) by
        unfold edgePrimitiveWeight
        fun_prop).integrableOn_Icc
    · refine hmom.norm.congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) hU] with w hw
      rw [norm_mul, Real.norm_of_nonneg (hWeight _ hw.2), ← hTail w hw ‖p t x w‖]
      exact integral_congr_ae (Eventually.of_forall fun z => (hNorm w z).symm)
  have hColumn : ∀ᵐ z ∂μ,
      (∫ w, G (w,z) ∂μ) = edgeLowerScalarEntry I p ((d : ℤ) + 1) t x z := by
    filter_upwards [ae_restrict_mem (μ := volume) hU] with z hz
    simp_rw [hCol]
    dsimp only [μ]
    rw [edgeLowerScalarEntry_nat_add_one,integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    have hset : Iic z ∩ U = I ∩ Iic z := by
      ext w
      exact ⟨fun hw => ⟨hw.2.1,hw.1⟩,fun hw => ⟨hw.2,hw.1,hw.2.trans hz.2⟩⟩
    rw [hset]
  have hR : ∀ᵐ w ∂μ, (∫ z, G (w,z) ∂μ) = edgePrimitiveWeight (d+1) y w * p t x w := by
    filter_upwards [ae_restrict_mem (μ := volume) hU] with w hw
    simp only [hRow,hTail w hw]
  refine ⟨hG.integral_prod_right.congr hColumn,?_⟩
  rw [edgeLowerScalarEntry_nat_add_one]
  change (∫ z, edgeLowerScalarEntry I p ((d : ℤ)+1) t x z ∂μ) =
    ∫ w, edgePrimitiveWeight (d+1) y w * p t x w ∂μ
  rw [← integral_congr_ae hColumn, ← integral_integral_swap (f := fun w z => G (w,z)) hG]
  exact integral_congr_ae hR

/-- The index shift in the lower edge entries is a genuine terminal
derivative, for every integer index. -/
theorem hasDerivAt_edgeLowerScalarEntry_terminal
    {I : Set ℝ} (hI : IsOpen I) (hIC : OrdConnected I)
    (p : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) (hp : Measurable (p t x))
    (hc : ContDiffOn ℝ ∞ (p t x) I)
    (hmom : ∀ d : ℕ, ∀ y ∈ I,
      IntegrableOn (fun w => edgePrimitiveWeight d y w * p t x w) (I ∩ Iic y))
    (m : ℤ) {y : ℝ} (hy : y ∈ I) :
    HasDerivAt (edgeLowerScalarEntry I p (m + 1) t x)
      (edgeLowerScalarEntry I p m t x y) y := by
  have hPos : ∀ d : ℕ, ∀ y ∈ I,
      HasDerivAt (edgeLowerScalarEntry I p ((d : ℤ) + 1) t x)
        (edgeLowerScalarEntry I p (d : ℤ) t x y) y := by
    intro d
    induction d with
    | zero =>
      intro y hy
      have h0 : ∀ z ∈ I, IntegrableOn (p t x) (I ∩ Iic z) := by
        intro z hz
        simpa [edgePrimitiveWeight] using hmom 0 z hz
      have hd := hasDerivAt_speedCumulative hI hIC (fun _ => 1) (p t x)
        (by simpa only [one_mul] using hc.continuousOn)
        (by simpa only [one_mul] using h0) hy
      change HasDerivAt (fun v => ∫ w in I ∩ id ⁻¹' Iic v, (1 : ℝ) * p t x w) _ y at hd
      change HasDerivAt (fun v => edgeLowerScalarEntry I p ((0:ℤ)+1) t x v)
        (edgeLowerScalarEntry I p 0 t x y) y
      simpa [edgeLowerScalarEntry_one,edgeLowerScalarEntry] using hd
    | succ d ih =>
      intro y hy
      let F := edgeLowerScalarEntry I p ((d : ℤ) + 1) t x
      have hC : ContinuousOn F I := HasDerivAt.continuousOn ih
      have hi (v : ℝ) (hv : v ∈ I) := integral_edgeLowerScalarEntry_nat_add_one hI.measurableSet
        hIC p t x hp d hv (hmom (d+1) v hv)
      have hd := hasDerivAt_speedCumulative hI hIC (fun _ => 1) F
        (by simpa only [one_mul] using hC)
        (by simpa only [one_mul] using fun v hv => (hi v hv).1) hy
      change HasDerivAt (fun v => ∫ w in I ∩ id ⁻¹' Iic v, (1 : ℝ) * F w) _ y at hd
      have hd' : HasDerivAt (fun z => ∫ w in I ∩ Iic z,F w) (F y) y := by
        simpa only [preimage_id_eq, id_eq, one_mul] using hd
      have he : HasDerivAt (edgeLowerScalarEntry I p ((d.succ : ℤ) + 1) t x) (F y) y :=
        hd'.congr_of_eventuallyEq (by
          filter_upwards [hI.mem_nhds hy] with v hv
          exact (hi v hv).2.symm)
      simpa only [F,Nat.cast_succ] using he
  by_cases hm : 0 ≤ m
  · rw [← Int.toNat_of_nonneg hm]
    exact hPos _ y hy
  · have hm0 : ¬ 0 < m := by omega
    have hm1 : ¬ 0 < m+1 := by omega
    have hidx : (-m).toNat = (-(m+1)).toNat + 1 := by omega
    have hD : DifferentiableAt ℝ (iteratedDeriv (-(m+1)).toNat (p t x)) y := by
      rw [iteratedDeriv_eq_equiv_comp]
      apply DifferentiableAt.comp
      · let C := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin (-(m+1)).toNat) ℝ).symm.toContinuousLinearEquiv
        exact C.toContinuousLinearMap.differentiableAt
      · apply (hc.contDiffAt (hI.mem_nhds hy)).differentiableAt_iteratedFDeriv
        exact_mod_cast (WithTop.coe_lt_top (a := (-(m+1)).toNat))
    change HasDerivAt (fun v => edgeLowerScalarEntry I p (m+1) t x v) _ y
    simp only [edgeLowerScalarEntry,ite_eq_right hm0,ite_eq_right hm1,hidx,iteratedDeriv_succ]
    exact hD.hasDerivAt

/-- Every positive lower primitive tends to zero along an interior
exhaustion of the left endpoint. The endpoint may be infinite. -/
theorem tendsto_edgeLowerScalarEntry_left_exhaustion
    {I : Set ℝ} (hI : MeasurableSet I) {z : ℝ}
    (E : ScalarInteriorExhaustion I z)
    (p : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) (hp : Measurable (p t x))
    (d : ℕ)
    (hmom : IntegrableOn (fun w => edgePrimitiveWeight d z w * p t x w) (I ∩ Iic z)) :
    Tendsto (fun m => edgeLowerScalarEntry I p ((d : ℤ)+1) t x (E.lower m)) atTop (𝓝 0) := by
  let U := I ∩ Iic z
  let μ := volume.restrict U
  let G (m : ℕ) := (Iic (E.lower m)).indicator
    (fun w => edgePrimitiveWeight d (E.lower m) w * p t x w)
  have hU : MeasurableSet U := hI.inter measurableSet_Iic
  have hMeas (m : ℕ) : Measurable (G m) :=
    ((show Continuous (edgePrimitiveWeight d (E.lower m)) by
      unfold edgePrimitiveWeight
      fun_prop).measurable.mul hp).indicator measurableSet_Iic
  have hDom (m : ℕ) : ∀ᵐ w ∂μ, ‖G m w‖ ≤ ‖edgePrimitiveWeight d z w * p t x w‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) hU] with w hw
    by_cases hw' : w ∈ Iic (E.lower m)
    · rw [show G m w = edgePrimitiveWeight d (E.lower m) w * p t x w from indicator_of_mem hw' _]
      simp only [norm_mul, edgePrimitiveWeight]
      have hl : 0 ≤ (E.lower m - w)^d / (d.factorial : ℝ) :=
        div_nonneg (pow_nonneg (sub_nonneg.mpr hw') _) (by positivity)
      have hz : 0 ≤ (z - w)^d / (d.factorial : ℝ) :=
        div_nonneg (pow_nonneg (sub_nonneg.mpr hw.2) _) (by positivity)
      rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hz]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hw') (sub_le_sub_right (E.lower_initial m).le w) _)
        (by positivity)
    · rw [show G m w = 0 from indicator_of_notMem hw' _,norm_zero]
      exact norm_nonneg _
  have hPt : ∀ᵐ w ∂μ, Tendsto (fun m => G m w) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) hU] with w hw
    obtain ⟨N,hN⟩ := E.covers w hw.1
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with m hm
    have hm' : w ∉ Iic (E.lower m) := not_le_of_gt ((E.lower_antitone hm).trans_lt hN.1)
    exact (indicator_of_notMem hm' _).symm
  have hLim := tendsto_integral_filter_of_dominated_convergence
    (fun w => ‖edgePrimitiveWeight d z w * p t x w‖) (μ := μ)
    (Eventually.of_forall fun m => (hMeas m).aestronglyMeasurable)
    (Eventually.of_forall hDom) hmom.norm hPt
  rw [integral_zero] at hLim
  apply hLim.congr
  intro m
  rw [edgeLowerScalarEntry_nat_add_one]
  change (∫ w, (Iic (E.lower m)).indicator _ w ∂volume.restrict U) = _
  rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  have heq : Iic (E.lower m) ∩ U = I ∩ Iic (E.lower m) := by
    ext w
    exact ⟨fun hw => ⟨hw.2.1,hw.1⟩,
      fun hw => ⟨hw.2,hw.1,hw.2.trans (E.lower_initial m).le⟩⟩
  rw [heq]

/-- Borel measurability of a lower scalar entry in its terminal variable,
including the measurable totalized derivatives outside the state interval. -/
theorem measurable_edgeLowerScalarEntry_terminal {I : Set ℝ} (hI : MeasurableSet I)
    (p : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) (hp : Measurable (p t x)) (m : ℤ) :
    Measurable (edgeLowerScalarEntry I p m t x) := by
  by_cases hm : 0 < m
  · let d := (m - 1).toNat
    let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' I ∩ {q | q.2 ≤ q.1}
    let G := S.indicator (fun q => edgePrimitiveWeight d q.1 q.2 * p t x q.2)
    have hS : MeasurableSet S := (measurable_snd hI).inter
      (measurableSet_le measurable_snd measurable_fst)
    have hG : Measurable G := ((show Continuous (fun q : ℝ × ℝ =>
      edgePrimitiveWeight d q.1 q.2) by unfold edgePrimitiveWeight; fun_prop).measurable.mul
      (hp.comp measurable_snd)).indicator hS
    have hEq (y : ℝ) : (∫ w, G (y,w)) = edgeLowerScalarEntry I p m t x y := by
      change (∫ w, (I ∩ Iic y).indicator (fun w => edgePrimitiveWeight d y w * p t x w) w) = _
      rw [integral_indicator (hI.inter measurableSet_Iic)]
      simp only [edgeLowerScalarEntry, ite_eq_left hm, edgePrimitiveWeight, d]
    simpa only [hEq] using (hG.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  · let d := (-m).toNat
    have hd : Measurable (iteratedDeriv d (p t x)) := by
      induction d with
      | zero => simpa only [iteratedDeriv_zero] using hp
      | succ d _ => rw [iteratedDeriv_succ]; exact measurable_deriv _
    have he : edgeLowerScalarEntry I p m t x = iteratedDeriv d (p t x) := by
      funext y
      simp only [edgeLowerScalarEntry,ite_eq_right hm,d]
    rwa [he]

/-- The upper scalar entry is Borel measurable by spatial reflection. -/
theorem measurable_edgeUpperScalarEntry_terminal {I : Set ℝ} (hI : MeasurableSet I)
    (p : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) (hp : Measurable (p t x)) (m : ℤ) :
    Measurable (edgeUpperScalarEntry I p m t x) := by
  have hp' : Measurable (edgeReflectDensity p t (-x)) := by
    change Measurable (fun w => edgeReflectDensity p t (-x) w)
    simpa only [edgeReflectDensity,neg_neg,Function.comp_def] using hp.comp measurable_neg
  have h := (measurable_edgeLowerScalarEntry_terminal (measurable_neg hI)
    (edgeReflectDensity p) t (-x) hp' m).comp measurable_neg
  have hEq : edgeUpperScalarEntry I p m t x = fun y => (-1 : ℝ)^m *
      edgeLowerScalarEntry ((fun w : ℝ => -w) ⁻¹' I) (edgeReflectDensity p) m t (-x) (-y) :=
    funext (edgeUpperScalarEntry_eq_reflected I p m t x)
  rw [hEq]
  exact h.const_mul _

end InterlacingDiffusions
