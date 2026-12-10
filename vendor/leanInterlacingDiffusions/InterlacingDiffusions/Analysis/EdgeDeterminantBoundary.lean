module

public import InterlacingDiffusions.Analysis.EdgeDeterminantReflection
import InterlacingDiffusions.Analysis.ScalarCDFMixedFlux
import InterlacingDiffusions.Analysis.ScalarSpeedCumulative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The scalar boundary algebra in §4 of arXiv:1607.07182v3.
The actual adjacent-density identity has the factor exp (−c t).
The analytic premises used here are finite polynomial moments and the
indicated mixed derivative commutation. -/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped Interval Topology

namespace InterlacingDiffusions

/-- The power weight in the (d+1)-fold terminal primitive. -/
def edgePrimitiveWeight (d : ℕ) (y z : ℝ) : ℝ :=
  (y - z) ^ d / (d.factorial : ℝ)

private theorem integral_edgePrimitiveWeight_Icc (d : ℕ) {w y : ℝ}
    (hwy : w ≤ y) :
    (∫ z in Icc w y, edgePrimitiveWeight d y z) = edgePrimitiveWeight (d + 1) y w := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hwy]
  unfold edgePrimitiveWeight
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_left (fun z : ℝ => z ^ d) y, sub_self, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero d), sub_zero, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ]
  rw [div_div]

/-- The positive terminal primitive is an integral of the scalar cumulative
distribution. Absolute integrability follows from the displayed polynomial
moment, with no finiteness assumption on the endpoint of the state interval. -/
theorem integral_edgePrimitiveWeight_cumulative {I : Set ℝ} (hIm : MeasurableSet I)
    (hI : OrdConnected I) {y : ℝ} (hy : y ∈ I) (d : ℕ) {g : ℝ → ℝ}
    (hg : Measurable g)
    (hmom : IntegrableOn (fun w => edgePrimitiveWeight (d + 1) y w * g w) (I ∩ Iic y)) :
    IntegrableOn (fun z => edgePrimitiveWeight d y z * (∫ w in I ∩ Iic z, g w))
      (I ∩ Iic y) ∧
    (∫ z in I ∩ Iic y, edgePrimitiveWeight d y z * (∫ w in I ∩ Iic z, g w)) =
       ∫ w in I ∩ Iic y, edgePrimitiveWeight (d + 1) y w * g w := by
  let U := I ∩ Iic y
  let μ := volume.restrict U
  let A : Set (ℝ × ℝ) := {q | q.1 ≤ q.2}
  let G : ℝ × ℝ → ℝ := A.indicator (fun q => edgePrimitiveWeight d y q.2 * g q.1)
  have hU : MeasurableSet U := hIm.inter measurableSet_Iic
  have hA : MeasurableSet A := measurableSet_le measurable_fst measurable_snd
  have hc : Continuous (edgePrimitiveWeight d y) := by
    unfold edgePrimitiveWeight
    fun_prop
  have hG : Measurable G :=
    ((hc.measurable.comp measurable_snd).mul (hg.comp measurable_fst)).indicator hA
  have hRow (w z : ℝ) :
      G (w,z) = (Ici w).indicator (fun z => edgePrimitiveWeight d y z * g w) z := rfl
  have hColumn (w z : ℝ) :
      G (w,z) = (Iic z).indicator (fun w => edgePrimitiveWeight d y z * g w) w := rfl
  have hcc (w : ℝ) (hw : w ∈ U) : Ici w ∩ U = Icc w y := by
    ext z
    constructor
    · exact fun hz => ⟨hz.1, hz.2.2⟩
    · exact fun hz => ⟨hz.1, hI.out hw.1 hy hz, hz.2⟩
  have hw_nonneg {d' : ℕ} {z : ℝ} (hz : z ∈ U) : 0 ≤ edgePrimitiveWeight d' y z :=
    div_nonneg (pow_nonneg (sub_nonneg.mpr hz.2) _) (by positivity)
  have hNorm (w z : ℝ) (hz : z ∈ U) :
      ‖G (w,z)‖ = (Ici w).indicator (fun z => edgePrimitiveWeight d y z * ‖g w‖) z := by
    rw [hRow]
    by_cases hzw : z ∈ Ici w
    · simp only [indicator_of_mem hzw, norm_mul, Real.norm_of_nonneg (hw_nonneg hz)]
    · simp only [indicator_of_notMem hzw, norm_zero]
  have hTail (w : ℝ) (hw : w ∈ U) (a : ℝ) :
      (∫ z, (Ici w).indicator (fun z => edgePrimitiveWeight d y z * a) z ∂μ) =
        edgePrimitiveWeight (d + 1) y w * a := by
    dsimp only [μ]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      hcc w hw, integral_mul_const, integral_edgePrimitiveWeight_Icc d hw.2]
  have hi : Integrable G (μ.prod μ) := by
    refine (integrable_prod_iff hG.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) hU] with w hw
      simp_rw [hRow]
      apply (integrable_indicator_iff measurableSet_Ici).2
      unfold IntegrableOn
      dsimp only [μ]
      rw [Measure.restrict_restrict measurableSet_Ici, hcc w hw]
      exact (hc.mul continuous_const).continuousOn.integrableOn_Icc
    · refine (hmom.norm).congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) hU] with w hw
      rw [norm_mul, Real.norm_of_nonneg (hw_nonneg hw), ← hTail w hw ‖g w‖]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) hU] with z hz
      exact (hNorm w z hz).symm
  have hcolumn : ∀ᵐ z ∂μ,
      (∫ w, G (w,z) ∂μ) = edgePrimitiveWeight d y z * (∫ w in I ∩ Iic z, g w) := by
    filter_upwards [ae_restrict_mem (μ := volume) hU] with z hz
    simp_rw [hColumn]
    dsimp only [μ]
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hset : Iic z ∩ U = I ∩ Iic z := by
      ext w
      exact ⟨fun hw => ⟨hw.2.1, hw.1⟩, fun hw => ⟨hw.2, hw.1, hw.2.trans hz.2⟩⟩
    rw [hset, integral_const_mul]
  have hrow : ∀ᵐ w ∂μ,
      (∫ z, G (w,z) ∂μ) = edgePrimitiveWeight (d + 1) y w * g w := by
    filter_upwards [ae_restrict_mem (μ := volume) hU] with w hw
    simp only [hRow, hTail w hw (g w)]
  refine ⟨hi.integral_prod_right.congr hcolumn, ?_⟩
  change (∫ z, edgePrimitiveWeight d y z * (∫ w in I ∩ Iic z, g w) ∂μ) =
    ∫ w, edgePrimitiveWeight (d + 1) y w * g w ∂μ
  rw [← integral_congr_ae hcolumn, ← integral_integral_swap
    (f := fun w z => G (w,z)) hi]
  exact integral_congr_ae hrow

/-- The positive index one is precisely the scalar lower cumulative. -/
@[simp] theorem edgeLowerScalarEntry_one (I : Set ℝ) (p : ℝ → ℝ → ℝ → ℝ)
    (t x y : ℝ) :
    edgeLowerScalarEntry I p 1 t x y = ∫ z in I ∩ Iic y, p t x z := by
  norm_num [edgeLowerScalarEntry]

/-- For a nonpositive index, the adjacent relation at the density level
implies the exact row derivative. Commutation of the (x)-derivative with
the indicated terminal derivatives is a separate hypothesis. -/
theorem hasDerivAt_edgeLowerScalarEntry_nonpositive (I : Set ℝ)
    (p prev : ℝ → ℝ → ℝ → ℝ) {m : ℤ} (hm : m ≤ 0) (t x y q : ℝ)
    (hdiff : DifferentiableAt ℝ (fun r => iteratedDeriv (-m).toNat (p t r) y) x)
    (hcommute : deriv (fun r => iteratedDeriv (-m).toNat (p t r) y) x =
      iteratedDeriv (-m).toNat (fun z => deriv (fun r => p t r z) x) y)
    (hstep : (fun z => deriv (fun r => p t r z) x) =ᶠ[𝓝 y]
      fun z => q * deriv (prev t x) z) :
    HasDerivAt (fun r => edgeLowerScalarEntry I p m t r y)
      (q * edgeLowerScalarEntry I prev (m - 1) t x y) x := by
  have hm' : ¬ 0 < m - 1 := by omega
  have hindex : (-(m - 1)).toNat = (-m).toNat + 1 := by omega
  simp only [edgeLowerScalarEntry, ite_eq_right (not_lt.mpr hm), ite_eq_right hm', hindex]
  have hd := hdiff.hasDerivAt
  rw [hcommute, hstep.iteratedDeriv_eq (-m).toNat, iteratedDeriv_const_mul_field,
    ← iteratedDeriv_succ'] at hd
  exact hd

/-- The positive terminal index is related to the power of the integration
weight by a shift of one. -/
theorem edgeLowerScalarEntry_nat_add_one (I : Set ℝ) (p : ℝ → ℝ → ℝ → ℝ)
    (d : ℕ) (t x y : ℝ) :
    edgeLowerScalarEntry I p ((d : ℤ) + 1) t x y =
      ∫ z in I ∩ Iic y, edgePrimitiveWeight d y z * p t x z := by
  have hpos : (0 : ℤ) < d + 1 := by omega
  have hind : ((d : ℤ) + 1 - 1).toNat = d := by omega
  simp only [edgeLowerScalarEntry, ite_eq_left hpos, hind, edgePrimitiveWeight]

/-- The case of index (1) is exactly the corrected differentiated CDF
relation (54), with the indicated proportionality factor. -/
theorem hasDerivAt_edgeLowerScalarEntry_one_of_cumulative
    (I : Set ℝ) (p prev : ℝ → ℝ → ℝ → ℝ) (t x y q : ℝ)
    (hcdf : HasDerivAt (fun r => ∫ z in I ∩ Iic y, p t r z)
      (q * prev t x y) x) :
    HasDerivAt (fun r => edgeLowerScalarEntry I p 1 t r y)
      (q * edgeLowerScalarEntry I prev (1 - 1) t x y) x := by
  simpa [edgeLowerScalarEntry, zero_lt_one, iteratedDeriv_zero] using hcdf

/-- Differentiating the adjacent scalar cumulative relation in the terminal
variable gives the density relation. The existing finite-rectangle FTC
argument needs only the interior joint continuity of the scalar density and
its source derivative. It does not differentiate an improper tail. -/
theorem edgeSource_density_deriv_of_cumulative
    {I : Set ℝ} (hI : IsOpen I) (hIC : OrdConnected I)
    (p prev : ℝ → ℝ → ℝ → ℝ) (t x y q : ℝ) (hx : x ∈ I) (hy : y ∈ I)
    (hcdf : ∀ r ∈ I, ∀ z ∈ I,
      HasDerivAt (fun s => ∫ w in I ∩ Iic z, p t s w) (q * prev t r z) r)
    (hpInt : ∀ r ∈ I, ∀ z ∈ I, IntegrableOn (p t r) (I ∩ Iic z))
    (hp : ContinuousOn (uncurry (p t)) (I ×ˢ I))
    (hpDiff : ∀ r ∈ I, ∀ z ∈ I, DifferentiableAt ℝ (fun s => p t s z) r)
    (hdp : ContinuousOn (fun u : ℝ × ℝ => deriv (fun r => p t r u.2) u.1)
      (I ×ˢ I)) :
    (fun z => deriv (fun r => p t r z) x) =ᶠ[𝓝 y]
      fun z => q * deriv (prev t x) z := by
  let F (r z : ℝ) := ∫ w in I ∩ Iic z, p t r w
  let dp (r z : ℝ) := deriv (fun s => p t s z) r
  have ht : ∀ z ∈ I, ∀ r ∈ I, HasDerivAt (F r) (p t r z) z := by
    intro z hz r hr
    have hpr : ContinuousOn (p t r) I :=
      hp.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hw => ⟨hr,hw⟩)
    have hd := hasDerivAt_speedCumulative hI hIC (fun _ => (1 : ℝ)) (p t r)
      (by simpa only [one_mul] using hpr) (by simpa only [one_mul] using hpInt r hr) hz
    change HasDerivAt (fun z => ∫ w in I ∩ id ⁻¹' Iic z, (1 : ℝ) * p t r w)
      (1 * p t r z) z at hd
    simpa only [F, preimage_id_eq, id_eq, one_mul] using hd
  filter_upwards [hI.mem_nhds hy] with z hz
  have hd := hasDerivAt_reversed_dual_of_cumulative hI hIC hI F (p t)
    (fun z r => -q * prev t r z) dp ht
    (fun w hw r hr => by simpa only [neg_mul, neg_neg] using hcdf r hr w hw)
    (fun w hw r hr => (hpDiff r hr w hw).hasDerivAt) hp hdp hz hx
  have hq : HasDerivAt (fun w => q * prev t x w) (dp x z) z := by
    simpa only [Pi.neg_def, neg_mul, neg_neg] using hd.neg
  simpa only [dp, deriv_const_mul_field] using hq.deriv.symm

end InterlacingDiffusions
