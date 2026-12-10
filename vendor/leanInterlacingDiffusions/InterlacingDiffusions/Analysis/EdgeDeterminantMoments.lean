module

public import InterlacingDiffusions.Analysis.EdgeDeterminantBoundary
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The differentiated higher primitives in (53) need finite moments.
Monotonicity of the preceding scalar CDF suffices for the interchange on an
unbounded state interval. -/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped Interval Topology

namespace InterlacingDiffusions

/-- If the preceding CDF is continuous and antitone in the source, then its
integrated terminal moments are continuous. For each derivative point the
CDF at any fixed smaller source bounds the integrand near that point. -/
theorem continuousOn_edgeLowerScalarEntry_nat_add_one_of_antitone
    {I : Set ℝ} (hI : IsOpen I) (hIC : OrdConnected I)
    (p : ℝ → ℝ → ℝ → ℝ) (d : ℕ) (t y : ℝ) (hy : y ∈ I)
    (hp : ∀ r ∈ I, Measurable (p t r) ∧ IntegrableOn
      (fun w => edgePrimitiveWeight d y w * p t r w) (I ∩ Iic y))
    (hpn : ∀ r ∈ I, ∀ z ∈ I, 0 ≤ p t r z)
    (hcdf : ∀ z ∈ I,
      ContinuousOn (fun r => ∫ w in I ∩ Iic z, p t r w) I ∧
      AntitoneOn (fun r => ∫ w in I ∩ Iic z, p t r w) I) :
    ContinuousOn (fun r => edgeLowerScalarEntry I p ((d : ℤ) + 1) t r y) I := by
  cases d with
  | zero => simpa only [Nat.cast_zero, zero_add, edgeLowerScalarEntry_one] using (hcdf y hy).1
  | succ d =>
      intro x hx
      obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hI.mem_nhds hx)
      let v := x - ε
      have hvx : v < x := sub_lt_self _ hε
      have hvI : v ∈ I := by
        apply hsub
        rw [Metric.mem_closedBall, Real.dist_eq, show v - x = -ε by dsimp [v]; ring,
          abs_neg, abs_of_nonneg hε.le]
      let μ : Measure ℝ := volume.restrict (I ∩ Iic y)
      let F (r z : ℝ) := edgePrimitiveWeight d y z * (∫ w in I ∩ Iic z, p t r w)
      have hU : MeasurableSet (I ∩ Iic y) := hI.measurableSet.inter measurableSet_Iic
      have hF (r : ℝ) (hr : r ∈ I) : Integrable (F r) μ ∧
          (∫ z, F r z ∂μ) = edgeLowerScalarEntry I p ((d.succ : ℤ) + 1) t r y := by
        rw [edgeLowerScalarEntry_nat_add_one]
        exact integral_edgePrimitiveWeight_cumulative hI.measurableSet hIC hy d (hp r hr).1
          (hp r hr).2
      have hnonneg (r : ℝ) (hr : r ∈ I) {z : ℝ} (hz : z ∈ I ∩ Iic y) : 0 ≤ F r z := by
        apply mul_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hz.2) _) (by positivity))
        exact integral_nonneg_of_ae (by
          filter_upwards [ae_restrict_mem (μ := volume) (hI.measurableSet.inter measurableSet_Iic)]
            with w hw using hpn r hr w hw.1)
      have hlim : Tendsto (fun r => ∫ z, F r z ∂μ) (𝓝 x) (𝓝 (∫ z, F x z ∂μ)) := by
        apply tendsto_integral_filter_of_dominated_convergence (F v)
        · filter_upwards [hI.mem_nhds hx] with r hr using (hF r hr).1.aestronglyMeasurable
        · filter_upwards [hI.mem_nhds hx, lt_mem_nhds hvx] with r hr hvr
          filter_upwards [ae_restrict_mem (μ := volume) hU] with z hz
          rw [Real.norm_of_nonneg (hnonneg r hr hz)]
          exact mul_le_mul_of_nonneg_left ((hcdf z hz.1).2 hvI hr hvr.le)
            (div_nonneg (pow_nonneg (sub_nonneg.mpr hz.2) _) (by positivity))
        · exact (hF v hvI).1
        · filter_upwards [ae_restrict_mem (μ := volume) hU] with z hz
          exact (((hcdf z hz.1).1.continuousAt (hI.mem_nhds hx)).const_mul
            (edgePrimitiveWeight d y z)).tendsto
      rw [(hF x hx).2] at hlim
      have hlim' := hlim.congr' (by
        filter_upwards [hI.mem_nhds hx] with r hr using (hF r hr).2)
      exact (show ContinuousAt _ x from hlim').continuousWithinAt

/-- The derivative of every scalar entry at index at least two follows
from the differentiated CDF and continuity of the preceding weighted
moment. The proof uses finite-interval FTC and Fubini. -/
theorem hasDerivAt_edgeLowerScalarEntry_nat_add_two_of_moment_continuity
    {I : Set ℝ} (hI : IsOpen I) (hIC : OrdConnected I)
    (p prev : ℝ → ℝ → ℝ → ℝ) (d : ℕ) (t x y q : ℝ) (hx : x ∈ I) (hy : y ∈ I)
    (hcdf : ∀ r ∈ I, ∀ z ∈ I,
      HasDerivAt (fun s => ∫ w in I ∩ Iic z, p t s w) (q * prev t r z) r)
    (hp : ∀ r ∈ I, Measurable (p t r) ∧ IntegrableOn
      (fun w => edgePrimitiveWeight (d + 1) y w * p t r w) (I ∩ Iic y))
    (hprev : ∀ r ∈ I, IntegrableOn
      (fun z => edgePrimitiveWeight d y z * prev t r z) (I ∩ Iic y))
    (hprev0 : ∀ r ∈ I, ∀ z ∈ I, 0 ≤ prev t r z)
    (hprevM : Measurable (uncurry (prev t)))
    (hprevC : ∀ z ∈ I, ContinuousOn (fun r => prev t r z) I)
    (hMomentC : ContinuousOn (fun r => edgeLowerScalarEntry I prev ((d : ℤ) + 1) t r y) I) :
    HasDerivAt (fun r => edgeLowerScalarEntry I p ((d : ℤ) + 2) t r y)
      (q * edgeLowerScalarEntry I prev ((d : ℤ) + 1) t x y) x := by
  let U := I ∩ Iic y
  let μ : Measure ℝ := volume.restrict U
  let F (r z : ℝ) := edgePrimitiveWeight d y z * (∫ w in I ∩ Iic z, p t r w)
  let Q (r z : ℝ) := edgePrimitiveWeight d y z * prev t r z
  let M (r : ℝ) := ∫ z, Q r z ∂μ
  let S (r : ℝ) := edgeLowerScalarEntry I p ((d : ℤ) + 2) t r y
  have hMC : ContinuousOn M I := by simpa only [edgeLowerScalarEntry_nat_add_one] using hMomentC
  have hFm (r : ℝ) (hr : r ∈ I) : Integrable (F r) μ ∧ (∫ z, F r z ∂μ) = S r := by
    unfold S
    rw [show (d : ℤ) + 2 = ((d+1 : ℕ) : ℤ) + 1 by simp; ring,
      edgeLowerScalarEntry_nat_add_one]
    exact integral_edgePrimitiveWeight_cumulative hI.measurableSet hIC hy d (hp r hr).1 (hp r hr).2
  have hU : MeasurableSet U := hI.measurableSet.inter measurableSet_Iic
  have hwm : Measurable (edgePrimitiveWeight d y) := by
    unfold edgePrimitiveWeight
    fun_prop
  have hQm : Measurable (uncurry Q) := (hwm.comp measurable_snd).mul hprevM
  have hcalc (r : ℝ) (hr : r ∈ I) : S r - S x = q * (∫ s in x..r, M s) := by
    let ν : Measure ℝ := volume.restrict (uIoc x r)
    have hJ : uIcc x r ⊆ I := hIC.uIcc_subset hx hr
    have hQi : Integrable (uncurry Q) (ν.prod μ) := by
      refine (integrable_prod_iff hQm.aestronglyMeasurable).2 ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with s hs
        exact hprev s (hJ (uIoc_subset_uIcc hs))
      · refine ((hMC.mono hJ).integrableOn_compact isCompact_uIcc |>.mono_set uIoc_subset_uIcc).congr ?_
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with s hs
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) hU] with z hz
        have hweight : 0 ≤ edgePrimitiveWeight d y z :=
          div_nonneg (pow_nonneg (sub_nonneg.mpr hz.2) _) (by positivity)
        exact (Real.norm_of_nonneg (mul_nonneg hweight (hprev0 s (hJ (uIoc_subset_uIcc hs)) z hz.1))).symm
    rw [← (hFm r hr).2, ← (hFm x hx).2, ← integral_sub (hFm r hr).1 (hFm x hx).1]
    change (∫ z, F r z - F x z ∂μ) = q * ∫ s in x..r, ∫ z, Q s z ∂μ
    rw [intervalIntegral_integral_swap hQi, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) hU] with z hz
    have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hcdf s (hJ hs) z hz.1)
      ((continuousOn_const.mul ((hprevC z hz.1).mono hJ)).intervalIntegrable)
    dsimp only [F, Q]
    rw [← mul_sub, ← hd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hd := intervalIntegral.integral_hasDerivAt_right (a := x) (b := x) IntervalIntegrable.refl
    (hMC.stronglyMeasurableAtFilter hI x hx) (hMC.continuousAt (hI.mem_nhds hx))
  rw [edgeLowerScalarEntry_nat_add_one]
  change HasDerivAt S (q * M x) x
  apply ((hd.const_mul q).add_const (S x)).congr_of_eventuallyEq
  filter_upwards [hI.mem_nhds hx] with r hr
  rw [← hcalc r hr]
  ring

/-- Corrected cumulative identities at two adjacent ranks suffice for
the higher positive entries. Finite polynomial moments at the two ranks
supply all tail integrability. The density at the earlier rank gives
the sign of the preceding rank's CDF derivative. -/
theorem hasDerivAt_edgeLowerScalarEntry_nat_add_two_of_cumulatives
    {I : Set ℝ} (hI : IsOpen I) (hIC : OrdConnected I)
    (p prev earlier : ℝ → ℝ → ℝ → ℝ) (d : ℕ) (t x y q qPrev : ℝ)
    (hx : x ∈ I) (hy : y ∈ I) (hqPrev : qPrev ≤ 0)
    (hcdf : ∀ r ∈ I, ∀ z ∈ I,
      HasDerivAt (fun s => ∫ w in I ∩ Iic z, p t s w) (q * prev t r z) r)
    (hcdfPrev : ∀ r ∈ I, ∀ z ∈ I,
      HasDerivAt (fun s => ∫ w in I ∩ Iic z, prev t s w) (qPrev * earlier t r z) r)
    (hp : ∀ r ∈ I, Measurable (p t r) ∧ IntegrableOn
      (fun w => edgePrimitiveWeight (d + 1) y w * p t r w) (I ∩ Iic y))
    (hprev : ∀ r ∈ I, IntegrableOn
      (fun z => edgePrimitiveWeight d y z * prev t r z) (I ∩ Iic y))
    (hprev0 : ∀ r ∈ I, ∀ z ∈ I, 0 ≤ prev t r z)
    (hearlier0 : ∀ r ∈ I, ∀ z ∈ I, 0 ≤ earlier t r z)
    (hprevM : Measurable (uncurry (prev t)))
    (hprevC : ContinuousOn (uncurry (prev t)) (I ×ˢ I)) :
    HasDerivAt (fun r => edgeLowerScalarEntry I p ((d : ℤ) + 2) t r y)
      (q * edgeLowerScalarEntry I prev ((d : ℤ) + 1) t x y) x := by
  apply hasDerivAt_edgeLowerScalarEntry_nat_add_two_of_moment_continuity hI hIC p prev d t x y q
    hx hy hcdf hp hprev hprev0 hprevM
  · intro z hz
    exact hprevC.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr,hz⟩)
  apply continuousOn_edgeLowerScalarEntry_nat_add_one_of_antitone hI hIC prev d t y hy
    (fun r hr => ⟨hprevM.comp (measurable_const.prodMk measurable_id), hprev r hr⟩) hprev0
  intro z hz
  have hcont := HasDerivAt.continuousOn (fun r hr => hcdfPrev r hr z hz)
  refine ⟨hcont, antitoneOn_of_hasDerivWithinAt_nonpos hIC.convex hcont
    (f' := fun r => qPrev * earlier t r z) ?_ ?_⟩
  · intro r hr
    exact (hcdfPrev r (interior_subset hr) z hz).hasDerivWithinAt
  · intro r hr
    exact mul_nonpos_of_nonpos_of_nonneg hqPrev (hearlier0 r (interior_subset hr) z hz)

end InterlacingDiffusions
