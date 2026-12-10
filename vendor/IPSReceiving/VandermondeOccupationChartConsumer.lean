import VandermondeOccupationConsumer
import InterlacingDiffusions.Analysis.C12Cutoff

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

noncomputable section

namespace ExactSolIPS

/-- The rank-weighted inverse-diffusion test uses a genuinely smooth scalar
primitive. Outside the physical interval the positive denominator can
be chosen freely. -/
theorem exists_smooth_inverseDiffusionPrimitive_on_segment
    (C : Coefficients) (I : Set ℝ) (hI : IsOpen I)
    (hA : ∀ x ∈ I, 0 < C.a x) {l u : ℝ} (hseg : Icc l u ⊆ I) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ∀ x ∈ Icc l u, deriv φ x = (C.a x)⁻¹ := by
  obtain ⟨χ,hχ,hχC,hχS,hχr,V,hV,hKV,hVI,hχV⟩ :=
    InterlacingDiffusions.Analysis.exists_smooth_compact_plateau hI isCompact_Icc hseg
  let den (x : ℝ) : ℝ := χ x * C.a x + (1 - χ x)
  have hDen (x : ℝ) : 0 < den x := by
    have hx : χ x ∈ Icc (0 : ℝ) 1 := hχr (mem_range_self x)
    by_cases h : χ x = 0
    · simp [den,h]
    · have hxI : x ∈ I := hχS (subset_tsupport _ h)
      have hp : 0 < χ x * C.a x := mul_pos (lt_of_le_of_ne hx.1 (Ne.symm h)) (hA x hxI)
      exact add_pos_of_pos_of_nonneg hp (sub_nonneg.mpr hx.2)
  have hA' : ContDiff ℝ ∞ C.a := by unfold Coefficients.a; fun_prop
  have hDen' : ContDiff ℝ ∞ den := (hχ.mul hA').add (contDiff_const.sub hχ)
  let g (x : ℝ) := (den x)⁻¹
  have hg : ContDiff ℝ ∞ g := hDen'.inv fun x => (hDen x).ne'
  let φ (x : ℝ) := ∫ y in (0:ℝ)..x, g y
  have hφ (x : ℝ) : HasDerivAt φ (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  refine ⟨φ,contDiff_infty_iff_deriv.mpr ⟨fun x => (hφ x).differentiableAt,?_⟩,?_⟩
  · rw [show deriv φ = g from funext fun x => (hφ x).deriv]
    exact hg
  · intro x hx
    rw [(hφ x).deriv]
    simp [g,den,hχV (hKV hx)]

theorem rankWeightedCoordinateTest_contDiff {N : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (rankWeightedCoordinateTest (N := N) φ) := by
  unfold rankWeightedCoordinateTest
  exact ContDiff.sum fun i _ =>
    contDiff_const.mul (hφ.comp (contDiff_apply ℝ (fun _ => ℝ) i))

private theorem coordinateSection_rankWeightedCoordinateTest {N : ℕ} {φ : ℝ → ℝ}
    (x : Fin N → ℝ) (i : Fin N) :
    coordinateSection (rankWeightedCoordinateTest φ) x i =
      fun r => (i.val : ℝ) * φ r +
        ∑ j ∈ Finset.univ.erase i, (j.val : ℝ) * φ (x j) := by
  funext r
  unfold coordinateSection rankWeightedCoordinateTest
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem rankWeighted_coordinate_derivatives {N : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : Fin N → ℝ) (i : Fin N) :
    deriv (coordinateSection (rankWeightedCoordinateTest φ) x i) (x i) =
        (i.val : ℝ) * deriv φ (x i) ∧
      deriv (deriv (coordinateSection (rankWeightedCoordinateTest φ) x i)) (x i) =
        (i.val : ℝ) * deriv (deriv φ) (x i) := by
  rw [coordinateSection_rankWeightedCoordinateTest]
  have h1 : deriv (fun r => (i.val : ℝ) * φ r +
      ∑ j ∈ Finset.univ.erase i, (j.val : ℝ) * φ (x j)) = fun r => (i.val : ℝ) * deriv φ r := by
    funext r
    exact (((hφ.differentiable (by simp) r).hasDerivAt.const_mul (i.val : ℝ)).add_const _).deriv
  have h2 : deriv (fun r => (i.val : ℝ) * deriv φ r) (x i) =
      (i.val : ℝ) * deriv (deriv φ) (x i) :=
    (((contDiff_infty_iff_deriv.mp hφ).2.differentiable (by simp) (x i)).hasDerivAt.const_mul
      (i.val : ℝ)).deriv
  rw [h1,h2]
  simp only [and_self]

/-- On the entire weak chamber, including collisions, the bare rank-weighted
generator is a sum of ordinary scalar tests. -/
theorem realVectorGenerator_rankWeightedCoordinateTest {N : ℕ}
    (C : Coefficients) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Fin N → ℝ) :
    realVectorGenerator C (rankWeightedCoordinateTest φ) x =
      ∑ i : Fin N, (i.val : ℝ) *
        (C.a (x i) * deriv (deriv φ) (x i) + C.b (x i) * deriv φ (x i)) := by
  unfold realVectorGenerator
  apply Finset.sum_congr rfl
  intro i _
  rw [(rankWeighted_coordinate_derivatives hφ x i).1,
    (rankWeighted_coordinate_derivatives hφ x i).2]
  ring

theorem realRepulsiveGenerator_rankWeightedCoordinateTest {N : ℕ}
    (C : Coefficients) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Fin N → ℝ) :
    realRepulsiveGenerator C (rankWeightedCoordinateTest φ) x =
      ∑ i : Fin N, (i.val : ℝ) *
        (C.a (x i) * deriv (deriv φ) (x i) + repulsiveDrift C i x * deriv φ (x i)) := by
  unfold realRepulsiveGenerator
  apply Finset.sum_congr rfl
  intro i _
  rw [(rankWeighted_coordinate_derivatives hφ x i).1,
    (rankWeighted_coordinate_derivatives hφ x i).2]
  ring

theorem rankWeighted_bareGenerator_continuous {N : ℕ}
    (C : Coefficients) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (realVectorGenerator C (rankWeightedCoordinateTest (N := N) φ)) := by
  have ha : Continuous C.a := by unfold Coefficients.a; fun_prop
  have hb : Continuous C.b := by unfold Coefficients.b; fun_prop
  have h1 := (contDiff_infty_iff_deriv.mp hφ).2
  have h2 := (contDiff_infty_iff_deriv.mp h1).2.continuous
  have he : realVectorGenerator C (rankWeightedCoordinateTest (N := N) φ) =
      (fun x => ∑ i : Fin N, (i.val : ℝ) *
        (C.a (x i) * deriv (deriv φ) (x i) + C.b (x i) * deriv φ (x i))) :=
    funext (realVectorGenerator_rankWeightedCoordinateTest C hφ)
  rw [he]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    (((ha.comp (continuous_apply i)).mul (h2.comp (continuous_apply i))).add
      ((hb.comp (continuous_apply i)).mul (h1.continuous.comp (continuous_apply i))))

/-- Both bounds are uniform on the closed physical chart. In particular,
they do not deteriorate as a gap tends to zero or as the start time
approaches zero. -/
theorem exists_rankWeighted_chart_bounds {N : ℕ} (C : Coefficients) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (l u : ℝ) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
      ∀ x : Fin N → ℝ, (∀ i, x i ∈ Icc l u) →
      ‖rankWeightedCoordinateTest φ x‖ ≤ B ∧
      ‖realVectorGenerator C (rankWeightedCoordinateTest φ) x‖ ≤ L := by
  have hK : IsCompact {x : Fin N → ℝ | ∀ i, x i ∈ Icc l u} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (rankWeightedCoordinateTest_contDiff hφ).continuous.continuousOn
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn
    (rankWeighted_bareGenerator_continuous C hφ).continuousOn
  refine ⟨max B 0,max L 0,le_max_right _ _,le_max_right _ _,fun x hx => ?_⟩
  exact ⟨(hB x hx).trans (le_max_left _ _),(hL x hx).trans (le_max_left _ _)⟩

theorem measurable_repulsiveDrift {N : ℕ} (C : Coefficients) (i : Fin N) :
    Measurable (repulsiveDrift C i) := by
  have ha : Continuous C.a := by unfold Coefficients.a; fun_prop
  have hb : Continuous C.b := by unfold Coefficients.b; fun_prop
  have hm : Measurable (fun z : Fin N → ℝ => 2 * C.a (z i)) :=
    measurable_const.mul (ha.measurable.comp (measurable_pi_apply i))
  unfold repulsiveDrift
  exact (hb.measurable.comp (measurable_pi_apply i)).add (hm.mul
    (Finset.measurable_fun_sum _ fun j _ => measurable_const.div
      ((measurable_pi_apply i).sub (measurable_pi_apply j))))

/-- Away from coordinate coincidence the repulsive drift is an ordinary
continuous vector field, including at physical chart boundaries. -/
theorem continuousOn_repulsiveDrift_injective {N : ℕ} (C : Coefficients) (i : Fin N) :
    ContinuousOn (repulsiveDrift C i) {z | Function.Injective z} := by
  have ha : Continuous C.a := by unfold Coefficients.a; fun_prop
  have hb : Continuous C.b := by unfold Coefficients.b; fun_prop
  have h : ContinuousOn (fun z : Fin N → ℝ => 2 * C.a (z i)) {z | Function.Injective z} :=
    (continuous_const.mul (ha.comp (continuous_apply i))).continuousOn
  unfold repulsiveDrift
  apply ((hb.comp (continuous_apply i)).continuousOn.add (h.mul ?_))
  exact continuousOn_finsetSum _ fun j hj => continuousOn_const.div
    (((continuous_apply i).sub (continuous_apply j)).continuousOn)
    fun z hz => sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hz h).symm

theorem measurable_rankWeighted_repulsiveGenerator {N : ℕ}
    (C : Coefficients) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Measurable (realRepulsiveGenerator C (rankWeightedCoordinateTest (N := N) φ)) := by
  have ha : Continuous C.a := by unfold Coefficients.a; fun_prop
  have h1 := (contDiff_infty_iff_deriv.mp hφ).2
  have h2 := (contDiff_infty_iff_deriv.mp h1).2.continuous
  rw [show realRepulsiveGenerator C (rankWeightedCoordinateTest (N := N) φ) =
    (fun x => ∑ i : Fin N, (i.val : ℝ) *
       (C.a (x i) * deriv (deriv φ) (x i) + repulsiveDrift C i x * deriv φ (x i))) from
    funext (realRepulsiveGenerator_rankWeightedCoordinateTest C hφ)]
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
    (((ha.measurable.comp (measurable_pi_apply i)).mul
       (h2.measurable.comp (measurable_pi_apply i))).add
     ((measurable_repulsiveDrift C i).mul (h1.continuous.measurable.comp (measurable_pi_apply i))))

theorem continuousOn_rankWeighted_repulsiveGenerator_injective {N : ℕ}
    (C : Coefficients) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContinuousOn (realRepulsiveGenerator C (rankWeightedCoordinateTest (N := N) φ))
      {z | Function.Injective z} := by
  have ha : Continuous C.a := by unfold Coefficients.a; fun_prop
  have h1 := (contDiff_infty_iff_deriv.mp hφ).2
  have h2 := (contDiff_infty_iff_deriv.mp h1).2.continuous
  rw [show realRepulsiveGenerator C (rankWeightedCoordinateTest (N := N) φ) =
    (fun x => ∑ i : Fin N, (i.val : ℝ) *
       (C.a (x i) * deriv (deriv φ) (x i) + repulsiveDrift C i x * deriv φ (x i))) from
    funext (realRepulsiveGenerator_rankWeightedCoordinateTest C hφ)]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
    ((((ha.comp (continuous_apply i)).mul (h2.comp (continuous_apply i))).continuousOn).add
     ((continuousOn_repulsiveDrift_injective C i).mul ((h1.continuous.comp (continuous_apply i)).continuousOn)))

theorem injective_of_vandermonde_ne_zero {N : ℕ} {z : Fin N → ℝ} (hV : vandermonde z ≠ 0) :
    Function.Injective z := by
  classical
  intro i j he
  by_contra hne
  obtain hij | hji := lt_or_gt_of_ne hne
  · exact (Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hV i (Finset.mem_univ _)) j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)) (sub_eq_zero.mpr he.symm)
  · exact (Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hV j (Finset.mem_univ _)) i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hji⟩)) (sub_eq_zero.mpr he)

theorem exists_compactGap_bound {N : ℕ} {g : (Fin N → ℝ) → ℝ}
    (hg : ContinuousOn g {z | Function.Injective z}) (l u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ x : Fin N → ℝ, (∀ i, x i ∈ Icc l u) → ε ≤ vandermonde x →
      ‖g x‖ ≤ M := by
  have hK : IsCompact {x : Fin N → ℝ | ∀ i, x i ∈ Icc l u} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have hV : Continuous (vandermonde : (Fin N → ℝ) → ℝ) := (contDiff_vandermonde_generator 0).continuous
  let S := {x : Fin N → ℝ | ∀ i, x i ∈ Icc l u} ∩ {x | ε ≤ vandermonde x}
  have hS : IsCompact S := hK.inter_right (isClosed_le continuous_const hV)
  have hCont := hg.mono
    (show S ⊆ {x | Function.Injective x} from fun x hx =>
      injective_of_vandermonde_ne_zero (hε.trans_le hx.2).ne')
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hCont
  exact ⟨M,fun x hx hGap => hM x ⟨hx,hGap⟩⟩

theorem exists_rankWeighted_repulsiveGenerator_gap_bound {N : ℕ}
    (C : Coefficients) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (l u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ x : Fin N → ℝ, (∀ i, x i ∈ Icc l u) → ε ≤ vandermonde x →
      ‖realRepulsiveGenerator C (rankWeightedCoordinateTest φ) x‖ ≤ M :=
  exists_compactGap_bound (continuousOn_rankWeighted_repulsiveGenerator_injective C hφ) l u hε

#print axioms exists_smooth_inverseDiffusionPrimitive_on_segment
#print axioms rankWeightedCoordinateTest_contDiff
#print axioms realVectorGenerator_rankWeightedCoordinateTest
#print axioms exists_rankWeighted_chart_bounds
#print axioms exists_rankWeighted_repulsiveGenerator_gap_bound

end ExactSolIPS
