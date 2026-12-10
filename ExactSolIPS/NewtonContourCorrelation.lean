module

public import ExactSolIPS.NewtonContour
public import ExactSolIPS.NewtonCorrelation
public import ExactSolIPS.ConfluentNewton

/-!
# From the source contour kernel to Newton correlations

The arbitrary-contour bridge retains the exact pointwise prefix-pole identities
as an explicit analytic obligation. Strict simple-pole circle instances are
proved separately; no repeated-node ordinary divided-difference identity is
inferred from the totalized distinct-node formula.
-/

@[expose] public section

open MeasureTheory Set Polynomial Complex Metric
open scoped BigOperators NNReal Topology

namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The precise prefix-pole residue identities needed to identify the contour kernel with the strict-start real Newton kernel. -/

def HasNewtonPrefixResidueIdentities {I : Interval} {C : Coefficients} {N M : ℕ}
    {p : ScalarTransitions I C} (pC : DensityExtension p) (x : Fin N → ℝ)
    (times : Fin M → ℝ≥0) (γ : Fin M → ℝ → Contour) : Prop :=
  ∀ a y, y ∈ I.carrier → ∀ i : Fin N,
    newtonPrefixPoleContour x (γ a y) (fun z => pC.density (times a) z y) i =
      (newtonDividedDifferenceDensity p.density (times a) x i y : ℂ)

/-- Exact physical-point kernel equality, including the source's strictly
reversed column/row time order in the negative transition term. -/
theorem contourKernel_eq_newtonSpaceTimeKernel_on_carrier
    {I : Interval} {C : Coefficients} {N M : ℕ} {p : ScalarTransitions I C}
    (pC : DensityExtension p) (x : Fin N → ℝ) (times : Fin M → ℝ≥0)
    (ht : StrictMono times) (γ : Fin M → ℝ → Contour)
    (hγ : ∀ a y, y ∈ I.carrier → AdmissibleContour x (pC.region (times a) y) (γ a y))
    (hInt : ∀ a y, y ∈ I.carrier → ∀ i : Fin N, ContourIntegrable (γ a y)
      (fun z => pC.density (times a) z y / newtonPrefixDenominator x i z))
    (hResidue : HasNewtonPrefixResidueIdentities pC x times γ)
    (u v : Fin M × ℝ) (hu : u.2 ∈ I.carrier) (hv : v.2 ∈ I.carrier) :
    contourKernel pC x (newtonNumerator x) (γ u.1 u.2) (times u.1) u.2 (times v.1) v.2 =
      (newtonSpaceTimeKernel p x (fun a => (times a : ℝ)) u v : ℂ) := by
  rw [contourKernel_newton_decomposition_real pC x (γ u.1 u.2)
    (times u.1) u.2 (times v.1) v.2 (pC.region (times u.1) u.2)
    (hγ u.1 u.2 hu) (hInt u.1 u.2 hu)]
  simp_rw [hResidue u.1 u.2 hu]
  simp only [newtonSpaceTimeKernel,
    ite_eq_left (show u.2 ∈ I.carrier ∧ v.2 ∈ I.carrier from ⟨hu,hv⟩)]
  have htime : ((times v.1 : ℝ) < (times u.1 : ℝ)) ↔ v.1 < u.1 := by
    exact_mod_cast ht.lt_iff_lt
  by_cases h : v.1 < u.1
  · simp only [htime.mpr h, ite_true, h, Complex.ofReal_sub, Complex.ofReal_sum,
      Complex.ofReal_mul]
    ring
  · simp only [show ¬(times v.1 : ℝ) < (times u.1 : ℝ) from fun he => h (htime.mp he),
      ite_false, h, Complex.ofReal_sum, Complex.ofReal_mul, sub_zero, zero_add]

/-- A real Newton correlation theorem implies the exact corrected
contour correlation theorem once its analytic prefix identities are known. -/
theorem HasDeterminantalCorrelations.contourKernel_of_newton
    {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {P : Process Ω N}
    (pC : DensityExtension p) (x : Fin N → ℝ) (times : Fin M → ℝ≥0)
    (ht : StrictMono times) (γ : Fin M → ℝ → Contour)
    (hγ : ∀ a y, y ∈ I.carrier → AdmissibleContour x (pC.region (times a) y) (γ a y))
    (hInt : ∀ a y, y ∈ I.carrier → ∀ i : Fin N, ContourIntegrable (γ a y)
      (fun z => pC.density (times a) z y / newtonPrefixDenominator x i z))
    (hResidue : HasNewtonPrefixResidueIdentities pC x times γ)
    (hNewton : HasDeterminantalCorrelations I P times
      (fun u v => (newtonSpaceTimeKernel p x (fun a => (times a : ℝ)) u v : ℂ))) :
    HasDeterminantalCorrelations I P times (fun u v =>
      contourKernel pC x (newtonNumerator x) (γ u.1 u.2) (times u.1) u.2 (times v.1) v.2) := by
  apply hNewton.congr_on_carrier
  intro u v hu hv
  exact (contourKernel_eq_newtonSpaceTimeKernel_on_carrier pC x times ht γ hγ hInt hResidue u v hu hv).symm

/-- The positively oriented circle in the [0,1] contour convention. -/
def positiveCircleContour (c : ℂ) (R : ℝ) : Contour where
  path u := circleMap c R (2 * Real.pi * u)
  pieces := 1
  knots i := (i.val : ℝ)
  startsAtZero := by simp
  endsAtOne := by simp
  orderedKnots := by
    intro i j hij
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast hij
  continuous := ((continuous_circleMap c R).comp (continuous_const.mul continuous_id)).continuousOn
  closed := by
    simp only [mul_one,mul_zero]
    simpa only [zero_add] using periodic_circleMap c R 0
  differentiablePieces := by
    intro i
    exact ((contDiff_circleMap c R).comp (contDiff_const.mul contDiff_id)).contDiffOn

/-- Exact derivative under the positive [0,1] circle parametrization. -/
theorem deriv_positiveCircleContour (c : ℂ) (R : ℝ) (u : ℝ) :
    deriv (positiveCircleContour c R).path u =
      (2 * Real.pi : ℝ) • deriv (circleMap c R) (2 * Real.pi * u) := by
  simpa only [positiveCircleContour, deriv_circleMap, mul_one, Function.comp_def] using
    ((hasDerivAt_circleMap c R (2 * Real.pi * u)).scomp u
      ((hasDerivAt_id u).const_mul (2 * Real.pi))).deriv

/-- The contour integral on this actual parametrized circle is
Mathlib's circle integral, with the correct positive orientation and no scale
or normalization factor omitted. -/
theorem contourIntegral_positiveCircleContour (c : ℂ) (R : ℝ) (F : ℂ → ℂ) :
    contourIntegral (positiveCircleContour c R) F = circleIntegral F c R := by
  unfold contourIntegral
  simp_rw [deriv_positiveCircleContour]
  change (∫ u in (0:ℝ)..1, ((2 * Real.pi : ℝ) • deriv (circleMap c R) (2 * Real.pi * u)) *
    F (circleMap c R (2 * Real.pi * u))) = _
  simp_rw [smul_mul_assoc]
  rw [intervalIntegral.integral_smul]
  simpa only [mul_zero,mul_one,circleIntegral,smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_left
      (f := fun θ => deriv (circleMap c R) θ * F (circleMap c R θ))
      (a := (0:ℝ)) (b := (1:ℝ)) (2 * Real.pi))

/-- Literal first `i+1` nodes, retaining the source's prefix indexing. -/
def newtonPrefixNodes {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : Fin (i.val+1) → ℝ :=
  fun j => x (j.castLE (Nat.succ_le_iff.mpr i.isLt))

theorem newtonPrefixNodes_last {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    newtonPrefixNodes x i (Fin.last i.val) = x i := rfl

/-- The source prefix denominator is exactly the full product over its
truncated row of nodes. -/
theorem newtonPrefixDenominator_eq_truncated {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (z : ℂ) :
    newtonPrefixDenominator x i z = ∏ j : Fin (i.val+1), (z-(newtonPrefixNodes x i j : ℂ)) := by
  classical
  have hcast : (Fin.last i.val).castLE (Nat.succ_le_iff.mpr i.isLt) = i := rfl
  have h := Fin.prod_Iic_castLE (Nat.succ_le_iff.mpr i.isLt)
    (fun k : Fin N => z-(x k : ℂ)) (Fin.last i.val)
  rw [hcast] at h
  have hset : Finset.Iic (Fin.last i.val) = Finset.univ := by ext k; simp [Fin.le_last]
  rw [hset] at h
  rw [show Finset.Iic i = Finset.univ.filter (fun k : Fin N => k ≤ i) by ext k; simp] at h
  simpa only [newtonPrefixDenominator, newtonPrefixNodes] using h

/-- Ordinary prefix evaluation is invariant under the literal truncation. -/
theorem newtonPrefixEvaluation_eq_truncated {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (f : ℝ → ℝ) :
    newtonPrefixEvaluation x i f =
      newtonPrefixEvaluation (newtonPrefixNodes x i) (Fin.last i.val) f := by
  classical
  let hle := Nat.succ_le_iff.mpr i.isLt
  have hcast : (Fin.last i.val).castLE hle = i := rfl
  have hsum := Fin.sum_Iic_castLE hle
    (fun m : Fin N => f (x m) / ∏ k ∈ Finset.univ.filter
      (fun k : Fin N => k ≤ i ∧ k ≠ m), (x m-x k)) (Fin.last i.val)
  rw [hcast] at hsum
  change (∑ m ∈ Finset.univ.filter (fun m : Fin N => m ≤ i), _) = _
  rw [show Finset.univ.filter (fun m : Fin N => m ≤ i) = Finset.Iic i by ext k; simp,
    hsum]
  unfold newtonPrefixEvaluation
  rw [show Finset.univ.filter (fun m : Fin (i.val+1) => m ≤ Fin.last i.val) =
    Finset.Iic (Fin.last i.val) by ext k; simp]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hd := Fin.prod_Iic_castLE hle
    (fun k : Fin N => if k ≠ j.castLE hle then x (j.castLE hle)-x k else 1) (Fin.last i.val)
  rw [hcast] at hd
  rw [show Finset.Iic i = Finset.univ.filter (fun k : Fin N => k ≤ i) by ext k; simp,
    show Finset.Iic (Fin.last i.val) = Finset.univ.filter
      (fun k : Fin (i.val+1) => k ≤ Fin.last i.val) by ext k; simp] at hd
  simp only [Finset.prod_filter] at hd
  simp only [Finset.prod_filter, ite_and, newtonPrefixNodes]
  rw [hd]
  apply Finset.prod_congr rfl
  intro k _
  have hne : (k.castLE hle ≠ j.castLE hle) ↔ k ≠ j := by
    exact (Fin.castLE_injective hle).ne_iff
  simp only [hne]

/-- The actual circle has winding one around interior points. -/
theorem winding_positiveCircleContour_inside (c : ℂ) (R : ℝ) (z : ℂ)
    (hz : z ∈ Metric.ball c R) : winding (positiveCircleContour c R) z = 1 := by
  rw [winding, contourIntegral_positiveCircleContour, circleIntegral.integral_sub_inv_of_mem_ball hz]
  exact div_self Complex.two_pi_I_ne_zero

/-- Every analytic circle with the initial nodes in its interior satisfies the
arbitrary-contour admissibility predicate, including the outside-U
zero winding requirement. -/
theorem admissible_positiveCircleContour {N : ℕ} (x : Fin N → ℝ) (U : Set ℂ)
    (c : ℂ) (R : ℝ) (hR : 0 < R) (hDisc : Metric.closedBall c R ⊆ U)
    (hx : ∀ i, (x i : ℂ) ∈ Metric.ball c R) : AdmissibleContour x U (positiveCircleContour c R) := by
  have hPath (u : ℝ) : (positiveCircleContour c R).path u ∈ Metric.sphere c R :=
    circleMap_mem_sphere c hR.le _
  refine ⟨fun u _ => hDisc (sphere_subset_closedBall (hPath u)), ?_, ?_, ?_⟩
  · intro i j r hr
    have hs : (r : ℂ) ∈ segment ℝ (x i : ℂ) (x j : ℂ) := by
      have hr' : r ∈ segment ℝ (x i) (x j) := by
        simpa only [segment_eq_Icc (hr.1.trans hr.2)] using hr
      have hm := mem_image_of_mem Complex.ofRealCLM.toLinearMap.toAffineMap hr'
      rw [image_segment] at hm
      exact hm
    exact hDisc (ball_subset_closedBall ((convex_ball c R).segment_subset (hx i) (hx j) hs))
  · intro i
    refine ⟨?_, winding_positiveCircleContour_inside c R _ (hx i)⟩
    rintro ⟨u,_,hu⟩
    have hp := hPath u
    rw [hu] at hp
    exact (Metric.mem_ball.mp (hx i)).ne (Metric.mem_sphere.mp hp)
  · intro z hz
    have hn : ∀ w ∈ Metric.closedBall c R, w-z ≠ 0 := by
      intro w hw he
      exact hz (sub_eq_zero.mp he ▸ hDisc hw)
    have hd : DifferentiableOn ℂ (fun w => (w-z)⁻¹) (Metric.closedBall c R) :=
      (differentiableOn_id.sub_const z).inv hn
    have hc : DiffContOnCl ℂ (fun w => (w-z)⁻¹) (Metric.ball c R) :=
      (hd.mono closure_ball_subset_closedBall).diffContOnCl
    rw [winding, contourIntegral_positiveCircleContour, hc.circleIntegral_eq_zero hR.le, zero_div]

/-- Continuity on the circle supplies the exact absolute integrability required
by the parametrized contour integral. -/
theorem contourIntegrable_positiveCircleContour (c : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (F : ℂ → ℂ) (hF : ContinuousOn F (Metric.sphere c R)) :
    ContourIntegrable (positiveCircleContour c R) F := by
  have hd : Continuous (fun u => deriv (positiveCircleContour c R).path u) := by
    simp_rw [deriv_positiveCircleContour,deriv_circleMap]
    fun_prop
  have hp : ContinuousOn (fun u => F ((positiveCircleContour c R).path u)) (Icc (0:ℝ) 1) :=
    hF.comp (positiveCircleContour c R).continuous
      (fun u _ => circleMap_mem_sphere c hR _)
  exact (hd.continuousOn.mul hp).intervalIntegrable_of_Icc (by norm_num)

/-- The source prefix-pole integrands on analytic circles are absolutely
integrable, including repeated nodes strictly inside the circle. -/
theorem contourIntegrable_prefix_positiveCircle {N : ℕ} (x : Fin N → ℝ)
    (c : ℂ) (R : ℝ) (hR : 0 < R) (hx : ∀ i, (x i : ℂ) ∈ Metric.ball c R)
    (F : ℂ → ℂ) (hF : ContinuousOn F (Metric.sphere c R)) (i : Fin N) :
    ContourIntegrable (positiveCircleContour c R) (fun z => F z / newtonPrefixDenominator x i z) := by
  apply contourIntegrable_positiveCircleContour c R hR.le
  apply hF.div (by unfold newtonPrefixDenominator; fun_prop)
  intro z hz
  rw [newtonPrefixDenominator_eq_truncated]
  exact circleNode_product_ne_zero _ (fun j => hx _) z hz

/-- Genuine distinct-prefix residue identity on the actual positively oriented
parametrized circle, with its analytic assumptions fully explicit. -/
theorem DensityExtension.newtonPrefixPoleContour_positiveCircle
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (pC : DensityExtension p) (t : ℝ) (ht : 0 < t) (y : ℝ) (hy : y ∈ I.carrier)
    (x : Fin N → ℝ) (hI : ∀ j, x j ∈ I.carrier) (hDistinct : Function.Injective x)
    (c : ℂ) (R : ℝ) (hR : 0 < R) (hDisc : Metric.closedBall c R ⊆ pC.region t y)
    (hNodes : ∀ j, (x j : ℂ) ∈ Metric.ball c R) (i : Fin N) :
    newtonPrefixPoleContour x (positiveCircleContour c R) (fun z => pC.density t z y) i =
      (newtonDividedDifferenceDensity p.density t x i y : ℂ) := by
  have hPrefix : Function.Injective (newtonPrefixNodes x i) :=
    hDistinct.comp (Fin.castLE_injective _)
  have hCircle := pC.confluentNewtonDensityRow_eq_distinct t ht y hy c R hR hDisc
    (newtonPrefixNodes x i) (fun j => hI _) (fun j => hNodes _) hPrefix
  unfold newtonPrefixPoleContour
  rw [contourIntegral_positiveCircleContour]
  simp_rw [newtonPrefixDenominator_eq_truncated]
  change confluentNewtonDensityRow pC t c R (newtonPrefixNodes x i) y = _
  rw [hCircle]
  apply congrArg (fun a : ℝ => (a : ℂ))
  exact (newtonPrefixEvaluation_eq_truncated x i (fun u => p.density t u y)).symm

/-- The strict-start contour correlation formula on analytic circles follows
from real Newton correlations. All prefix residues and contour integrability
are proved, rather than retained as assumptions in this circle instance. -/
theorem HasDeterminantalCorrelations.positiveCircleContour_of_newton
    {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {P : Process Ω N}
    (pC : DensityExtension p) (x : Fin N → ℝ) (hI : ∀ j, x j ∈ I.carrier)
    (hDistinct : Function.Injective x) (times : Fin M → ℝ≥0)
    (ht : StrictMono times) (hpos : ∀ a, 0 < times a)
    (c : Fin M → ℝ → ℂ) (R : Fin M → ℝ → ℝ)
    (hR : ∀ a y, y ∈ I.carrier → 0 < R a y)
    (hDisc : ∀ a y, y ∈ I.carrier → Metric.closedBall (c a y) (R a y) ⊆ pC.region (times a) y)
    (hNodes : ∀ a y, y ∈ I.carrier → ∀ j, (x j : ℂ) ∈ Metric.ball (c a y) (R a y))
    (hNewton : HasDeterminantalCorrelations I P times
      (fun u v => (newtonSpaceTimeKernel p x (fun a => (times a : ℝ)) u v : ℂ))) :
    HasDeterminantalCorrelations I P times (fun u v =>
      contourKernel pC x (newtonNumerator x) (positiveCircleContour (c u.1 u.2) (R u.1 u.2))
        (times u.1) u.2 (times v.1) v.2) := by
  apply HasDeterminantalCorrelations.contourKernel_of_newton pC x times ht
    (fun a y => positiveCircleContour (c a y) (R a y))
  · intro a y hy
    exact admissible_positiveCircleContour x _ _ _ (hR a y hy) (hDisc a y hy) (hNodes a y hy)
  · intro a y hy i
    apply contourIntegrable_prefix_positiveCircle x _ _ (hR a y hy) (hNodes a y hy)
    exact ((pC.analytic (times a) (by exact_mod_cast hpos a) y hy).2.continuousOn.mono
      (hDisc a y hy)).mono sphere_subset_closedBall
  · intro a y hy i
    exact pC.newtonPrefixPoleContour_positiveCircle (times a) (by exact_mod_cast hpos a) y hy x hI
      hDistinct _ _ (hR a y hy) (hDisc a y hy) (hNodes a y hy) i
  · exact hNewton

/-- The actual circle prefix integral is the genuine confluent expression,
including arbitrary repeated nodes. This does not identify it with the
ordinary totalized distinct-node sum at a collision. -/
theorem newtonPrefixPoleContour_positiveCircle_eq_confluent
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (pC : DensityExtension p) (t : ℝ) (y : ℝ) (x : Fin N → ℝ)
    (c : ℂ) (R : ℝ) (i : Fin N) :
    newtonPrefixPoleContour x (positiveCircleContour c R) (fun z => pC.density t z y) i =
      confluentNewtonDensityRow pC t c R (newtonPrefixNodes x i) y := by
  unfold newtonPrefixPoleContour
  rw [contourIntegral_positiveCircleContour]
  simp_rw [newtonPrefixDenominator_eq_truncated]
  rfl

/-- Analytic-circle kernel decomposition into genuine confluent prefix rows,
valid pointwise even when the initial nodes coincide. The repeated-start
correlation law remains a separate entrance-limit obligation. -/
theorem contourKernel_positiveCircle_confluent_decomposition
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (pC : DensityExtension p) (x : Fin N → ℝ) (s : ℝ) (hs : 0 < s)
    (y₁ : ℝ) (hy₁ : y₁ ∈ I.carrier) (t y₂ : ℝ)
    (c : ℂ) (R : ℝ) (hR : 0 < R) (hDisc : Metric.closedBall c R ⊆ pC.region s y₁)
    (hNodes : ∀ j, (x j : ℂ) ∈ Metric.ball c R) :
    contourKernel pC x (newtonNumerator x) (positiveCircleContour c R) s y₁ t y₂ =
      (if t < s then -(p.density (s-t) y₂ y₁ : ℂ) else 0) +
      ∑ i : Fin N, confluentNewtonDensityRow pC s c R (newtonPrefixNodes x i) y₁ *
        (realPolynomialFlow C (-t) (realNewtonTerminalPolynomial x i) y₂ : ℂ) := by
  rw [contourKernel_newton_decomposition_real pC x (positiveCircleContour c R)
    s y₁ t y₂ (pC.region s y₁)
    (admissible_positiveCircleContour x _ c R hR hDisc hNodes)]
  · simp_rw [newtonPrefixPoleContour_positiveCircle_eq_confluent]
  · intro i
    apply contourIntegrable_prefix_positiveCircle x c R hR hNodes
    exact ((pC.analytic s hs y₁ hy₁).2.continuousOn.mono hDisc).mono sphere_subset_closedBall

/-- For physical weak starts, the actual corrected contour kernel is
independent of the chosen admissible analytic circle, including collisions.
This is a pointwise analytic identity, not a repeated-start correlation law. -/
theorem contourKernel_positiveCircle_independent
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (pC : DensityExtension p) (x : Fin N → ℝ) (hx : Monotone x)
    (hI : ∀ j, x j ∈ I.carrier) (s : ℝ) (hs : 0 < s)
    (y₁ : ℝ) (hy₁ : y₁ ∈ I.carrier) (t y₂ : ℝ)
    (c₁ c₂ : ℂ) (R₁ R₂ : ℝ) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hDisc₁ : Metric.closedBall c₁ R₁ ⊆ pC.region s y₁)
    (hDisc₂ : Metric.closedBall c₂ R₂ ⊆ pC.region s y₁)
    (hNodes₁ : ∀ j, (x j : ℂ) ∈ Metric.ball c₁ R₁)
    (hNodes₂ : ∀ j, (x j : ℂ) ∈ Metric.ball c₂ R₂) :
    contourKernel pC x (newtonNumerator x) (positiveCircleContour c₁ R₁) s y₁ t y₂ =
      contourKernel pC x (newtonNumerator x) (positiveCircleContour c₂ R₂) s y₁ t y₂ := by
  rw [contourKernel_positiveCircle_confluent_decomposition pC x s hs y₁ hy₁ t y₂
    c₁ R₁ hR₁ hDisc₁ hNodes₁,
    contourKernel_positiveCircle_confluent_decomposition pC x s hs y₁ hy₁ t y₂
      c₂ R₂ hR₂ hDisc₂ hNodes₂]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply pC.confluentNewtonDensityRow_independent_circle s hs y₁ hy₁ c₁ c₂ R₁ R₂
    hR₁ hR₂ hDisc₁ hDisc₂ (newtonPrefixNodes x i)
  · intro j k hjk
    exact hx hjk
  · intro j
    exact hI _
  · intro j
    exact hNodes₁ _
  · intro j
    exact hNodes₂ _

end
end ExactSolIPS
