module

public import ExactSolIPS.NewtonContour
public import ExactSolIPS.NewtonBiorthogonality
public import ExactSolIPS.ReflectedBiorthogonality
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Local analytic confluent Newton rows

A fixed circle enclosing the nodes gives a genuine continuous extension through
collisions. Distinct-node identification uses only finite Lagrange partial
fractions and Mathlib's circle Cauchy formula. Arbitrary parametrized contour
residue identities and a general real Genocchi--Hermite theorem are separate.
-/

@[expose] public section

open MeasureTheory Polynomial Set Filter Metric Complex
open scoped BigOperators Topology ENNReal

namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Nodes strictly inside a fixed circle. No separation between nodes is imposed. -/
def circleNodeDomain (n : ℕ) (c : ℂ) (R : ℝ) : Set (Fin (n+1) → ℂ) :=
  {x | ∀ i, x i ∈ Metric.ball c R}

theorem isOpen_circleNodeDomain (n : ℕ) (c : ℂ) (R : ℝ) :
    IsOpen (circleNodeDomain n c R) := by
  simp only [circleNodeDomain, Set.ofPred_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_ball.preimage (continuous_apply i))

/-- The normalized circle-pole expression defining the confluent extension. -/
def circleDividedDifference {n : ℕ} (F : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (x : Fin (n+1) → ℂ) : ℂ :=
  circleIntegral (fun z => F z / ∏ i : Fin (n+1), (z-x i)) c R / contourNormalization

/-- The denominator cannot vanish on the circle, even when interior nodes coincide. -/
theorem circleNode_product_ne_zero {n : ℕ} {c : ℂ} {R : ℝ}
    (x : Fin (n+1) → ℂ) (hx : x ∈ circleNodeDomain n c R)
    (z : ℂ) (hz : z ∈ Metric.sphere c R) : (∏ i : Fin (n+1), (z-x i)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply sub_ne_zero.mpr
  intro h
  have hi := hx i
  rw [← h] at hi
  exact (Metric.mem_ball.mp hi).ne (Metric.mem_sphere.mp hz)

/-- Joint continuity on interior nodes times the integration circle. -/
theorem continuousOn_circleDividedDifference_integrand {n : ℕ} (F : ℂ → ℂ)
    (c : ℂ) (R : ℝ) (hF : ContinuousOn F (Metric.sphere c R)) :
    ContinuousOn (fun q : (Fin (n+1) → ℂ) × ℂ => F q.2 / ∏ i : Fin (n+1), (q.2-q.1 i))
      (circleNodeDomain n c R ×ˢ Metric.sphere c R) := by
  have hf : ContinuousOn (fun q : (Fin (n+1) → ℂ) × ℂ => F q.2)
      (circleNodeDomain n c R ×ˢ Metric.sphere c R) :=
    hF.comp continuous_snd.continuousOn (fun _ h => h.2)
  apply hf.div (by fun_prop)
  intro q hq
  exact circleNode_product_ne_zero q.1 hq.1 q.2 hq.2

/-- Joint continuity on an open parameter set times a compact circle gives
continuity of the actual circle integral. -/
theorem continuousOn_circleIntegral_of_jointContinuous
    {H : Type*} [MetricSpace H] [LocallyCompactSpace H] {U : Set H}
    (hU : IsOpen U) (F : H → ℂ → ℂ) (c : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ Metric.sphere c R)) :
    ContinuousOn (fun x => circleIntegral (F x) c R) U := by
  intro x hx
  obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_subset hU hx
  have hKn : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hxK
  have hJoint : ContinuousOn (Function.uncurry F) (K ×ˢ Metric.sphere c R) :=
    hF.mono (Set.prod_mono hKU (subset_refl _))
  have hUniform : UniformContinuousOn (Function.uncurry F) (K ×ˢ Metric.sphere c R) :=
    (hK.prod (isCompact_sphere c R)).uniformContinuousOn_of_continuous hJoint
  have hLim : TendstoUniformlyOn F (F x) (𝓝[K] x) (Metric.sphere c R) :=
    hUniform.tendstoUniformlyOn (F := F) (interior_subset hxK)
  rw [nhdsWithin_eq_nhds.mpr hKn] at hLim
  have hCont : ∀ᶠ u in 𝓝 x, ContinuousOn (F u) (Metric.sphere c R) := by
    filter_upwards [hKn] with u hu
    exact hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨hKU hu,hz⟩)
  exact (hLim.tendsto_circleIntegral_of_continuousOn hR hCont).mono_left nhdsWithin_le_nhds

/-- The circle expression is continuous in every node through arbitrary
collisions. Only continuity of F on the circle is needed for this step. -/
theorem continuousOn_circleDividedDifference {n : ℕ} (F : ℂ → ℂ)
    (c : ℂ) (R : ℝ) (hR : 0 ≤ R) (hF : ContinuousOn F (Metric.sphere c R)) :
    ContinuousOn (circleDividedDifference (n := n) F c R) (circleNodeDomain n c R) := by
  exact (continuousOn_circleIntegral_of_jointContinuous (isOpen_circleNodeDomain n c R)
    (fun u z => F z / ∏ i : Fin (n+1), (z-u i)) c R hR
    (continuousOn_circleDividedDifference_integrand F c R hF)).div_const contourNormalization

/-- The ordinary distinct-node Newton evaluation, in barycentric form. -/
def complexNewtonEvaluation {n : ℕ} (x : Fin (n+1) → ℂ) (F : ℂ → ℂ) : ℂ :=
  ∑ j : Fin (n+1), F (x j) / ∏ k ∈ Finset.univ.erase j, (x j-x k)

/-- Finite Lagrange interpolation gives the simple-pole partial fractions.
This is an identity of rational functions away from the nodes. -/
theorem newton_simplePole_partialFractions {n : ℕ} (x : Fin (n+1) → ℂ)
    (hx : Function.Injective x) (z : ℂ) (hz : ∀ i, z ≠ x i) :
    1 / (∏ i : Fin (n+1), (z-x i)) =
      ∑ j : Fin (n+1), (1 / (z-x j)) / ∏ k ∈ Finset.univ.erase j, (x j-x k) := by
  classical
  have h := congrArg (Polynomial.eval z) (Lagrange.sum_basis hx.injOn Finset.univ_nonempty)
  simp only [eval_finsetSum, eval_one] at h
  have hb (j : Fin (n+1)) : (Lagrange.basis Finset.univ x j).eval z /
      (∏ i : Fin (n+1), (z-x i)) =
      (1 / (z-x j)) / ∏ k ∈ Finset.univ.erase j, (x j-x k) := by
    have hw : (∏ k ∈ Finset.univ.erase j, (x j-x k)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hk).1 (hx he).symm)
    have hs : (∏ k ∈ Finset.univ.erase j, (z-x k)) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr (fun k _ => sub_ne_zero.mpr (hz k))
    have heval : (Lagrange.basis Finset.univ x j).eval z =
        (∏ k ∈ Finset.univ.erase j, (z-x k)) / ∏ k ∈ Finset.univ.erase j, (x j-x k) := by
      simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      ring
    rw [heval, ← Finset.mul_prod_erase Finset.univ (fun k => z-x k) (Finset.mem_univ j)]
    field_simp [hw,hs,sub_ne_zero.mpr (hz j)]
  calc
    _ = (∑ j : Fin (n+1), (Lagrange.basis Finset.univ x j).eval z) /
        (∏ i : Fin (n+1), (z-x i)) := by rw [h]
    _ = _ := by rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun j _ => hb j)

/-- All coincident nodes give the correct derivative divided by its factorial,
with no limiting value supplied as an assumption. -/
theorem circleDividedDifference_of_coincident {n : ℕ} (F : ℂ → ℂ)
    (a : ℂ) (R : ℝ) (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (Metric.closedBall a R)) :
    circleDividedDifference F a R (fun _ : Fin (n+1) => a) =
      iteratedDeriv n F a / (n.factorial : ℂ) := by
  have hfun : (fun z => F z / ∏ _i : Fin (n+1), (z-a)) =
      (fun z => (1 / (z-a)^(n+1)) • F z) := by
    funext z
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [circleDividedDifference, hfun, hF.circleIntegral_one_div_sub_center_pow_smul hR n]
  simp only [smul_eq_mul, contourNormalization]
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hn := Complex.two_pi_I_ne_zero
  field_simp

/-- On distinct nodes the genuine circle expression is the literal ordinary
Newton divided difference. The proof uses Mathlib's actual Cauchy formula. -/
theorem circleDividedDifference_eq_complexNewtonEvaluation {n : ℕ}
    (F : ℂ → ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (Metric.closedBall c R))
    (x : Fin (n+1) → ℂ) (hx : x ∈ circleNodeDomain n c R) (hDistinct : Function.Injective x) :
    circleDividedDifference F c R x = complexNewtonEvaluation x F := by
  classical
  have hz (z : ℂ) (hz : z ∈ Metric.sphere c R) : ∀ i, z ≠ x i := by
    intro i hi
    have hxi := hx i
    rw [← hi] at hxi
    exact (Metric.mem_ball.mp hxi).ne (Metric.mem_sphere.mp hz)
  have hCont (j : Fin (n+1)) : ContinuousOn
      (fun z => (F z / (z-x j)) / ∏ k ∈ Finset.univ.erase j, (x j-x k)) (Metric.sphere c R) :=
    ((hF.continuousOn.mono sphere_subset_closedBall).div
      (continuous_id.sub continuous_const).continuousOn (fun z h => sub_ne_zero.mpr (hz z h j))).div_const _
  have hTerm (j : Fin (n+1)) : circleIntegral
      (fun z => (F z / (z-x j)) / ∏ k ∈ Finset.univ.erase j, (x j-x k)) c R =
      contourNormalization * F (x j) / ∏ k ∈ Finset.univ.erase j, (x j-x k) := by
    have heq : (fun z => (F z / (z-x j)) / ∏ k ∈ Finset.univ.erase j, (x j-x k)) =
        (fun z => (∏ k ∈ Finset.univ.erase j, (x j-x k))⁻¹ * ((z-x j)⁻¹ • F z)) := by
      funext z
      simp only [smul_eq_mul]
      ring
    rw [heq, circleIntegral.integral_const_mul, hF.circleIntegral_sub_inv_smul (hx j)]
    simp only [smul_eq_mul, contourNormalization]
    ring
  have hInt : circleIntegral (fun z => F z / ∏ i : Fin (n+1), (z-x i)) c R =
      ∑ j : Fin (n+1), circleIntegral
        (fun z => (F z / (z-x j)) / ∏ k ∈ Finset.univ.erase j, (x j-x k)) c R := by
    calc
      _ = circleIntegral (fun z => ∑ j : Fin (n+1),
          (F z / (z-x j)) / ∏ k ∈ Finset.univ.erase j, (x j-x k)) c R := by
        apply circleIntegral.integral_congr hR.le
        intro z hzs
        calc
          _ = F z * (1 / ∏ i : Fin (n+1), (z-x i)) := by ring
          _ = F z * ∑ j : Fin (n+1), (1 / (z-x j)) /
              ∏ k ∈ Finset.univ.erase j, (x j-x k) := by
            rw [newton_simplePole_partialFractions x hDistinct z (hz z hzs)]
          _ = _ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = _ := circleIntegral.integral_fun_sum (fun j _ => (hCont j).circleIntegrable hR.le)
  rw [circleDividedDifference, hInt]
  simp_rw [hTerm]
  rw [Finset.sum_div]
  unfold complexNewtonEvaluation
  apply Finset.sum_congr rfl
  intro j _
  have hnorm : contourNormalization ≠ 0 := Complex.two_pi_I_ne_zero
  field_simp

/-- At real nodes, the complex barycentric sum is exactly the real
prefix evaluation, including the source's ordering and denominators. -/
theorem complexNewtonEvaluation_eq_real_prefix {n : ℕ} (x : Fin (n+1) → ℝ)
    (F : ℂ → ℂ) (f : ℝ → ℝ) (hF : ∀ j, F (x j : ℂ) = (f (x j) : ℂ)) :
    complexNewtonEvaluation (fun j => (x j : ℂ)) F =
      (newtonPrefixEvaluation x (Fin.last n) f : ℂ) := by
  classical
  have hs : Finset.univ.filter (fun k : Fin (n+1) => k ≤ Fin.last n) = Finset.univ := by
    ext k
    simp [Fin.le_last]
  have he (j : Fin (n+1)) : Finset.univ.filter
      (fun k : Fin (n+1) => k ≤ Fin.last n ∧ k ≠ j) = Finset.univ.erase j := by
    ext k
    simp [Fin.le_last,ne_comm]
  unfold complexNewtonEvaluation newtonPrefixEvaluation
  rw [hs]
  simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_prod, Complex.ofReal_sub]
  simp_rw [he,hF]

/-- A local circle realization of the positive-time scalar Newton density row.
Unlike the literal distinct-node sum, it is defined at every collision pattern. -/
def confluentNewtonDensityRow {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (pC : DensityExtension p) (t : ℝ) (c : ℂ) (R : ℝ) {n : ℕ}
    (x : Fin (n+1) → ℝ) (y : ℝ) : ℂ :=
  circleDividedDifference (fun z => pC.density t z y) c R (fun j => (x j : ℂ))

/-- Genuine positive-time identification with the source `Q_{n+1}` at distinct
nodes. The closed disc must lie in the analytic extension region. -/
theorem DensityExtension.confluentNewtonDensityRow_eq_distinct
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C} (pC : DensityExtension p)
    (t : ℝ) (ht : 0 < t) (y : ℝ) (hy : y ∈ I.carrier)
    (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hDisc : Metric.closedBall c R ⊆ pC.region t y) {n : ℕ}
    (x : Fin (n+1) → ℝ) (hx : ∀ j, x j ∈ I.carrier)
    (hNodes : (fun j => (x j : ℂ)) ∈ circleNodeDomain n c R) (hDistinct : Function.Injective x) :
    confluentNewtonDensityRow pC t c R x y =
      (newtonDividedDifferenceDensity p.density t x (Fin.last n) y : ℂ) := by
  have hf : DifferentiableOn ℂ (fun z => pC.density t z y) (Metric.closedBall c R) :=
    (pC.analytic t ht y hy).2.differentiableOn.mono hDisc
  rw [confluentNewtonDensityRow, circleDividedDifference_eq_complexNewtonEvaluation _ c R hR hf _ hNodes]
  · exact complexNewtonEvaluation_eq_real_prefix x _ _ (fun j => (pC.restricts t ht y hy _ (hx j)).2)
  · exact Complex.ofReal_injective.comp hDistinct

/-- The real-node parameter domain for a fixed analytic circle. -/
def realCircleNodeDomain (n : ℕ) (c : ℂ) (R : ℝ) : Set (Fin (n+1) → ℝ) :=
  {x | (fun j => (x j : ℂ)) ∈ circleNodeDomain n c R}

theorem continuous_realNodeEmbedding (n : ℕ) :
    Continuous (fun x : Fin (n+1) → ℝ => fun j => (x j : ℂ)) := by
  exact continuous_pi (fun j => Complex.continuous_ofReal.comp (continuous_apply j))

theorem isOpen_realCircleNodeDomain (n : ℕ) (c : ℂ) (R : ℝ) :
    IsOpen (realCircleNodeDomain n c R) :=
  (isOpen_circleNodeDomain n c R).preimage (continuous_realNodeEmbedding n)

/-- Full continuity of the actual scalar confluent row at positive time,
through arbitrary coincident real nodes inside the chosen analytic circle. -/
theorem DensityExtension.continuousOn_confluentNewtonDensityRow
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C} (pC : DensityExtension p)
    (t : ℝ) (ht : 0 < t) (y : ℝ) (hy : y ∈ I.carrier)
    (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hDisc : Metric.closedBall c R ⊆ pC.region t y) (n : ℕ) :
    ContinuousOn (fun x : Fin (n+1) → ℝ => confluentNewtonDensityRow pC t c R x y)
      (realCircleNodeDomain n c R) := by
  have hf : ContinuousOn (fun z => pC.density t z y) (Metric.sphere c R) :=
    ((pC.analytic t ht y hy).2.continuousOn.mono hDisc).mono sphere_subset_closedBall
  exact (continuousOn_circleDividedDifference _ c R hR.le hf).comp
    (continuous_realNodeEmbedding n).continuousOn (fun _ h => h)

/-- Fully coincident scalar nodes have the exact derivative/factorial value
specified by the analytic confluent extension in Proposition 5.3. -/
theorem DensityExtension.confluentNewtonDensityRow_of_coincident
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C} (pC : DensityExtension p)
    (t : ℝ) (ht : 0 < t) (y : ℝ) (hy : y ∈ I.carrier)
    (a : ℝ) (R : ℝ) (hR : 0 < R)
    (hDisc : Metric.closedBall (a : ℂ) R ⊆ pC.region t y) (n : ℕ) :
    confluentNewtonDensityRow pC t (a : ℂ) R (fun _ : Fin (n+1) => a) y =
      iteratedDeriv n (fun z => pC.density t z y) (a : ℂ) / (n.factorial : ℂ) := by
  exact circleDividedDifference_of_coincident _ _ R hR
    ((pC.analytic t ht y hy).2.differentiableOn.mono hDisc)

/-- Distinct-node source rows converge to the genuine confluent row along
any approaching family. No desired continuity or confluent limit is assumed. -/
theorem DensityExtension.tendsto_newtonDividedDifferenceDensity
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C} (pC : DensityExtension p)
    (t : ℝ) (ht : 0 < t) (y : ℝ) (hy : y ∈ I.carrier)
    (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hDisc : Metric.closedBall c R ⊆ pC.region t y) {n : ℕ}
    {A : Type*} {l : Filter A} (u : A → Fin (n+1) → ℝ) (x : Fin (n+1) → ℝ)
    (hx : x ∈ realCircleNodeDomain n c R) (hu : Tendsto u l (𝓝 x))
    (hInterior : ∀ᶠ a in l, ∀ j, u a j ∈ I.carrier)
    (hDistinct : ∀ᶠ a in l, Function.Injective (u a)) :
    Tendsto (fun a => (newtonDividedDifferenceDensity p.density t (u a) (Fin.last n) y : ℂ))
      l (𝓝 (confluentNewtonDensityRow pC t c R x y)) := by
  have hCont := (pC.continuousOn_confluentNewtonDensityRow t ht y hy c R hR hDisc n).continuousAt
    ((isOpen_realCircleNodeDomain n c R).mem_nhds hx)
  have hNodes : ∀ᶠ a in l, u a ∈ realCircleNodeDomain n c R :=
    hu ((isOpen_realCircleNodeDomain n c R).mem_nhds hx)
  apply (hCont.tendsto.comp hu).congr'
  filter_upwards [hNodes,hInterior,hDistinct] with a ha hi hd
  exact pC.confluentNewtonDensityRow_eq_distinct t ht y hy c R hR hDisc (u a) hi ha hd

/-- A strict approximation of a weakly ordered row, including every pattern
of coincidences allowed by the source. -/
def splitNewtonNodes {n : ℕ} (x : Fin (n+1) → ℝ) (ε : ℝ) : Fin (n+1) → ℝ :=
  fun i => x i + ε * (i.val : ℝ)

theorem strictMono_splitNewtonNodes {n : ℕ} (x : Fin (n+1) → ℝ)
    (hx : Monotone x) (ε : ℝ) (hε : 0 < ε) : StrictMono (splitNewtonNodes x ε) := by
  intro i j hij
  apply add_lt_add_of_le_of_lt (hx hij.le)
  apply mul_lt_mul_of_pos_left _ hε
  exact_mod_cast hij

theorem tendsto_splitNewtonNodes {n : ℕ} (x : Fin (n+1) → ℝ) :
    Tendsto (splitNewtonNodes x) (𝓝[>] (0:ℝ)) (𝓝 x) := by
  have hc : Continuous (splitNewtonNodes x) := by
    apply continuous_pi
    intro i
    exact continuous_const.add (continuous_id.mul_const _)
  have hz : splitNewtonNodes x 0 = x := by ext i; simp [splitNewtonNodes]
  have h : Tendsto (splitNewtonNodes x) (𝓝[>] (0:ℝ)) (𝓝 (splitNewtonNodes x 0)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [hz] using h

/-- Genuine convergence from strictly ordered physical starts to any weakly
ordered physical start inside the fixed analytic circle. -/
theorem DensityExtension.tendsto_splitNewtonDensity
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C} (pC : DensityExtension p)
    (t : ℝ) (ht : 0 < t) (y : ℝ) (hy : y ∈ I.carrier)
    (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hDisc : Metric.closedBall c R ⊆ pC.region t y) {n : ℕ}
    (x : Fin (n+1) → ℝ) (hx : Monotone x) (hI : ∀ j, x j ∈ I.carrier)
    (hNodes : x ∈ realCircleNodeDomain n c R) :
    Tendsto (fun ε => (newtonDividedDifferenceDensity p.density t
      (splitNewtonNodes x ε) (Fin.last n) y : ℂ)) (𝓝[>] (0:ℝ))
      (𝓝 (confluentNewtonDensityRow pC t c R x y)) := by
  apply pC.tendsto_newtonDividedDifferenceDensity t ht y hy c R hR hDisc
    (splitNewtonNodes x) x hNodes (tendsto_splitNewtonNodes x)
  · have hOpen : IsOpen {u : Fin (n+1) → ℝ | ∀ j, u j ∈ I.carrier} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite (fun j => I.isOpen_carrier.preimage (continuous_apply j))
    exact tendsto_splitNewtonNodes x (hOpen.mem_nhds hI)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (strictMono_splitNewtonNodes x hx ε hε).injective

/-- The confluent row at a physical weak start is real; this is proved from
the actual real distinct-node rows, not assumed for the contour expression. -/
theorem DensityExtension.confluentNewtonDensityRow_im_eq_zero
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C} (pC : DensityExtension p)
    (t : ℝ) (ht : 0 < t) (y : ℝ) (hy : y ∈ I.carrier)
    (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hDisc : Metric.closedBall c R ⊆ pC.region t y) {n : ℕ}
    (x : Fin (n+1) → ℝ) (hx : Monotone x) (hI : ∀ j, x j ∈ I.carrier)
    (hNodes : x ∈ realCircleNodeDomain n c R) :
    (confluentNewtonDensityRow pC t c R x y).im = 0 := by
  have h := (Complex.continuous_im.tendsto _).comp
    (pC.tendsto_splitNewtonDensity t ht y hy c R hR hDisc x hx hI hNodes)
  have hz : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] (0:ℝ))
      (𝓝 (confluentNewtonDensityRow pC t c R x y).im) := by
    simpa only [Function.comp_def, Complex.ofReal_im] using h
  exact tendsto_nhds_unique hz tendsto_const_nhds

/-- The scalar real-valued confluent Newton density row. -/
def realConfluentNewtonDensityRow {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (pC : DensityExtension p) (t : ℝ) (c : ℂ) (R : ℝ) {n : ℕ}
    (x : Fin (n+1) → ℝ) (y : ℝ) : ℝ := (confluentNewtonDensityRow pC t c R x y).re

/-- The real scalar extension is jointly continuous in all starting nodes. -/
theorem DensityExtension.continuousOn_realConfluentNewtonDensityRow
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C} (pC : DensityExtension p)
    (t : ℝ) (ht : 0 < t) (y : ℝ) (hy : y ∈ I.carrier)
    (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hDisc : Metric.closedBall c R ⊆ pC.region t y) (n : ℕ) :
    ContinuousOn (fun x : Fin (n+1) → ℝ => realConfluentNewtonDensityRow pC t c R x y)
      (realCircleNodeDomain n c R) :=
  Complex.continuous_re.comp_continuousOn
    (pC.continuousOn_confluentNewtonDensityRow t ht y hy c R hR hDisc n)

/-- The real scalar extension agrees with the distinct-start row. -/
theorem DensityExtension.realConfluentNewtonDensityRow_eq_distinct
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C} (pC : DensityExtension p)
    (t : ℝ) (ht : 0 < t) (y : ℝ) (hy : y ∈ I.carrier)
    (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hDisc : Metric.closedBall c R ⊆ pC.region t y) {n : ℕ}
    (x : Fin (n+1) → ℝ) (hx : ∀ j, x j ∈ I.carrier)
    (hNodes : x ∈ realCircleNodeDomain n c R) (hDistinct : Function.Injective x) :
    realConfluentNewtonDensityRow pC t c R x y =
      newtonDividedDifferenceDensity p.density t x (Fin.last n) y := by
  rw [realConfluentNewtonDensityRow,
    pC.confluentNewtonDensityRow_eq_distinct t ht y hy c R hR hDisc x hx hNodes hDistinct,
    Complex.ofReal_re]

/-- Any two admissible analytic circles give the same confluent row at a
physical weak start. The source extension is independent of this local choice. -/
theorem DensityExtension.confluentNewtonDensityRow_independent_circle
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C} (pC : DensityExtension p)
    (t : ℝ) (ht : 0 < t) (y : ℝ) (hy : y ∈ I.carrier)
    (c₁ c₂ : ℂ) (R₁ R₂ : ℝ) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hDisc₁ : Metric.closedBall c₁ R₁ ⊆ pC.region t y)
    (hDisc₂ : Metric.closedBall c₂ R₂ ⊆ pC.region t y) {n : ℕ}
    (x : Fin (n+1) → ℝ) (hx : Monotone x) (hI : ∀ j, x j ∈ I.carrier)
    (hNodes₁ : x ∈ realCircleNodeDomain n c₁ R₁) (hNodes₂ : x ∈ realCircleNodeDomain n c₂ R₂) :
    confluentNewtonDensityRow pC t c₁ R₁ x y = confluentNewtonDensityRow pC t c₂ R₂ x y :=
  tendsto_nhds_unique
    (pC.tendsto_splitNewtonDensity t ht y hy c₁ R₁ hR₁ hDisc₁ x hx hI hNodes₁)
    (pC.tendsto_splitNewtonDensity t ht y hy c₂ R₂ hR₂ hDisc₂ x hx hI hNodes₂)

/-- A positive analytic circle around each physical scalar point exists from
the extension assumptions, rather than being an extra hypothesis in
the fully coincident case. -/
theorem DensityExtension.exists_coincident_circle
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C} (pC : DensityExtension p)
    (t : ℝ) (ht : 0 < t) (y : ℝ) (hy : y ∈ I.carrier) (a : ℝ) (ha : a ∈ I.carrier) :
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall (a : ℂ) R ⊆ pC.region t y := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp
    ((pC.analytic t ht y hy).1.mem_nhds (pC.restricts t ht y hy a ha).1)
  refine ⟨ε/2, half_pos hε, ?_⟩
  exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans hBall

/-- At a fully coincident physical start the actual ordinary source rows
converge to the analytic derivative/factorial value, with no radius assumption
left in the statement. -/
theorem DensityExtension.tendsto_newtonDensity_coincident
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C} (pC : DensityExtension p)
    (t : ℝ) (ht : 0 < t) (y : ℝ) (hy : y ∈ I.carrier)
    (a : ℝ) (ha : a ∈ I.carrier) (n : ℕ) :
    Tendsto (fun ε => (newtonDividedDifferenceDensity p.density t
      (splitNewtonNodes (fun _ : Fin (n+1) => a) ε) (Fin.last n) y : ℂ)) (𝓝[>] (0:ℝ))
      (𝓝 (iteratedDeriv n (fun z => pC.density t z y) (a : ℂ) / (n.factorial : ℂ))) := by
  obtain ⟨R,hR,hDisc⟩ := pC.exists_coincident_circle t ht y hy a ha
  have hNodes : (fun _ : Fin (n+1) => a) ∈ realCircleNodeDomain n (a : ℂ) R := by
    intro j
    exact Metric.mem_ball_self hR
  have h := pC.tendsto_splitNewtonDensity t ht y hy (a : ℂ) R hR hDisc
    (fun _ : Fin (n+1) => a) monotone_const (fun _ => ha) hNodes
  rwa [pC.confluentNewtonDensityRow_of_coincident t ht y hy a R hR hDisc n] at h

end
end ExactSolIPS
