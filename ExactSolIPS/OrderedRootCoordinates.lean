module

public import ExactSolIPS.MixedEntranceEstimates
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.DiracProba

@[expose] public section

open Filter Polynomial Set
open scoped BigOperators NNReal Topology
namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def particleRootPolynomial {N : ℕ} (x : Fin N → ℝ) : Polynomial ℝ :=
  ∏ i, (X - C (x i))

theorem roots_particleRootPolynomial {N : ℕ} (x : Fin N → ℝ) :
    (particleRootPolynomial x).roots = (List.ofFn x : Multiset ℝ) := by
  have he : particleRootPolynomial x =
      ((List.ofFn x : Multiset ℝ).map (fun a : ℝ => X - C a)).prod := by
    unfold particleRootPolynomial
    rw [← List.prod_ofFn]
    simp only [Multiset.map_coe,Multiset.prod_coe,List.ofFn_eq_map,List.map_map,Function.comp_def]
  rw [he,Polynomial.roots_multiset_prod_X_sub_C]

theorem particleRootPolynomial_inj_of_monotone {N : ℕ} {x y : Fin N → ℝ}
    (hx : Monotone x) (hy : Monotone y) (h : particleRootPolynomial x = particleRootPolynomial y) : x = y := by
  have hr := congrArg Polynomial.roots h
  rw [roots_particleRootPolynomial,roots_particleRootPolynomial] at hr
  have hp : List.Perm (List.ofFn x) (List.ofFn y) := Quotient.exact hr
  exact List.ofFn_injective (hp.eq_of_sortedLE hx.sortedLE_ofFn hy.sortedLE_ofFn)

private theorem continuous_particleRootPolynomial_coeff {N : ℕ} (s : Finset (Fin N)) (d : ℕ) :
    Continuous (fun x : Fin N → ℝ => (∏ i ∈ s, ((X : Polynomial ℝ) - C (x i))).coeff d) := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    simp_rw [mul_comm (X - C _),mul_sub,coeff_sub,coeff_mul_C]
    have h := (ih d).mul (continuous_apply i)
    cases d with
    | zero => simp only [coeff_mul_X_zero]; exact continuous_const.sub h
    | succ d => simp only [coeff_mul_X]; exact (ih d).sub h

def particleRootCoordinates {N : ℕ} (x : Fin N → ℝ) : Fin (N+1) → ℝ :=
  fun i => (particleRootPolynomial x).coeff i.val

theorem continuous_particleRootCoordinates (N : ℕ) : Continuous (particleRootCoordinates (N := N)) := by
  apply continuous_pi
  intro i
  exact continuous_particleRootPolynomial_coeff Finset.univ i.val

@[simp] theorem natDegree_particleRootPolynomial {N : ℕ} (x : Fin N → ℝ) :
    (particleRootPolynomial x).natDegree = N := by
  unfold particleRootPolynomial
  simp

@[simp] theorem monic_particleRootPolynomial {N : ℕ} (x : Fin N → ℝ) :
    (particleRootPolynomial x).Monic :=
  Polynomial.monic_prod_X_sub_C x Finset.univ

theorem particleRootCoordinates_inj_of_monotone {N : ℕ} {x y : Fin N → ℝ}
    (hx : Monotone x) (hy : Monotone y) (h : particleRootCoordinates x = particleRootCoordinates y) : x = y := by
  apply particleRootPolynomial_inj_of_monotone hx hy
  ext i
  by_cases hi : i < N+1
  · exact congrFun h ⟨i,hi⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp;omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by simp;omega)]

theorem norm_particle_le_rootCoordinates {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    ‖x i‖ ≤ 1 + ∑ j : Fin (N+1), ‖particleRootCoordinates x j‖ := by
  let p := particleRootPolynomial x
  have hp := monic_particleRootPolynomial x
  have hRoot : p.IsRoot (x i) := by
    simp only [p,particleRootPolynomial,Polynomial.IsRoot.def,Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hB := hRoot.norm_lt_cauchyBound hp.ne_zero
  have hSum : (Finset.range p.natDegree).sup (fun j => ‖p.coeff j‖₊) ≤
      ∑ j : Fin (N+1), ‖p.coeff j.val‖₊ := by
    apply Finset.sup_le
    intro j hj
    have hj' : j < N+1 := by simpa only [p,natDegree_particleRootPolynomial,Finset.mem_range] using (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
    exact Finset.single_le_sum (fun k _ => (show (0 : ℝ≥0) ≤ ‖p.coeff k.val‖₊ from zero_le)) (Finset.mem_univ (⟨j,hj'⟩ : Fin (N+1)))
  have hpLead : p.leadingCoeff = 1 := hp.leadingCoeff
  rw [Polynomial.cauchyBound,hpLead,nnnorm_one,div_one] at hB
  have H : ‖x i‖₊ ≤ 1 + ∑ j : Fin (N+1), ‖p.coeff j.val‖₊ := by
    calc
      ‖x i‖₊ ≤ (Finset.range p.natDegree).sup (fun j => ‖p.coeff j‖₊) + 1 := hB.le
      _ ≤ (∑ j : Fin (N+1), ‖p.coeff j.val‖₊) + 1 := add_le_add hSum le_rfl
      _ = _ := add_comm _ _
  simpa only [NNReal.coe_add,NNReal.coe_one,NNReal.coe_sum,coe_nnnorm,p,particleRootCoordinates] using
    (show (‖x i‖₊ : ℝ) ≤ ((1 + ∑ j : Fin (N+1), ‖p.coeff j.val‖₊ : ℝ≥0) : ℝ) from by exact_mod_cast H)

/-- Coefficients of the monic particle polynomial determine the ordered row
continuously, including every pattern of repeated roots. -/
theorem ordered_rootCoordinates_local_inverse {N : ℕ} (x : Fin N → ℝ) (hx : Monotone x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : Fin N → ℝ, Monotone y →
      dist (particleRootCoordinates y) (particleRootCoordinates x) < δ → dist y x < ε := by
  classical
  by_contra hNo
  push Not at hNo
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hrPos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  choose y hMono hNear hFar using fun n => hNo (r n) (hrPos n)
  have hCoord : Tendsto (fun n => particleRootCoordinates (y n)) atTop (𝓝 (particleRootCoordinates x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hNear n).le) hr
  obtain ⟨R,hR⟩ := (Metric.isBounded_range_of_tendsto _ hCoord).exists_norm_le
  let D := max R 0
  have hD : 0 ≤ D := le_max_right _ _
  have hR' (n : ℕ) : ‖particleRootCoordinates (y n)‖ ≤ D :=
    (hR _ (mem_range_self n)).trans (le_max_left _ _)
  let B := 1 + ((N+1 : ℕ) : ℝ) * D
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hRow (n : ℕ) : ‖y n‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    apply (norm_particle_le_rootCoordinates (y n) i).trans
    apply add_le_add_right
    calc
      (∑ j : Fin (N+1), ‖particleRootCoordinates (y n) j‖) ≤ ∑ _ : Fin (N+1), D :=
        Finset.sum_le_sum fun j _ => (norm_le_pi_norm _ j).trans (hR' n)
      _ = _ := by simp
  obtain ⟨z,hz,φ,hφ,hSub⟩ := (isCompact_closedBall (0 : Fin N → ℝ) B).tendsto_subseq
    (fun n => by simpa only [Metric.mem_closedBall,dist_zero_right] using hRow n)
  have hzMono : Monotone z := isClosed_monotone.mem_of_tendsto hSub (Eventually.of_forall fun n => hMono (φ n))
  have h₁ : Tendsto (fun n => particleRootCoordinates (y (φ n))) atTop (𝓝 (particleRootCoordinates z)) :=
    (continuous_particleRootCoordinates N).continuousAt.tendsto.comp hSub
  have h₂ : Tendsto (fun n => particleRootCoordinates (y (φ n))) atTop (𝓝 (particleRootCoordinates x)) :=
    hCoord.comp hφ.tendsto_atTop
  have hCoords : particleRootCoordinates z = particleRootCoordinates x := tendsto_nhds_unique h₁ h₂
  have hzx : z = x := particleRootCoordinates_inj_of_monotone hzMono hx hCoords
  have hDist : ε ≤ dist z x := ge_of_tendsto (hSub.dist (tendsto_const_nhds (x := x)))
    (Eventually.of_forall fun n => hFar (φ n))
  rw [hzx,dist_self] at hDist
  exact (not_le_of_gt hε) hDist


/-- A nonnegative polynomial in the particle row measuring the change of all
coefficients of its monic root polynomial. -/
def rootCoefficientSquareDistance {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  ∑ j : Fin (N+1), (particleRootCoordinates y j - particleRootCoordinates x j)^2

theorem rootCoefficientSquareDistance_nonneg {N : ℕ} (x y : Fin N → ℝ) :
    0 ≤ rootCoefficientSquareDistance x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_rootCoefficientSquareDistance {N : ℕ} (x : Fin N → ℝ) :
    Continuous (rootCoefficientSquareDistance x) := by
  apply continuous_finsetSum
  intro j _
  exact (((continuous_apply j).comp (continuous_particleRootCoordinates N)).sub continuous_const).pow 2

private theorem sq_dist_rootCoordinates_le {N : ℕ} (x y : Fin N → ℝ) :
    dist (particleRootCoordinates y) (particleRootCoordinates x)^2 ≤ rootCoefficientSquareDistance x y := by
  let g := rootCoefficientSquareDistance x y
  have hg : 0 ≤ g := rootCoefficientSquareDistance_nonneg x y
  have hNorm : ‖particleRootCoordinates y - particleRootCoordinates x‖ ≤ Real.sqrt g := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg g)).mpr
    intro j
    have hsq : (particleRootCoordinates y j - particleRootCoordinates x j)^2 ≤ g :=
      Finset.single_le_sum (fun k _ => sq_nonneg (particleRootCoordinates y k - particleRootCoordinates x k))
        (Finset.mem_univ j)
    have hNormSq : ‖(particleRootCoordinates y - particleRootCoordinates x) j‖^2 =
        (particleRootCoordinates y j - particleRootCoordinates x j)^2 := by
      simp only [Pi.sub_apply,Real.norm_eq_abs,sq_abs]
    nlinarith [norm_nonneg ((particleRootCoordinates y - particleRootCoordinates x) j),
      Real.sqrt_nonneg g,Real.sq_sqrt hg]
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (particleRootCoordinates y - particleRootCoordinates x),Real.sq_sqrt hg]

/-- Vanishing second moments of the root coefficients force concentration of
the ordered particle row, including rows with repeated initial roots. -/
theorem tendsto_orderedParticle_tail_of_rootCoefficient_secondMoment
    {N : ℕ} {A : Type*} {l : Filter A} (ν : A → MeasureTheory.ProbabilityMeasure (Fin N → ℝ))
    (x : Fin N → ℝ) (hx : Monotone x)
    (hSupport : ∀ a, ∀ᵐ y ∂(ν a : MeasureTheory.Measure (Fin N → ℝ)), Monotone y)
    (hInt : ∀ a, MeasureTheory.Integrable (rootCoefficientSquareDistance x) (ν a : MeasureTheory.Measure (Fin N → ℝ)))
    (hMoment : Tendsto (fun a => ∫ y, rootCoefficientSquareDistance x y ∂(ν a : MeasureTheory.Measure (Fin N → ℝ))) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun a => (ν a : MeasureTheory.Measure (Fin N → ℝ)).real {y | ε ≤ dist y x}) l (𝓝 0) := by
  obtain ⟨δ,hδ,hNear⟩ := ordered_rootCoordinates_local_inverse x hx hε
  have hδsq : 0 < δ^2 := sq_pos_of_pos hδ
  have hBound (a : A) : (ν a : MeasureTheory.Measure (Fin N → ℝ)).real {y | ε ≤ dist y x} ≤
      (∫ y, rootCoefficientSquareDistance x y ∂(ν a : MeasureTheory.Measure (Fin N → ℝ))) / δ^2 := by
    have hSubset : {y | ε ≤ dist y x} ≤ᵐ[(ν a : MeasureTheory.Measure (Fin N → ℝ))]
        {y | δ^2 ≤ rootCoefficientSquareDistance x y} := by
      filter_upwards [hSupport a] with y hy hFar
      have hCoeff : δ ≤ dist (particleRootCoordinates y) (particleRootCoordinates x) := by
        by_contra hNo
        exact (not_lt_of_ge hFar) (hNear y hy (lt_of_not_ge hNo))
      have hSq := sq_dist_rootCoordinates_le x y
      nlinarith [dist_nonneg (x := particleRootCoordinates y) (y := particleRootCoordinates x)]
    have hMono : (ν a : MeasureTheory.Measure (Fin N → ℝ)).real {y | ε ≤ dist y x} ≤
        (ν a : MeasureTheory.Measure (Fin N → ℝ)).real {y | δ^2 ≤ rootCoefficientSquareDistance x y} :=
      ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono_ae hSubset)
    apply hMono.trans
    apply (le_div_iff₀ hδsq).mpr
    have H := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (MeasureTheory.ae_of_all _ fun y => rootCoefficientSquareDistance_nonneg x y) (hInt a) (δ^2)
    simpa only [mul_comm] using H
  apply squeeze_zero (fun a => ENNReal.toReal_nonneg) hBound
  simpa only [zero_div] using hMoment.div_const (δ^2)


/-- Second-moment concentration of the monic root coefficients implies weak
convergence to the deterministic ordered row. This reduces the time-zero
entrance limit to finitely many symmetric polynomial moments. -/
theorem tendsto_orderedParticle_of_rootCoefficient_secondMoment
    {N : ℕ} {A : Type*} {l : Filter A} [l.NeBot] [l.IsCountablyGenerated]
    (ν : A → MeasureTheory.ProbabilityMeasure (Fin N → ℝ))
    (x : Fin N → ℝ) (hx : Monotone x)
    (hSupport : ∀ a, ∀ᵐ y ∂(ν a : MeasureTheory.Measure (Fin N → ℝ)), Monotone y)
    (hInt : ∀ a, MeasureTheory.Integrable (rootCoefficientSquareDistance x) (ν a : MeasureTheory.Measure (Fin N → ℝ)))
    (hMoment : Tendsto (fun a => ∫ y, rootCoefficientSquareDistance x y ∂(ν a : MeasureTheory.Measure (Fin N → ℝ))) l (𝓝 0)) :
    Tendsto ν l (𝓝 (MeasureTheory.diracProba x)) := by
  apply MeasureTheory.tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  by_cases hxU : x ∈ U
  · rw [MeasureTheory.diracProba_toMeasure_apply_of_mem hxU]
    obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hU x hxU
    have hTail := tendsto_orderedParticle_tail_of_rootCoefficient_secondMoment ν x hx hSupport hInt hMoment hε
    have hComp : Tendsto (fun a => (ν a : MeasureTheory.Measure (Fin N → ℝ)).real Uᶜ) l (𝓝 0) := by
      apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) ?_ hTail
      intro a
      apply MeasureTheory.measureReal_mono (h₂ := MeasureTheory.measure_ne_top _ _)
      intro y hy
      change ε ≤ dist y x
      by_contra hNo
      have hIn : y ∈ Metric.ball x ε := by simpa only [Metric.mem_ball] using lt_of_not_ge hNo
      exact hy (hBall hIn)
    have hMass : Tendsto (fun a => (ν a : MeasureTheory.Measure (Fin N → ℝ)).real U) l (𝓝 1) := by
      have H := (tendsto_const_nhds (x := (1 : ℝ))).sub hComp
      simp only [sub_zero] at H
      apply H.congr' (Eventually.of_forall fun a => ?_)
      have hAdd := MeasureTheory.probReal_add_probReal_compl (μ := (ν a : MeasureTheory.Measure (Fin N → ℝ))) hU.measurableSet
      linarith
    have hEnn : Tendsto (fun a => (ν a : MeasureTheory.Measure (Fin N → ℝ)) U) l (𝓝 (1 : ENNReal)) := by
      have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hMass
      simpa only [Function.comp_def,ENNReal.ofReal_one,MeasureTheory.Measure.real,ENNReal.ofReal_toReal
        (MeasureTheory.measure_ne_top _ _)] using H
    exact hEnn.liminf_eq.ge
  · rw [MeasureTheory.diracProba_toMeasure_apply' x hU.measurableSet,Set.indicator_of_notMem hxU]
    exact bot_le


/-- Squared changes of the particle polynomial at a finite interpolation grid. -/
def rootEvaluationSquareDistance {N : ℕ} (nodes : Fin (N+1) → ℝ) (x y : Fin N → ℝ) : ℝ :=
  ∑ k : Fin (N+1), ((particleRootPolynomial y).eval (nodes k) - (particleRootPolynomial x).eval (nodes k))^2

/-- A fixed set of distinct evaluation points controls all coefficient errors
by Lagrange interpolation and the finite Cauchy–Schwarz inequality. -/
theorem rootCoefficientSquareDistance_le_evaluations {N : ℕ}
    (nodes : Fin (N+1) → ℝ) (hnodes : Function.Injective nodes) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : Fin N → ℝ,
      rootCoefficientSquareDistance x y ≤ K * rootEvaluationSquareDistance nodes x y := by
  classical
  let b (k i : Fin (N+1)) := (Lagrange.basis Finset.univ nodes k).coeff i.val
  let K := ∑ i : Fin (N+1), ∑ k : Fin (N+1), (b k i)^2
  refine ⟨K,Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)),fun x y => ?_⟩
  let d := particleRootPolynomial y - particleRootPolynomial x
  have hDegree : d.degree < (Finset.univ : Finset (Fin (N+1))).card := by
    have h₁ : (particleRootPolynomial y).degree ≤ N := by
      simpa only [natDegree_particleRootPolynomial] using Polynomial.degree_le_natDegree (p := particleRootPolynomial y)
    have h₂ : (particleRootPolynomial x).degree ≤ N := by
      simpa only [natDegree_particleRootPolynomial] using Polynomial.degree_le_natDegree (p := particleRootPolynomial x)
    apply (Polynomial.degree_sub_le_of_le h₁ h₂).trans_lt
    simp only [Finset.card_univ,Fintype.card_fin,max_self]
    exact_mod_cast Nat.lt_succ_self N
  have hEq (i : Fin (N+1)) : particleRootCoordinates y i - particleRootCoordinates x i =
      ∑ k : Fin (N+1), ((particleRootPolynomial y).eval (nodes k) - (particleRootPolynomial x).eval (nodes k)) * b k i := by
    have he := congrArg (fun p : Polynomial ℝ => p.coeff i.val)
      (Lagrange.eq_interpolate (f := d) hnodes.injOn hDegree)
    simpa only [d,particleRootCoordinates,Polynomial.coeff_sub,Lagrange.interpolate_apply,
      Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.eval_sub,b] using he
  unfold rootCoefficientSquareDistance
  simp_rw [hEq]
  calc
    _ ≤ ∑ i : Fin (N+1), (∑ k : Fin (N+1),
        ((particleRootPolynomial y).eval (nodes k) - (particleRootPolynomial x).eval (nodes k))^2) *
        ∑ k : Fin (N+1), (b k i)^2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = _ := by simp only [← Finset.mul_sum,K,rootEvaluationSquareDistance]; ring

/-- The finite evaluation-grid second moments suffice for the full weak
Dirac limit of the ordered particle law. Each evaluation is the product
observable with scalar polynomial test `q(y)=nodes_k−y`. -/
theorem tendsto_orderedParticle_of_rootEvaluation_secondMoments
    {N : ℕ} {A : Type*} {l : Filter A} [l.NeBot] [l.IsCountablyGenerated]
    (ν : A → MeasureTheory.ProbabilityMeasure (Fin N → ℝ))
    (x : Fin N → ℝ) (hx : Monotone x) (nodes : Fin (N+1) → ℝ) (hnodes : Function.Injective nodes)
    (hSupport : ∀ a, ∀ᵐ y ∂(ν a : MeasureTheory.Measure (Fin N → ℝ)), Monotone y)
    (hInt : ∀ a k, MeasureTheory.Integrable (fun y =>
      ((particleRootPolynomial y).eval (nodes k) - (particleRootPolynomial x).eval (nodes k))^2)
      (ν a : MeasureTheory.Measure (Fin N → ℝ)))
    (hMoment : ∀ k, Tendsto (fun a => ∫ y,
      ((particleRootPolynomial y).eval (nodes k) - (particleRootPolynomial x).eval (nodes k))^2
        ∂(ν a : MeasureTheory.Measure (Fin N → ℝ))) l (𝓝 0)) :
    Tendsto ν l (𝓝 (MeasureTheory.diracProba x)) := by
  obtain ⟨K,hK,hBound⟩ := rootCoefficientSquareDistance_le_evaluations nodes hnodes
  let G := rootCoefficientSquareDistance x
  let H := rootEvaluationSquareDistance nodes x
  have hHI (a : A) : MeasureTheory.Integrable H (ν a : MeasureTheory.Measure (Fin N → ℝ)) :=
    MeasureTheory.integrable_finsetSum _ (fun k _ => hInt a k)
  have hGI (a : A) : MeasureTheory.Integrable G (ν a : MeasureTheory.Measure (Fin N → ℝ)) :=
    ((hHI a).const_mul K).mono' (continuous_rootCoefficientSquareDistance x).measurable.aestronglyMeasurable
      (MeasureTheory.ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (rootCoefficientSquareDistance_nonneg x y)]
        exact hBound x y)
  have hHlim : Tendsto (fun a => ∫ y, H y ∂(ν a : MeasureTheory.Measure (Fin N → ℝ))) l (𝓝 0) := by
    simp_rw [H,rootEvaluationSquareDistance,MeasureTheory.integral_finsetSum _ (fun k _ => hInt _ k)]
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => hMoment k)
  apply tendsto_orderedParticle_of_rootCoefficient_secondMoment ν x hx hSupport hGI
  have hBig : Tendsto (fun a => K * ∫ y, H y ∂(ν a : MeasureTheory.Measure (Fin N → ℝ))) l (𝓝 0) := by
    simpa only [mul_zero] using hHlim.const_mul K
  apply squeeze_zero (fun a => MeasureTheory.integral_nonneg fun y => rootCoefficientSquareDistance_nonneg x y) ?_ hBig
  intro a
  rw [← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mono (hGI a) ((hHI a).const_mul K) (hBound x)

end
end ExactSolIPS
