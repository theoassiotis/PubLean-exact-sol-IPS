module

public import ExactSolIPS.MixedEntranceEstimates
public import ExactSolIPS.ScalarDerivativeDeterminant
public import ExactSolIPS.OrderedRootCoordinates

/-!
# Mixed-collision entrance moments and continuity at zero

For the noncolliding Vandermonde Doob transition law in Theorem 1.9, the
Newton-row extension of (24) has the same polynomial moment identities as
the strict-start law. We apply the scalar polynomial flow (33), (79) and the
ordered Andréief identity to product polynomial observables. The moment
matrix is continuous in time through zero, even when the start has repeated
coordinates. At zero its determinant reduces to the initial product by the
Newton/Vandermonde determinant identity.

The tests `q(u)=r-u` and `q(u)^2` give second-moment concentration of the monic
particle polynomial at finitely many points. Lagrange interpolation and
continuity of the ordered real roots then give the weak Dirac limit. This
supplies a transition-law entrance continuity statement; path construction
and identification with the repulsive SDE remain separate.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped BigOperators ContDiff NNReal Topology
namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem newtonDensity_polynomial_moment {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (h : PolynomialDensityAgreement I C p) {t : ℝ} (ht : 0 < t)
    {N : ℕ} (x : Fin N → ℝ) (hx : ∀ j, x j ∈ I.carrier) (i : Fin N) (q : Polynomial ℝ) :
    IntegrableOn (fun y => q.eval y * newtonDividedDifferenceDensity p.density t x i y) I.carrier volume ∧
      (∫ y in I.carrier, q.eval y * newtonDividedDifferenceDensity p.density t x i y) =
        newtonPrefixEvaluation x i (realPolynomialFlow C t q) := by
  let s := Finset.univ.filter (fun m : Fin N => m ≤ i)
  let d (m : Fin N) := ∏ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ i ∧ k ≠ m), (x m-x k)
  have hMom := p.realPolynomialDensityMoment h q ht
  have hRow (m : Fin N) : IntegrableOn (fun y => (q.eval y * p.density t (x m) y) / d m) I.carrier volume :=
    ((hMom.2 (x m) (hx m)).1).div_const _
  have hEq (y : ℝ) : q.eval y * newtonDividedDifferenceDensity p.density t x i y =
      ∑ m ∈ s, q.eval y * p.density t (x m) y / d m := by
    simp only [newtonDividedDifferenceDensity,newtonPrefixEvaluation,s,d,Finset.mul_sum,mul_div_assoc]
  simp_rw [hEq]
  refine ⟨integrable_finsetSum _ (fun m _ => hRow m),?_⟩
  rw [integral_finsetSum _ (fun m _ => hRow m)]
  unfold newtonPrefixEvaluation
  apply Finset.sum_congr rfl
  intro m _
  rw [integral_div,(hMom.2 (x m) (hx m)).2]

/-- Every real Newton limit with the source pointwise property inherits all
polynomially weighted L¹ limits from the scalar derivative estimate. -/
theorem weightedL1_confluentNewtonRow_of_pointwise
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (h : ScalarStartDerivativeLocalL1 p) {t : ℝ} (ht : 0 < t) {N : ℕ}
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) (i : Fin N)
    (F : ℝ → ℝ) (hF : ∀ y ∈ I.carrier, Tendsto
      (fun z => newtonDividedDifferenceDensity p.density t z i y)
        (𝓝[{z | strictChamber I z}] x) (𝓝 (F y))) (q : Polynomial ℝ) :
    IntegrableOn (fun y => q.eval y * F y) I.carrier volume ∧
      Tendsto (fun z => ∫ y in I.carrier,
        ‖q.eval y * (newtonDividedDifferenceDensity p.density t z i y - F y)‖)
        (𝓝[{z | strictChamber I z}] x) (𝓝 0) := by
  let l := 𝓝[{z | strictChamber I z}] x
  let : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_strictChamber x hx)
  obtain ⟨G,_,hG,hL1⟩ := h.exists_weightedL1_confluentNewtonRow ht x hx i
  have hEq : EqOn F G I.carrier := fun y hy => tendsto_nhds_unique (hF y hy) (hG y hy)
  have hAE : F =ᵐ[volume.restrict I.carrier] G :=
    (ae_restrict_mem I.measurableSet_carrier).mono fun y hy => hEq hy
  refine ⟨(hL1 q).1.congr (hAE.mono fun y he => congrArg (fun v : ℝ => q.eval y * v) he.symm),?_⟩
  apply (hL1 q).2.congr'
  exact Eventually.of_forall fun z => integral_congr_ae (hAE.mono fun y he =>
    congrArg (fun v : ℝ => ‖q.eval y * (newtonDividedDifferenceDensity p.density t z i y - v)‖) he.symm)

/-- The integral of a confluent scalar row against a polynomial is the
confluent limit of the polynomial-flow divided differences in (33), (79). -/
theorem confluentNewtonRow_polynomialMoment_limit
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (h : ScalarStartDerivativeLocalL1 p) (hMoment : PolynomialDensityAgreement I C p)
    {t : ℝ} (ht : 0 < t) {N : ℕ} (x : Fin N → ℝ) (hx : Direction.up.chamber I x)
    (i : Fin N) (F : ℝ → ℝ) (hF : ∀ y ∈ I.carrier, Tendsto
      (fun z => newtonDividedDifferenceDensity p.density t z i y)
        (𝓝[{z | strictChamber I z}] x) (𝓝 (F y))) (q : Polynomial ℝ) :
    IntegrableOn (fun y => q.eval y * F y) I.carrier volume ∧
      Tendsto (fun z => newtonPrefixEvaluation z i (realPolynomialFlow C t q))
        (𝓝[{z | strictChamber I z}] x) (𝓝 (∫ y in I.carrier, q.eval y * F y)) := by
  obtain ⟨hI,hL1⟩ := weightedL1_confluentNewtonRow_of_pointwise h ht x hx i F hF q
  refine ⟨hI,?_⟩
  have hT : Tendsto (fun z => ∫ y in I.carrier, q.eval y * newtonDividedDifferenceDensity p.density t z i y)
      (𝓝[{z | strictChamber I z}] x) (𝓝 (∫ y in I.carrier, q.eval y * F y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hL1
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hZ := (newtonDensity_polynomial_moment p hMoment ht z hz.1 i q).1
    rw [← integral_sub hZ hI]
    apply (norm_integral_le_integral_norm _).trans_eq
    congr 1
    funext y
    rw [mul_sub]
  apply hT.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (newtonDensity_polynomial_moment p hMoment ht z hz.1 i q).2


private theorem realPolynomialFlow_eq_fixedDegree_sum (C : Coefficients) (q : Polynomial ℝ) (t : ℝ) :
    let f := q.map (algebraMap ℝ ℂ)
    let A := polynomialGeneratorEndomorphism C f.natDegree
    let c := (NormedSpace.exp ((t : ℂ) • A)) (polynomialCoordinates f.natDegree f)
    realPolynomialFlow C t q = fun x : ℝ => ∑ d : Fin (f.natDegree+1), (c d).re * x ^ d.val := by
  intro f A c
  funext x
  unfold realPolynomialFlow
  rw [polynomialFlow_eq_exp C (t : ℂ) f.natDegree f le_rfl]
  simp only [polynomialReconstruction,LinearMap.coe_mk,AddHom.coe_mk,Polynomial.eval_finsetSum,
    Polynomial.eval_monomial,Complex.re_sum,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  rfl

/-- The real polynomial flow and all its spatial derivatives are continuous
in the time parameter, including at time zero. -/
theorem continuous_time_iteratedDeriv_realPolynomialFlow
    (C : Coefficients) (q : Polynomial ℝ) (m : ℕ) (x : ℝ) :
    Continuous (fun t : ℝ => iteratedDeriv m (realPolynomialFlow C t q) x) := by
  let f := q.map (algebraMap ℝ ℂ)
  let A := polynomialGeneratorEndomorphism C f.natDegree
  let c (t : ℝ) := (NormedSpace.exp ((t : ℂ) • A)) (polynomialCoordinates f.natDegree f)
  have hc : Continuous c := by
    apply Continuous.clm_apply
    · have hExp : Continuous (NormedSpace.exp :
          ((Fin (f.natDegree+1) → ℂ) →L[ℂ] (Fin (f.natDegree+1) → ℂ)) → _ ) := by
        rw [← continuousOn_univ, ← Metric.eball_top_eq_univ
          (0 : (Fin (f.natDegree+1) → ℂ) →L[ℂ] (Fin (f.natDegree+1) → ℂ)),
          ← NormedSpace.expSeries_radius_eq_top ℂ
            ((Fin (f.natDegree+1) → ℂ) →L[ℂ] (Fin (f.natDegree+1) → ℂ))]
        exact NormedSpace.continuousOn_exp (𝕂 := ℂ)
      exact hExp.comp (Complex.continuous_ofReal.smul continuous_const)
    · exact continuous_const
  have hEq (t : ℝ) : iteratedDeriv m (realPolynomialFlow C t q) x =
      ∑ d : Fin (f.natDegree+1), (c t d).re * iteratedDeriv m (fun y : ℝ => y ^ d.val) x := by
    rw [realPolynomialFlow_eq_fixedDegree_sum C q t]
    rw [iteratedDeriv_fun_sum (fun _ _ => by fun_prop)]
    simp only [iteratedDeriv_const_mul_field]
    rfl
  simp_rw [hEq]
  apply continuous_finsetSum
  intro d _
  exact (Complex.continuous_re.comp ((continuous_apply d).comp hc)).mul continuous_const

private theorem contDiff_realPolynomialFlow (C : Coefficients) (q : Polynomial ℝ) (t : ℝ) :
    ContDiff ℝ ∞ (realPolynomialFlow C t q) := by
  rw [realPolynomialFlow_eq_fixedDegree_sum C q t]
  fun_prop

/-- Divided differences of the polynomial-flow row have a confluent extension
which remains continuous in time through zero for every collision pattern. -/
theorem exists_timeContinuous_confluentPolynomialFlowRow
    {I : Interval} {C : Coefficients} {N : ℕ} (x : Fin N → ℝ) (hx : Direction.up.chamber I x)
    (i : Fin N) (q : Polynomial ℝ) :
    ∃ G : ℝ → ℝ, Continuous G ∧ ∀ t : ℝ,
      Tendsto (fun z => newtonPrefixEvaluation z i (realPolynomialFlow C t q))
        (𝓝[{z | strictChamber I z}] x) (𝓝 (G t)) := by
  let l := 𝓝[{z | strictChamber I z}] x
  have hS : ∀ᶠ z in l, strictChamber I z := self_mem_nhdsWithin
  obtain ⟨G,hG,hLim⟩ := exists_continuousOn_finiteNodeDividedDifference_limit
    (Y := Set.univ) I.isOpen_carrier I.convex_carrier
    (fun t => realPolynomialFlow C t q)
    (fun t _ => (contDiff_realPolynomialFlow C q t).contDiffOn)
    (fun m u _ => (continuous_time_iteratedDeriv_realPolynomialFlow C q m u).continuousOn)
    l id x nhdsWithin_le_nhds (hS.mono fun _ hz => hz.2) (hS.mono fun _ hz => hz.1)
    hx.1 (Finset.Iic i)
  refine ⟨G,continuousOn_univ.mp hG,fun t => ?_⟩
  simpa only [newtonPrefixEvaluation_eq_finiteNodeDividedDifference,id_eq] using hLim t (mem_univ t)


private theorem det_monomial_rows {N : ℕ} (x : Fin N → ℝ) :
    (Matrix.of (fun i j : Fin N => x i ^ j.val)).det = vandermonde x := by
  change (Matrix.vandermonde x).det = _
  rw [Matrix.det_vandermonde]
  unfold vandermonde
  congr 1
  ext i
  congr 1
  ext j
  simp

private theorem realPolynomialFlow_zero (C : Coefficients) (q : Polynomial ℝ) :
    realPolynomialFlow C 0 q = q.eval := by
  funext x
  simp only [realPolynomialFlow,Complex.ofReal_zero,polynomialFlow_zero_time,eval_map_real_complex,Complex.ofReal_re]

/-- The expectation of a product of a fixed scalar polynomial has a continuous
extension in time through zero, for all mixed Newton entrance rows. -/
theorem exists_timeContinuous_newtonEntrance_productMoment
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (h : ScalarStartDerivativeLocalL1 p) (hMoment : PolynomialDensityAgreement I C p)
    {N : ℕ} (x : Fin N → ℝ) (hx : Direction.up.chamber I x) (q : Polynomial ℝ) :
    ∃ M : ℝ → ℝ, Continuous M ∧ M 0 = ∏ j : Fin N, q.eval (x j) ∧
      ∀ t : ℝ, 0 < t → ∀ F : Fin N → ℝ → ℝ,
        (∀ i y, y ∈ I.carrier → Tendsto (fun z => newtonDividedDifferenceDensity p.density t z i y)
          (𝓝[{z | strictChamber I z}] x) (𝓝 (F i y))) →
        Integrable (fun y => (∏ j : Fin N, q.eval (y j)) * newtonEntranceDensity C t F y) (chamberLebesgue I N) ∧
          (∫ y, (∏ j : Fin N, q.eval (y j)) * newtonEntranceDensity C t F y ∂chamberLebesgue I N) = M t := by
  classical
  let l := 𝓝[{z | strictChamber I z}] x
  let : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_strictChamber x hx)
  let qj (j : Fin N) : Polynomial ℝ := q * X ^ j.val
  have hRows (i j : Fin N) := exists_timeContinuous_confluentPolynomialFlowRow (C := C) x hx i (qj j)
  choose G hCont hLim using hRows
  let M (t : ℝ) := Real.exp (-t * vandermondeEigenvalue C N) * (Matrix.of (fun i j : Fin N => G i j t)).det
  have hM : Continuous M := by
    apply (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul
    exact continuous_id.matrix_det.comp (continuous_pi fun i => continuous_pi fun j => hCont i j)
  have hAt (t : ℝ) : Tendsto (fun z => (Matrix.of (fun i j : Fin N =>
      newtonPrefixEvaluation z i (realPolynomialFlow C t (qj j)))).det) l
      (𝓝 (Matrix.of (fun i j : Fin N => G i j t)).det) := by
    apply continuous_id.matrix_det.continuousAt.tendsto.comp
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hLim i j t
  have hZero : (Matrix.of (fun i j : Fin N => G i j 0)).det = ∏ j : Fin N, q.eval (x j) := by
    have H := hAt 0
    have hEq : (fun z => (Matrix.of (fun i j : Fin N =>
        newtonPrefixEvaluation z i (realPolynomialFlow C 0 (qj j)))).det) =ᶠ[l]
          fun z => ∏ j : Fin N, q.eval (z j) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hMatrix : Matrix.of (fun i j : Fin N => newtonPrefixEvaluation z i (realPolynomialFlow C 0 (qj j))) =
          newtonDividedDifferenceRows z (Matrix.of (fun i j : Fin N => q.eval (z i) * (z i)^j.val)) := by
        ext i j
        simp only [Matrix.of_apply,newtonDividedDifferenceRows_apply,realPolynomialFlow_zero,
          newtonPrefixEvaluation,qj,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X]
      have hDetMono : (Matrix.det (fun i j : Fin N => z i ^ j.val)) = vandermonde z := det_monomial_rows z
      rw [hMatrix,det_newtonDividedDifferenceRows,Matrix.det_mul_column,hDetMono,
        mul_div_cancel_right₀ _ (vandermonde_pos_of_strictMono hz.2).ne']
    have hProd : Continuous (fun z : Fin N → ℝ => ∏ j : Fin N, q.eval (z j)) := by fun_prop
    exact tendsto_nhds_unique (H.congr' hEq) ((hProd.tendsto x).mono_left nhdsWithin_le_nhds)
  refine ⟨M,hM,?_,fun t ht F hF => ?_⟩
  · simp only [M,neg_zero,zero_mul,Real.exp_zero,one_mul,hZero]
  have hPair (i j : Fin N) := confluentNewtonRow_polynomialMoment_limit h hMoment ht x hx i (F i) (hF i) (qj j)
  have hIntEq (i j : Fin N) : (∫ y in I.carrier, (qj j).eval y * F i y) = G i j t :=
    tendsto_nhds_unique (hPair i j).2 (hLim i j t)
  let g (j : Fin N) (y : ℝ) := q.eval y * y^j.val
  have hFG (i j : Fin N) : IntegrableOn (fun y => F i y * g j y) I.carrier volume := by
    simpa only [qj,g,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,mul_comm] using (hPair i j).1
  have hAnd := integral_andreief_ordered_interval I F g hFG
  have hAndEq : (∫ y, andreiefIntegrand F g y ∂chamberLebesgue I N) =
      (Matrix.of (fun i j => ∫ u in I.carrier, F i u * g j u)).det := hAnd.2
  have hPoint (y : Fin N → ℝ) : (∏ j : Fin N, q.eval (y j)) * newtonEntranceDensity C t F y =
      Real.exp (-t * vandermondeEigenvalue C N) * andreiefIntegrand F g y := by
    have hGM : Matrix.of (fun i j => g i (y j)) =
        Matrix.of (fun i j : Fin N => q.eval (y j) * (Matrix.vandermonde y).transpose i j) := rfl
    unfold andreiefIntegrand
    have hV : (Matrix.vandermonde y).det = vandermonde y := det_monomial_rows y
    rw [hGM,Matrix.det_mul_row,Matrix.det_transpose,hV]
    unfold newtonEntranceDensity
    ring
  simp_rw [hPoint]
  refine ⟨hAnd.1.const_mul _,?_⟩
  rw [integral_const_mul,hAndEq]
  unfold M
  congr 2
  ext i j
  change (∫ y in I.carrier, F i y * g j y) = G i j t
  rw [← hIntEq]
  congr 1
  funext y
  simp only [qj,g,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,mul_comm]


private theorem integral_withDensity_ofReal_eq {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {d : A → ℝ} (hd : Integrable d μ) (hn : 0 ≤ᵐ[μ] d) (f : A → ℝ) :
    (∫ y, f y ∂μ.withDensity (fun y => ENNReal.ofReal (d y))) = ∫ y, d y * f y ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hn.mono fun y hy => by simp only [ENNReal.toReal_ofReal hy,smul_eq_mul])

/-- The weak-start semigroup row is the literal normalized Newton density,
so unbounded polynomial tests can be integrated against that same law. -/
theorem NoncollidingSemigroup.transition_eq_newtonEntranceDensity_of_scalarInputs
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (h : ScalarStartDerivativeLocalL1 p)
    (hMoment : PolynomialDensityAgreement I C p) (hN : 0 < N)
    (hKM : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) {t : ℝ≥0} (ht : 0 < t) :
    ∃ F : Fin N → ℝ → ℝ,
      (∀ i, ContinuousOn (F i) I.carrier ∧ ∀ y ∈ I.carrier, Tendsto
        (fun z => newtonDividedDifferenceDensity p.density t z i y)
          (𝓝[{z | strictChamber I z}] x) (𝓝 (F i y))) ∧
      Q.transition t x = (chamberLebesgue I N).withDensity
        (fun y => ENNReal.ofReal (newtonEntranceDensity C t F y)) ∧
      Integrable (newtonEntranceDensity C t F) (chamberLebesgue I N) ∧
        0 ≤ᵐ[chamberLebesgue I N] newtonEntranceDensity C t F := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨F,hF,hI,hPos,_,hProb,hL1⟩ := h.exists_probability_newtonEntranceDensity hMoment ht' hN (hKM t ht') x hx
  refine ⟨F,hF,?_,hI,hPos⟩
  let ν := (chamberLebesgue I N).withDensity (fun y => ENNReal.ofReal (newtonEntranceDensity C t F y))
  let : IsProbabilityMeasure ν := hProb
  let : IsProbabilityMeasure (Q.transition t x) := Q.probability t x hx
  let l := 𝓝[{z | strictChamber I z}] x
  let : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_strictChamber x hx)
  apply Measure.ext
  intro U hU
  let f := U.indicator (fun _ : Fin N → ℝ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hU
  have hBound (y : Fin N → ℝ) : ‖f y‖ ≤ 1 := by by_cases hy : y ∈ U <;> simp [f,hy]
  have hQLim := Q.entranceLimit_boundedBorel t ht x hx f hf 1 hBound
  have hRho : ∀ᶠ z in l, Integrable (doobDensity C p.density t z) (chamberLebesgue I N) ∧
      0 ≤ᵐ[chamberLebesgue I N] doobDensity C p.density t z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine ⟨(doobDensity_normalization_of_polynomialDensityAgreement I C p t ht' z hz hMoment).1,?_⟩
    filter_upwards [hKM t ht' z hz,
      ae_restrict_mem (μ := Measure.pi fun _ : Fin N => volume) (measurableSet_strictChamber I N)] with y hy hyI
    exact mul_nonneg
      (div_nonneg (mul_nonneg (Real.exp_pos _).le (vandermonde_pos_of_strictMono hyI.2).le)
        (vandermonde_pos_of_strictMono hz.2).le) hy
  have hD := tendsto_integral_withDensity_ofReal_of_L1 hI hPos hRho hL1 f hf zero_le_one hBound
  have hEq : (fun z => ∫ y, f y ∂(chamberLebesgue I N).withDensity
      (fun y => ENNReal.ofReal (doobDensity C p.density t z y))) =ᶠ[l]
        fun z => ∫ y, f y ∂Q.transition t z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Q.strictStartDensity t ht z hz]
  have he := tendsto_nhds_unique hQLim (hD.congr' hEq)
  simp only [f,integral_indicator_const (1 : ℝ) hU,smul_eq_mul,mul_one,Measure.real] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

/-- Product polynomial moments of the actual weak-start law are continuous
at time zero, with the deterministic initial product as their limit. -/
theorem NoncollidingSemigroup.timeContinuous_productPolynomialMoment
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (h : ScalarStartDerivativeLocalL1 p)
    (hMoment : PolynomialDensityAgreement I C p) (hN : 0 < N)
    (hKM : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) (q : Polynomial ℝ) :
    ∃ M : ℝ → ℝ, Continuous M ∧ M 0 = ∏ j : Fin N, q.eval (x j) ∧
      ∀ t : ℝ≥0, Integrable (fun y => ∏ j : Fin N, q.eval (y j)) (Q.transition t x) ∧
        (∫ y, (∏ j : Fin N, q.eval (y j)) ∂Q.transition t x) = M t := by
  obtain ⟨M,hM,hM0,hMomentF⟩ := exists_timeContinuous_newtonEntrance_productMoment h hMoment x hx q
  refine ⟨M,hM,hM0,fun t => ?_⟩
  by_cases ht : 0 < t
  · obtain ⟨F,hF,hLaw,hI,hPos⟩ := Q.transition_eq_newtonEntranceDensity_of_scalarInputs h hMoment hN hKM x hx ht
    obtain ⟨hWeighted,hValue⟩ := hMomentF t (by exact_mod_cast ht) F (fun i => (hF i).2)
    let d := newtonEntranceDensity C t F
    let f (y : Fin N → ℝ) := ∏ j : Fin N, q.eval (y j)
    have hsmul : Integrable (fun y => (ENNReal.ofReal (d y)).toReal • f y) (chamberLebesgue I N) := by
      apply hWeighted.congr
      filter_upwards [hPos] with y hy
      change f y * d y = (ENNReal.ofReal (d y)).toReal * f y
      rw [ENNReal.toReal_ofReal hy,mul_comm]
    rw [hLaw]
    refine ⟨(integrable_withDensity_iff_integrable_smul₀' hI.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr hsmul,?_⟩
    rw [integral_withDensity_ofReal_eq hI hPos]
    simpa only [mul_comm] using hValue
  · have ht0 : t = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt ht)
    subst t
    rw [Q.zero x hx]
    refine ⟨integrable_dirac (by simp),?_⟩
    simpa only [integral_dirac,NNReal.coe_zero] using hM0.symm


/-- The characteristic-polynomial evaluation and its square are product
polynomial observables, so their mixed-start second-moment error tends to zero. -/
theorem NoncollidingSemigroup.rootEvaluation_secondMoment_zero
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (h : ScalarStartDerivativeLocalL1 p)
    (hMoment : PolynomialDensityAgreement I C p) (hN : 0 < N)
    (hKM : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) (r : ℝ) :
    (∀ t : ℝ≥0, Integrable (fun y =>
      ((particleRootPolynomial y).eval r - (particleRootPolynomial x).eval r)^2) (Q.transition t x)) ∧
      Tendsto (fun t : ℝ≥0 => ∫ y,
        ((particleRootPolynomial y).eval r - (particleRootPolynomial x).eval r)^2 ∂Q.transition t x)
        (𝓝 0) (𝓝 0) := by
  classical
  let q : Polynomial ℝ := Polynomial.C r - X
  let f (y : Fin N → ℝ) := (particleRootPolynomial y).eval r
  let c := f x
  have hf (y : Fin N → ℝ) : f y = ∏ j : Fin N, q.eval (y j) := by
    simp only [f,particleRootPolynomial,eval_prod,eval_sub,eval_X,eval_C,q]
  have hf2 (y : Fin N → ℝ) : (f y)^2 = ∏ j : Fin N, (q^2).eval (y j) := by
    simp only [hf,eval_pow,Finset.prod_pow]
  obtain ⟨M₁,hM₁,hM₁0,h₁⟩ := Q.timeContinuous_productPolynomialMoment h hMoment hN hKM x hx q
  obtain ⟨M₂,hM₂,hM₂0,h₂⟩ := Q.timeContinuous_productPolynomialMoment h hMoment hN hKM x hx (q^2)
  have hI₁ (t : ℝ≥0) : Integrable f (Q.transition t x) := by simpa only [← hf] using (h₁ t).1
  have hI₂ (t : ℝ≥0) : Integrable (fun y => (f y)^2) (Q.transition t x) := by
    simpa only [← hf2] using (h₂ t).1
  have hV₁ (t : ℝ≥0) : (∫ y, f y ∂Q.transition t x) = M₁ t := by
    simpa only [← hf] using (h₁ t).2
  have hV₂ (t : ℝ≥0) : (∫ y, (f y)^2 ∂Q.transition t x) = M₂ t := by
    simpa only [← hf2] using (h₂ t).2
  have hZero₁ : M₁ 0 = c := hM₁0.trans (hf x).symm
  have hZero₂ : M₂ 0 = c^2 := hM₂0.trans (hf2 x).symm
  have hExpand (y : Fin N → ℝ) : (f y - c)^2 = (f y)^2 - (2*c)*f y + c^2 := by ring
  have hInt (t : ℝ≥0) : Integrable (fun y => (f y-c)^2) (Q.transition t x) := by
    let : IsProbabilityMeasure (Q.transition t x) := Q.probability t x hx
    simp_rw [hExpand]
    exact ((hI₂ t).sub ((hI₁ t).const_mul (2*c))).add (integrable_const _)
  have hValue (t : ℝ≥0) : (∫ y, (f y-c)^2 ∂Q.transition t x) =
      M₂ t - (2*c)*M₁ t + c^2 := by
    let : IsProbabilityMeasure (Q.transition t x) := Q.probability t x hx
    simp_rw [hExpand]
    rw [integral_add (f := fun y => (f y)^2 - (2*c)*f y) (g := fun _ => c^2)
      ((hI₂ t).sub ((hI₁ t).const_mul (2*c))) (integrable_const _),
      integral_sub (f := fun y => (f y)^2) (g := fun y => (2*c)*f y)
      (hI₂ t) ((hI₁ t).const_mul (2*c)),integral_const_mul,hV₁,hV₂]
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  refine ⟨hInt,?_⟩
  change Tendsto (fun t : ℝ≥0 => ∫ y, (f y-c)^2 ∂Q.transition t x) _ _
  simp_rw [hValue]
  have H : Tendsto (fun t : ℝ≥0 => M₂ t - (2*c)*M₁ t + c^2) (𝓝 0)
      (𝓝 (M₂ 0 - (2*c)*M₁ 0 + c^2)) :=
    (((hM₂.comp NNReal.continuous_coe).sub
      ((hM₁.comp NNReal.continuous_coe).const_mul (2*c))).add continuous_const).continuousAt.tendsto
  have hZero : M₂ 0 - (2*c)*M₁ 0 + c^2 = 0 := by rw [hZero₁,hZero₂]; ring
  simpa only [hZero] using H

/-- The probability measure associated to a weak-start transition law. -/
def NoncollidingSemigroup.transitionProbability
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (t : ℝ≥0) (x : Fin N → ℝ)
    (hx : Direction.up.chamber I x) : ProbabilityMeasure (Fin N → ℝ) :=
  ⟨Q.transition t x,Q.probability t x hx⟩

/-- The actual mixed-collision entrance law starts continuously from its
ordered initial row in the weak topology of probability measures. This is a
transition-law statement; it does not assert a path or SDE realization. -/
theorem NoncollidingSemigroup.tendsto_zero_probability
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (h : ScalarStartDerivativeLocalL1 p)
    (hMoment : PolynomialDensityAgreement I C p) (hN : 0 < N)
    (hKM : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) :
    Tendsto (fun t : ℝ≥0 => Q.transitionProbability t x hx)
      (𝓝 0) (𝓝 (diracProba x)) := by
  let ν (t : ℝ≥0) : ProbabilityMeasure (Fin N → ℝ) := Q.transitionProbability t x hx
  let nodes (i : Fin (N+1)) : ℝ := i.val
  have hNodes : Function.Injective nodes := by
    intro i j he
    apply Fin.val_injective
    change (i.val : ℝ) = (j.val : ℝ) at he
    exact_mod_cast he
  apply tendsto_orderedParticle_of_rootEvaluation_secondMoments ν x hx.2 nodes hNodes
  · intro t
    by_cases ht : 0 < t
    · exact (Q.positiveTimeSupport t ht x hx).mono fun y hy => hy.2.monotone
    · have ht0 : t=0 := nonpos_iff_eq_zero.mp (le_of_not_gt ht)
      subst t
      change ∀ᵐ y ∂Q.transition 0 x, Monotone y
      rw [Q.zero x hx,ae_dirac_iff isClosed_monotone.measurableSet]
      exact hx.2
  · intro t k
    exact (Q.rootEvaluation_secondMoment_zero h hMoment hN hKM x hx (nodes k)).1 t
  · intro k
    exact (Q.rootEvaluation_secondMoment_zero h hMoment hN hKM x hx (nodes k)).2

end
end ExactSolIPS
