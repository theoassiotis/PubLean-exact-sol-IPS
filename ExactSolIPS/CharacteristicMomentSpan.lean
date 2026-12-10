module

public import ExactSolIPS.MixedEntranceMoments
public import Mathlib.RingTheory.Polynomial.Vieta

   
                                             

                                                                        
                                                                           
                                                                         
                                                                         
                                                                             
                                                                  

                                                                             
                                                                            
                                                                         
                                                                            
                                                                          
                                                                       
  

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped BigOperators ContDiff NNReal Topology
namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem det_vandermonde_snoc {N : ℕ} (x : Fin N → ℝ) (s : ℝ) :
    (Matrix.vandermonde (Fin.snoc x s)).det =
      (Matrix.vandermonde x).det * ∏ i : Fin N, (s-x i) := by
  classical
  have hIoi {n : ℕ} (i : Fin n) : Finset.Ioi i = Finset.univ.filter (fun j => i<j) := by ext j; simp
  simp_rw [Matrix.det_vandermonde,hIoi,Finset.prod_filter]
  rw [Fin.prod_univ_castSucc]
  simp_rw [Fin.prod_univ_castSucc]
  have hLast (j : Fin (N+1)) : ¬ Fin.last N < j := not_lt.mpr j.le_last
  simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.castSucc_lt_castSucc_iff,
    Fin.castSucc_lt_last,hLast,↓reduceIte,Finset.prod_const_one,mul_one]
  rw [Finset.prod_mul_distrib]

/-- Any family of N scalar polynomials of degree at most N gives an alternant
whose Vandermonde quotient is linear in the N+1 monic root coefficients. -/
theorem det_polynomialRows_div_vandermonde_rootCoefficients
    {N : ℕ} (p : Fin N → Polynomial ℝ) (hp : ∀ i, (p i).natDegree ≤ N)
    (x : Fin N → ℝ) (hx : Function.Injective x) :
    (Matrix.of (fun i j : Fin N => (p i).eval (x j))).det / vandermonde x =
      (Matrix.of (fun i j : Fin (N+1) =>
        (Fin.snoc (α := fun _ => Polynomial ℝ) p (particleRootPolynomial x) i).coeff j.val)).det := by
  classical
  let s := 1 + ∑ j : Fin N, |x j|
  have hs (i : Fin N) : x i < s := by
    have H : |x i| ≤ ∑ j : Fin N, |x j| := Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
    exact lt_of_le_of_lt (le_abs_self _) (by dsimp [s]; linarith)
  have hPs : (particleRootPolynomial x).eval s ≠ 0 := by
    simp only [particleRootPolynomial,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (sub_pos.mpr (hs i)).ne')
  let z : Fin (N+1) → ℝ := Fin.snoc x s
  let q : Fin (N+1) → Polynomial ℝ := Fin.snoc p (particleRootPolynomial x)
  let A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ := Matrix.of fun i j => (q i).coeff j.val
  let V := (Matrix.vandermonde z).transpose
  let E : Matrix (Fin (N+1)) (Fin (N+1)) ℝ := Matrix.of fun i j => (q i).eval (z j)
  have hq (i : Fin (N+1)) : (q i).natDegree < N+1 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [q,Fin.snoc_last,natDegree_particleRootPolynomial] using Nat.lt_succ_self N
    · simpa only [q,Fin.snoc_castSucc] using Nat.lt_succ_of_le (hp j)
  have hEV : E = A * V := by
    ext i j
    change (q i).eval (z j) = ∑ k : Fin (N+1), (q i).coeff k.val * z j ^ k.val
    rw [Fin.sum_univ_eq_sum_range (fun k => (q i).coeff k * z j ^ k)]
    exact Polynomial.eval_eq_sum_range' (hq i) (z j)
  have hE : E.det = (Matrix.of (fun i j : Fin N => (p i).eval (x j))).det *
      (particleRootPolynomial x).eval s := by
    rw [Matrix.det_succ_row E (Fin.last N),Fin.sum_univ_castSucc]
    have hMinor : E.submatrix (Fin.last N).succAbove (Fin.last N).succAbove =
        Matrix.of (fun i j : Fin N => (p i).eval (x j)) := by
      ext i j
      simp only [Matrix.submatrix_apply,Fin.succAbove_last,E,q,z,Matrix.of_apply,
        Fin.snoc_castSucc,Fin.snoc_castSucc]
    have hRoot (j : Fin N) : E (Fin.last N) j.castSucc = 0 := by
      simp only [E,q,z,Matrix.of_apply,Fin.snoc_last,Fin.snoc_castSucc]
      simp only [particleRootPolynomial,eval_prod,eval_sub,eval_X,eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
    have hLast : E (Fin.last N) (Fin.last N) = (particleRootPolynomial x).eval s := by
      simp only [E,q,z,Matrix.of_apply,Fin.snoc_last]
    simp only [hRoot,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,hLast,hMinor,Fin.val_last,
      show (-1 : ℝ) ^ (N+N) = 1 by rw [← two_mul,pow_mul]; simp,one_mul]
    ring
  have hV : V.det = vandermonde x * (particleRootPolynomial x).eval s := by
    change (Matrix.vandermonde (Fin.snoc x s)).transpose.det = _
    rw [Matrix.det_transpose,det_vandermonde_snoc]
    simp only [particleRootPolynomial,eval_prod,eval_sub,eval_X,eval_C]
    congr 1
    rw [Matrix.det_vandermonde]
    unfold vandermonde
    congr 1
    ext i
    congr 1
    ext j
    simp
  have H := congrArg Matrix.det hEV
  rw [Matrix.det_mul,hE,hV] at H
  have hFact : (Matrix.of (fun i j : Fin N => (p i).eval (x j))).det = A.det * vandermonde x :=
    (mul_left_inj' hPs).mp (by simpa only [mul_assoc] using H)
  have hVx : vandermonde x ≠ 0 := by
    have hv : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx
    convert hv using 1
    rw [Matrix.det_vandermonde]
    unfold vandermonde
    congr 1
    ext i
    congr 1
    ext j
    simp
  rw [hFact,mul_div_cancel_right₀ _ hVx]

/-- The cofactor coefficients for the finite characteristic-polynomial span. -/
def characteristicAlternantCoefficient {N : ℕ} (p : Fin N → Polynomial ℝ)
    (k : Fin (N+1)) : ℝ :=
  (-1)^(N+k.val) * (Matrix.of (fun i j : Fin N => (p i).coeff (k.succAbove j).val)).det

/-- The scalar-polynomial evaluation alternant is a linear combination of
the signed elementary symmetric coordinates of the initial row. -/
theorem det_polynomialRows_div_vandermonde_eq_rootCoefficient_sum
    {N : ℕ} (p : Fin N → Polynomial ℝ) (hp : ∀ i, (p i).natDegree ≤ N)
    (x : Fin N → ℝ) (hx : Function.Injective x) :
    (Matrix.of (fun i j : Fin N => (p i).eval (x j))).det / vandermonde x =
      ∑ k : Fin (N+1), characteristicAlternantCoefficient p k * particleRootCoordinates x k := by
  classical
  rw [det_polynomialRows_div_vandermonde_rootCoefficients p hp x hx,
    Matrix.det_succ_row _ (Fin.last N)]
  apply Finset.sum_congr rfl
  intro k _
  have hMinor : (Matrix.of (fun i j : Fin (N+1) =>
      (Fin.snoc (α := fun _ => Polynomial ℝ) p (particleRootPolynomial x) i).coeff j.val)).submatrix
        (Fin.last N).succAbove k.succAbove =
      Matrix.of (fun i j : Fin N => (p i).coeff (k.succAbove j).val) := by
    ext i j
    simp only [Matrix.submatrix_apply,Matrix.of_apply,Fin.succAbove_last,Fin.snoc_castSucc]
  rw [hMinor]
  simp only [Fin.val_last,Matrix.of_apply,Fin.snoc_last,characteristicAlternantCoefficient,particleRootCoordinates]
  ring

/-- Continuous coefficient rows give continuous characteristic-span
coefficients; only N+1 scalar coefficients are needed. -/
theorem continuous_characteristicAlternantCoefficient {N : ℕ}
    (p : ℝ → Fin N → Polynomial ℝ)
    (h : ∀ i d, Continuous (fun t => (p t i).coeff d)) (k : Fin (N+1)) :
    Continuous (fun t => characteristicAlternantCoefficient (p t) k) := by
  unfold characteristicAlternantCoefficient
  apply continuous_const.mul
  apply continuous_id.matrix_det.comp
  exact continuous_pi fun i => continuous_pi fun j => h i (k.succAbove j).val


/-- The monic particle coefficients are signed elementary symmetric functions. -/
theorem particleRootCoordinates_eq_signed_esymm {N : ℕ} (x : Fin N → ℝ) (k : Fin (N+1)) :
    particleRootCoordinates x k = (-1)^(N-k.val) * (List.ofFn x : Multiset ℝ).esymm (N-k.val) := by
  have hCard : (particleRootPolynomial x).roots.card = (particleRootPolynomial x).natDegree := by
    simp only [roots_particleRootPolynomial,natDegree_particleRootPolynomial,Multiset.coe_card,List.length_ofFn]
  have H := Polynomial.coeff_eq_esymm_roots_of_card hCard (k := k.val) (by simpa using Nat.le_of_lt_succ k.isLt)
  simpa only [particleRootCoordinates,natDegree_particleRootPolynomial,roots_particleRootPolynomial,
    (monic_particleRootPolynomial x).leadingCoeff,one_mul] using H

/-- A common degree bound gives a real polynomial representative of the scalar
flow, with every coefficient continuous in real time. -/
theorem exists_continuous_realPolynomialFlow_representative (C : Coefficients)
    (q : Polynomial ℝ) (n : ℕ) (hq : q.natDegree ≤ n) :
    ∃ P : ℝ → Polynomial ℝ, (∀ t, (P t).natDegree ≤ n) ∧
      (∀ d, Continuous (fun t => (P t).coeff d)) ∧
      ∀ t, (P t).eval = realPolynomialFlow C t q := by
  classical
  let f := q.map (algebraMap ℝ ℂ)
  let A := polynomialGeneratorEndomorphism C n
  let a (t : ℝ) := (NormedSpace.exp ((t : ℂ) • A)) (polynomialCoordinates n f)
  let P (t : ℝ) := ∑ k : Fin (n+1), monomial k.val ((a t k).re)
  have ha : Continuous a := by
    apply Continuous.clm_apply
    · have hExp : Continuous (NormedSpace.exp :
          ((Fin (n+1) → ℂ) →L[ℂ] (Fin (n+1) → ℂ)) → _ ) := by
        rw [← continuousOn_univ, ← Metric.eball_top_eq_univ
          (0 : (Fin (n+1) → ℂ) →L[ℂ] (Fin (n+1) → ℂ)),
          ← NormedSpace.expSeries_radius_eq_top ℂ
            ((Fin (n+1) → ℂ) →L[ℂ] (Fin (n+1) → ℂ))]
        exact NormedSpace.continuousOn_exp (𝕂 := ℂ)
      exact hExp.comp (Complex.continuous_ofReal.smul continuous_const)
    · exact continuous_const
  refine ⟨P,fun t => ?_,fun d => ?_,fun t => ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro k _
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ k.isLt)
  · change Continuous (fun t => (∑ k : Fin (n+1), monomial k.val ((a t k).re)).coeff d)
    simp_rw [Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
    apply continuous_finsetSum
    intro k _
    split_ifs
    · exact Complex.continuous_re.comp ((continuous_apply k).comp ha)
    · exact continuous_const
  · funext x
    have hf : f.natDegree ≤ n := by simpa only [f,Polynomial.natDegree_map] using hq
    unfold realPolynomialFlow
    rw [polynomialFlow_eq_exp C (t : ℂ) n f hf]
    simp only [P,Polynomial.eval_finsetSum,Polynomial.eval_monomial,
      polynomialReconstruction,LinearMap.coe_mk,AddHom.coe_mk,Complex.re_sum,
      ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rfl


/-- Andréief evaluates strict-start product polynomial moments of the actual
Doob law by the determinant of the scalar polynomial flow. -/
theorem NoncollidingSemigroup.strict_productPolynomialMoment
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (hMoment : PolynomialDensityAgreement I C p)
    (hKM : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (x : Fin N → ℝ) (hx : strictChamber I x) (q : Polynomial ℝ)
    {t : ℝ≥0} (ht : 0 < t) :
    Integrable (fun y => ∏ j : Fin N, q.eval (y j)) (Q.transition t x) ∧
      (∫ y, (∏ j : Fin N, q.eval (y j)) ∂Q.transition t x) =
        Real.exp (-(t : ℝ) * vandermondeEigenvalue C N) *
          (Matrix.of (fun i j : Fin N => realPolynomialFlow C t (q*X^i.val) (x j))).det / vandermonde x := by
  classical
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  let f (i : Fin N) (y : ℝ) := p.density t (x i) y
  let g (j : Fin N) (y : ℝ) := q.eval y * y^j.val
  let a := Real.exp (-(t : ℝ) * vandermondeEigenvalue C N) / vandermonde x
  have hPair (i j : Fin N) : IntegrableOn (fun y => f i y * g j y) I.carrier volume ∧
      (∫ y in I.carrier, f i y * g j y) = realPolynomialFlow C t (q*X^j.val) (x i) := by
    have H := ((p.realPolynomialDensityMoment hMoment (q*X^j.val) ht').2 (x i) (hx.1 i))
    simpa only [f,g,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,mul_comm] using H
  have hAnd := integral_andreief_ordered_interval I f g (fun i j => (hPair i j).1)
  have hD : Integrable (doobDensity C p.density t x) (chamberLebesgue I N) := (doobDensity_normalization_of_polynomialDensityAgreement I C p t ht' x hx hMoment).1
  have hPos : 0 ≤ᵐ[chamberLebesgue I N] doobDensity C p.density t x := by
    filter_upwards [hKM t ht' x hx,
      ae_restrict_mem (μ := Measure.pi fun _ : Fin N => volume) (measurableSet_strictChamber I N)] with y hy hyI
    exact mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le
      (vandermonde_pos_of_strictMono hyI.2).le) (vandermonde_pos_of_strictMono hx.2).le) hy
  have hPoint (y : Fin N → ℝ) : (∏ j : Fin N, q.eval (y j)) * doobDensity C p.density t x y =
      a * andreiefIntegrand f g y := by
    have hG : Matrix.of (fun i j => g i (y j)) =
        Matrix.of (fun i j : Fin N => q.eval (y j) * (Matrix.vandermonde y).transpose i j) := rfl
    have hV : (Matrix.vandermonde y).det = vandermonde y := by
      rw [Matrix.det_vandermonde]
      unfold vandermonde
      congr 1
      ext i
      congr 1
      ext j
      simp
    unfold andreiefIntegrand
    rw [hG,Matrix.det_mul_row,Matrix.det_transpose,hV]
    unfold doobDensity a f
    ring_nf
    rfl
  have hWeighted : Integrable (fun y => (∏ j : Fin N, q.eval (y j)) * doobDensity C p.density t x y)
      (chamberLebesgue I N) := by simp_rw [hPoint]; exact hAnd.1.const_mul a
  have hInt : Integrable (fun y => (ENNReal.ofReal (doobDensity C p.density t x y)).toReal •
      (∏ j : Fin N, q.eval (y j))) (chamberLebesgue I N) := by
    apply hWeighted.congr
    filter_upwards [hPos] with y hy
    simp only [ENNReal.toReal_ofReal hy,smul_eq_mul,mul_comm]
  rw [Q.strictStartDensity t ht x hx]
  refine ⟨(integrable_withDensity_iff_integrable_smul₀' hD.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr hInt,?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul₀ hD.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun y => (ENNReal.ofReal (doobDensity C p.density t x y)).toReal •
      (∏ j : Fin N, q.eval (y j))) =ᵐ[chamberLebesgue I N]
      fun y => a * andreiefIntegrand f g y := by
    filter_upwards [hPos] with y hy
    simp only [ENNReal.toReal_ofReal hy,smul_eq_mul]
    rw [mul_comm,hPoint]
  rw [integral_congr_ae he,integral_const_mul]
  have hAndEq : (∫ y, andreiefIntegrand f g y ∂chamberLebesgue I N) =
      (Matrix.of (fun i j => ∫ y in I.carrier, f i y * g j y)).det := hAnd.2
  rw [hAndEq]
  simp_rw [(hPair _ _).2]
  have hTranspose : (Matrix.of (fun i j : Fin N => realPolynomialFlow C t (q*X^j.val) (x i))) =
      (Matrix.of (fun i j : Fin N => realPolynomialFlow C t (q*X^i.val) (x j))).transpose := rfl
  rw [hTranspose,Matrix.det_transpose]
  unfold a
  ring


/-- The coefficient determinant for `(r-X)X^j` with a final polynomial row
is evaluation of that final polynomial at r. -/
theorem det_characteristicRows_coefficientMatrix {N : ℕ} (r : ℝ) (P : Polynomial ℝ)
    (hP : P.natDegree ≤ N) :
    (Matrix.of (fun i j : Fin (N+1) =>
      (Fin.snoc (α := fun _ => Polynomial ℝ) (fun k : Fin N => (Polynomial.C r-X)*X^k.val) P i).coeff j.val)).det = P.eval r := by
  classical
  let s (i : Fin N) : ℝ := r+(i.val:ℝ)+1
  have hs : Function.Injective s := by
    intro i j he
    apply Fin.val_injective
    have he' : (i.val : ℝ) = (j.val : ℝ) := by dsimp [s] at he; linarith
    exact_mod_cast he'
  let rows (i : Fin N) : Polynomial ℝ := (Polynomial.C r-X)*X^i.val
  let q : Fin (N+1) → Polynomial ℝ := Fin.snoc rows P
  let z : Fin (N+1) → ℝ := Fin.snoc s r
  let A : Matrix (Fin (N+1)) (Fin (N+1)) ℝ := Matrix.of fun i j => (q i).coeff j.val
  let E : Matrix (Fin (N+1)) (Fin (N+1)) ℝ := Matrix.of fun i j => (q i).eval (z j)
  have hRows (i : Fin N) : (rows i).natDegree ≤ N := by
    have hq : (Polynomial.C r-X).natDegree ≤ 1 := by
      have H := Polynomial.natDegree_sub_le (Polynomial.C r) (X : Polynomial ℝ)
      simpa only [Polynomial.natDegree_C,Polynomial.natDegree_X,show max (0 : ℕ) 1 = 1 by decide] using H
    have hPow : (X^i.val : Polynomial ℝ).natDegree ≤ i.val := by simp
    exact (Polynomial.natDegree_mul_le).trans ((Nat.add_le_add hq hPow).trans (by omega))
  have hq (i : Fin (N+1)) : (q i).natDegree < N+1 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [q,Fin.snoc_last] using Nat.lt_succ_of_le hP
    · simpa only [q,Fin.snoc_castSucc] using Nat.lt_succ_of_le (hRows j)
  have hEV : E = A * (Matrix.vandermonde z).transpose := by
    ext i j
    change (q i).eval (z j) = ∑ k : Fin (N+1), (q i).coeff k.val * z j ^ k.val
    rw [Fin.sum_univ_eq_sum_range (fun k => (q i).coeff k * z j ^ k)]
    exact Polynomial.eval_eq_sum_range' (hq i) (z j)
  let D := ∏ i : Fin N, (r-s i)
  have hD : D ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    dsimp [s]
    have hi : (0 : ℝ) ≤ i.val := by positivity
    linarith
  have hVs : (Matrix.vandermonde s).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hs
  have hE : E.det = P.eval r * (D * (Matrix.vandermonde s).det) := by
    rw [Matrix.det_succ_column E (Fin.last N),Fin.sum_univ_castSucc]
    have hRoot (i : Fin N) : E i.castSucc (Fin.last N) = 0 := by
      simp only [E,q,z,rows,Matrix.of_apply,Fin.snoc_castSucc,Fin.snoc_last,
        Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X,sub_self,zero_mul]
    have hLast : E (Fin.last N) (Fin.last N) = P.eval r := by
      simp only [E,q,z,Matrix.of_apply,Fin.snoc_last]
    have hMinor : E.submatrix (Fin.last N).succAbove (Fin.last N).succAbove =
        Matrix.of (fun i j : Fin N => (r-s j)*(Matrix.vandermonde s).transpose i j) := by
      ext i j
      simp only [Matrix.submatrix_apply,Fin.succAbove_last,E,q,z,Matrix.of_apply,
        Fin.snoc_castSucc,rows,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,
        Polynomial.eval_X,Polynomial.eval_pow,Matrix.transpose_apply,Matrix.vandermonde_apply]
    simp only [hRoot,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,hLast,hMinor,Fin.val_last,
      show (-1 : ℝ) ^ (N+N) = 1 by rw [← two_mul,pow_mul]; simp,one_mul]
    rw [Matrix.det_mul_row,Matrix.det_transpose]
  have H := congrArg Matrix.det hEV
  rw [Matrix.det_mul,Matrix.det_transpose,hE] at H
  have hV : (Matrix.vandermonde z).det = (Matrix.vandermonde s).det * D := det_vandermonde_snoc s r
  rw [hV] at H
  have hOut : A.det = P.eval r := by
    apply (mul_left_inj' (mul_ne_zero hVs hD)).mp
    calc
      A.det * ((Matrix.vandermonde s).det * D) = P.eval r * (D * (Matrix.vandermonde s).det) := H.symm
      _ = P.eval r * ((Matrix.vandermonde s).det * D) := by ring
  exact hOut

/-- The finite-span coefficients at time zero are the literal powers of r. -/
theorem characteristicAlternantCoefficient_initial {N : ℕ} (r : ℝ) (k : Fin (N+1)) :
    characteristicAlternantCoefficient (fun i : Fin N => (Polynomial.C r-X)*X^i.val) k = r^k.val := by
  classical
  let rows (i : Fin N) : Polynomial ℝ := (Polynomial.C r-X)*X^i.val
  let P : Polynomial ℝ := monomial k.val 1
  have hP : P.natDegree ≤ N := (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ k.isLt)
  have H := det_characteristicRows_coefficientMatrix r P hP
  rw [Matrix.det_succ_row _ (Fin.last N)] at H
  have hMinor (j : Fin (N+1)) : (Matrix.of (fun i d : Fin (N+1) =>
      (Fin.snoc (α := fun _ => Polynomial ℝ) rows P i).coeff d.val)).submatrix
        (Fin.last N).succAbove j.succAbove =
      Matrix.of (fun i d : Fin N => (rows i).coeff (j.succAbove d).val) := by
    ext i d
    simp only [Matrix.submatrix_apply,Matrix.of_apply,Fin.succAbove_last,Fin.snoc_castSucc]
  simp only [Fin.val_last,Matrix.of_apply,Fin.snoc_last] at H
  change (∑ j : Fin (N+1), (-1)^(N+j.val)*(P.coeff j.val)*
    ((Matrix.of (fun i d : Fin (N+1) => (Fin.snoc (α := fun _ => Polynomial ℝ) rows P i).coeff d.val)).submatrix
      (Fin.last N).succAbove j.succAbove).det) = P.eval r at H
  simp_rw [hMinor] at H
  have hSingle : (∑ j : Fin (N+1), (-1)^(N+j.val)*(P.coeff j.val)*
      (Matrix.of (fun i d : Fin N => (rows i).coeff (j.succAbove d).val)).det) =
      characteristicAlternantCoefficient rows k := by
    rw [Finset.sum_eq_single k]
    · simp only [P,Polynomial.coeff_monomial,ite_true,mul_one,characteristicAlternantCoefficient]
    · intro j _ hj
      have hNe : k.val ≠ j.val := fun he => hj (Fin.val_injective he.symm)
      simp only [P,Polynomial.coeff_monomial,hNe,↓reduceIte,mul_zero,zero_mul]
    · simp
  rw [hSingle] at H
  simpa only [P,Polynomial.eval_monomial,one_mul] using H

/-- Strict-start characteristic-product expectations lie in one fixed finite
span of signed elementary symmetric coordinates. All time coefficients are
continuous and the time-zero observable is the literal initial product. -/
theorem NoncollidingSemigroup.exists_continuous_characteristicMoment_span
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (hMoment : PolynomialDensityAgreement I C p)
    (hKM : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (r : ℝ) :
    ∃ b : ℝ → Fin (N+1) → ℝ,
      (∀ k, Continuous (fun t => b t k)) ∧
      (∀ k, b 0 k = r^k.val) ∧
      (∀ x : Fin N → ℝ, strictChamber I x →
        (∑ k : Fin (N+1), b 0 k * particleRootCoordinates x k) = ∏ j : Fin N, (r-x j)) ∧
      ∀ (t : ℝ≥0) (x : Fin N → ℝ), strictChamber I x →
        Integrable (fun y => ∏ j : Fin N, (r-y j)) (Q.transition t x) ∧
          (∫ y, (∏ j : Fin N, (r-y j)) ∂Q.transition t x) =
            ∑ k : Fin (N+1), b t k * particleRootCoordinates x k := by
  classical
  let q : Polynomial ℝ := Polynomial.C r-X
  let qj (i : Fin N) := q*X^i.val
  have hDeg (i : Fin N) : (qj i).natDegree ≤ N := by
    have hq : q.natDegree ≤ 1 := by
      have H := Polynomial.natDegree_sub_le (Polynomial.C r) (X : Polynomial ℝ)
      simpa only [q,Polynomial.natDegree_C,Polynomial.natDegree_X,show max (0 : ℕ) 1 = 1 by decide] using H
    apply (Polynomial.natDegree_mul_le).trans
    have hPow : (X^i.val : Polynomial ℝ).natDegree ≤ i.val := by simp
    exact (Nat.add_le_add hq hPow).trans (by omega)
  have hRep (i : Fin N) := exists_continuous_realPolynomialFlow_representative C (qj i) N (hDeg i)
  choose P hPDeg hPCont hPEval using hRep
  let b (t : ℝ) (k : Fin (N+1)) := Real.exp (-t*vandermondeEigenvalue C N) *
    characteristicAlternantCoefficient (fun i => P i t) k
  have hb (k : Fin (N+1)) : Continuous (fun t => b t k) := by
    apply (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul
    exact continuous_characteristicAlternantCoefficient (fun t i => P i t) hPCont k
  have hSpan (t : ℝ) (x : Fin N → ℝ) (hx : Function.Injective x) :
      Real.exp (-t*vandermondeEigenvalue C N) *
        (Matrix.of (fun i j : Fin N => realPolynomialFlow C t (qj i) (x j))).det / vandermonde x =
      ∑ k : Fin (N+1), b t k * particleRootCoordinates x k := by
    have H := det_polynomialRows_div_vandermonde_eq_rootCoefficient_sum
      (fun i => P i t) (fun i => hPDeg i t) x hx
    have hRows : (Matrix.of (fun i j : Fin N => (P i t).eval (x j))) =
        Matrix.of (fun i j : Fin N => realPolynomialFlow C t (qj i) (x j)) := by
      ext i j
      exact congrFun (hPEval i t) (x j)
    rw [hRows] at H
    have H' := congrArg (fun u : ℝ => Real.exp (-t*vandermondeEigenvalue C N)*u) H
    simpa only [b,Finset.mul_sum,mul_div_assoc,mul_assoc] using H'
  have hP0 (i : Fin N) : P i 0 = qj i := by
    apply Polynomial.funext
    intro u
    rw [congrFun (hPEval i 0) u]
    simp only [realPolynomialFlow,Complex.ofReal_zero,polynomialFlow_zero_time,
      eval_map_real_complex,Complex.ofReal_re]
  have hb0 (k : Fin (N+1)) : b 0 k = r^k.val := by
    simp only [b,neg_zero,zero_mul,Real.exp_zero,one_mul,hP0]
    exact characteristicAlternantCoefficient_initial r k
  have hInitial (x : Fin N → ℝ) (hx : strictChamber I x) :
      (∑ k : Fin (N+1), b 0 k * particleRootCoordinates x k) = ∏ j : Fin N, (r-x j) := by
    rw [← hSpan 0 x hx.2.injective]
    have hFlow (i : Fin N) (u : ℝ) : realPolynomialFlow C 0 (qj i) u = (r-u)*u^i.val := by
      simp only [realPolynomialFlow,Complex.ofReal_zero,polynomialFlow_zero_time,
        eval_map_real_complex,Complex.ofReal_re,qj,q,Polynomial.eval_mul,Polynomial.eval_sub,
        Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
    simp_rw [hFlow]
    have hMat : Matrix.of (fun i j : Fin N => (r-x j)*(x j)^i.val) =
        Matrix.of (fun i j : Fin N => (r-x j)*(Matrix.vandermonde x).transpose i j) := rfl
    rw [hMat,Matrix.det_mul_row,Matrix.det_transpose]
    have hV : (Matrix.vandermonde x).det = vandermonde x := by
      rw [Matrix.det_vandermonde]
      unfold vandermonde
      congr 1
      ext i
      congr 1
      ext j
      simp
    rw [hV]
    simp only [neg_zero,zero_mul,Real.exp_zero,one_mul,
      mul_div_cancel_right₀ _ (vandermonde_pos_of_strictMono hx.2).ne']
  refine ⟨b,hb,hb0,hInitial,fun t x hx => ?_⟩
  by_cases ht : 0 < t
  · have H := Q.strict_productPolynomialMoment hMoment hKM x hx q ht
    refine ⟨?_,?_⟩
    · simpa only [q,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X] using H.1
    · have hValue := H.2.trans (hSpan t x hx.2.injective)
      simpa only [qj,q,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X] using hValue
  · have ht0 : t=0 := nonpos_iff_eq_zero.mp (le_of_not_gt ht)
    subst t
    rw [Q.zero x ⟨hx.1,hx.2.monotone⟩]
    refine ⟨integrable_dirac (by simp),?_⟩
    simpa only [integral_dirac,NNReal.coe_zero] using (hInitial x hx).symm


/-- At N+1 distinct test points, characteristic-product expectations form an
invertible finite family for every sufficiently small fixed time. -/
theorem NoncollidingSemigroup.exists_eventually_invertible_characteristicMoment_family
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (hMoment : PolynomialDensityAgreement I C p)
    (hKM : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (nodes : Fin (N+1) → ℝ) (hNodes : Function.Injective nodes) :
    ∃ A : ℝ → Matrix (Fin (N+1)) (Fin (N+1)) ℝ,
      Continuous A ∧ A 0 = Matrix.vandermonde nodes ∧
      (∀ᶠ t : ℝ in 𝓝 0, (A t).det ≠ 0) ∧
      ∀ (t : ℝ≥0) (x : Fin N → ℝ), strictChamber I x → ∀ a : Fin (N+1),
        Integrable (fun y => ∏ j : Fin N, (nodes a-y j)) (Q.transition t x) ∧
          (∫ y, (∏ j : Fin N, (nodes a-y j)) ∂Q.transition t x) =
            ∑ k : Fin (N+1), A t a k * particleRootCoordinates x k := by
  classical
  have hFamily (a : Fin (N+1)) := Q.exists_continuous_characteristicMoment_span hMoment hKM (nodes a)
  choose b hCont hZero hInitial hMomentValue using hFamily
  let A (t : ℝ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ := Matrix.of fun a k => b a t k
  have hA : Continuous A := continuous_pi fun a => continuous_pi fun k => hCont a k
  have hA0 : A 0 = Matrix.vandermonde nodes := by
    ext a k
    exact hZero a k
  refine ⟨A,hA,hA0,?_,fun t x hx a => hMomentValue a t x hx⟩
  have hDet : Continuous (fun t => (A t).det) := continuous_id.matrix_det.comp hA
  have hDet0 : (A 0).det ≠ 0 := by rw [hA0]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hNodes
  exact hDet.continuousAt.eventually_ne hDet0

end
end ExactSolIPS
