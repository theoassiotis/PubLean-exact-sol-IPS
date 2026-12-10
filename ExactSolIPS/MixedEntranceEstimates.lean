module

public import ExactSolIPS.ScalarDerivativeDomination
public import ExactSolIPS.NewtonEntranceKernel
public import ExactSolIPS.ReflectedArrayDensity


/-!
# Weak-start limits of the Vandermonde transition density

The source's Newton row formula (79) removes the initial Vandermonde in
(24). Compact-uniform weighted scalar derivative integrals give a common
Lebesgue majorant for those rows and the full transition determinant.
Dominated convergence therefore supplies normalized probability rows and
positive-time consistency at arbitrary weakly ordered interior starts.
The final extension satisfies the semigroup requirements in Theorem 1.9.
Identification with the repulsive path dynamics in (25) is a further step.
-/

@[expose] public section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped BigOperators ContDiff NNReal ProbabilityTheory Topology

namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem hasDerivAt_startDerivative {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) {t : ℝ} (ht : 0 < t) (m : ℕ)
    {x y : ℝ} (hx : x ∈ I.carrier) (hy : y ∈ I.carrier) :
    HasDerivAt (iteratedDeriv m (fun u => p.density t u y))
      (iteratedDeriv (m + 1) (fun u => p.density t u y) x) x := by
  let g := fun u : ℝ => p.density t u y
  have hSmooth : ContDiffOn ℝ ∞ g I.carrier :=
    (p.smooth t ht).comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun u hu => ⟨hu,hy⟩)
  have hm : (m : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)
  have hD := hSmooth.differentiableOn_iteratedDerivWithin hm I.isOpen_carrier.uniqueDiffOn x hx
  have he : iteratedDerivWithin m g I.carrier =ᶠ[𝓝 x] iteratedDeriv m g := by
    filter_upwards [I.isOpen_carrier.mem_nhds hx] with u hu
    exact iteratedDerivWithin_of_isOpen I.isOpen_carrier hu
  rw [iteratedDeriv_succ]
  exact ((hD.differentiableAt (I.isOpen_carrier.mem_nhds hx)).congr_of_eventuallyEq he.symm).hasDerivAt

private theorem real_weighted_startDerivative_integrable {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (h : ScalarStartDerivativeLocalL1 p)
    (q : Polynomial ℝ) {t : ℝ} (ht : 0 < t) (m : ℕ) {a b : ℝ} (hab : a ≤ b)
    (hJ : Icc a b ⊆ I.carrier) :
    ∃ B : ℝ, ∀ x ∈ Icc a b,
      IntegrableOn (fun y => q.eval y * iteratedDeriv m (fun u => p.density t u y) x) I.carrier volume ∧
        ∫ y in I.carrier, ‖q.eval y * iteratedDeriv m (fun u => p.density t u y) x‖ ≤ B := by
  let f := q.map (algebraMap ℝ ℂ)
  obtain ⟨B,hB⟩ := h f t ht m a b hab hJ
  refine ⟨B,fun x hx => ?_⟩
  have he (y : ℝ) : polynomialWeightedDensityDerivative p f t m x y =
      ((q.eval y * iteratedDeriv m (fun u => p.density t u y) x : ℝ) : ℂ) := by
    unfold polynomialWeightedDensityDerivative f
    change _ * (q.map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) y) = _
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, Complex.ofReal_mul]
    simp only [Complex.coe_algebraMap, mul_comm]
  obtain ⟨hi,hbound⟩ := hB x hx
  have hReal := hi.re
  change Integrable (fun y => (polynomialWeightedDensityDerivative p f t m x y).re)
    (volume.restrict I.carrier) at hReal
  simp_rw [he, Complex.ofReal_re] at hReal
  have hb := hbound
  simp_rw [he, Complex.norm_real] at hb
  exact ⟨hReal,hb⟩

/-- Compact-uniform scalar row moments give one integrable majorant for every
weighted starting derivative throughout the entire compact starting interval. -/
theorem ScalarStartDerivativeLocalL1.exists_weighted_startDerivative_majorant
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (h : ScalarStartDerivativeLocalL1 p) (q : Polynomial ℝ) {t : ℝ} (ht : 0 < t)
    (m : ℕ) {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ I.carrier) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound I.carrier volume ∧
      ∀ y ∈ I.carrier, ∀ x ∈ Icc a b,
        ‖q.eval y * iteratedDeriv m (fun u => p.density t u y) x‖ ≤ bound y := by
  obtain ⟨_,hRow⟩ := real_weighted_startDerivative_integrable p h q ht m hab hJ
  obtain ⟨_,hNext⟩ := real_weighted_startDerivative_integrable p h q ht (m+1) hab hJ
  have hJoint : ContinuousOn (fun z : ℝ × ℝ =>
      q.eval z.2 * iteratedDeriv (m+1) (fun u => p.density t u z.2) z.1) (Icc a b ×ˢ I.carrier) :=
    ((q.continuous.comp continuous_snd).continuousOn.mul
      (continuousOn_iteratedDeriv_first I.isOpen_carrier (p.smooth t ht) (m+1))).mono
        (prod_mono hJ Subset.rfl)
  exact exists_integrable_majorant_of_uniform_derivative_integrals I.measurableSet_carrier hJoint
    (fun x hx y hy => (hasDerivAt_startDerivative p ht m (hJ hx) hy).const_mul (q.eval y))
    (hRow a ⟨le_rfl,hab⟩).1 (fun x hx => (hNext x hx).1) (fun x hx => (hNext x hx).2)

/-- The common majorant for a derivative also dominates the source's divided
 differences, uniformly in all strictly ordered initial rows in the interval. -/
theorem ScalarStartDerivativeLocalL1.exists_weighted_newtonDensity_majorant
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (h : ScalarStartDerivativeLocalL1 p) (q : Polynomial ℝ) {t : ℝ} (ht : 0 < t)
    {N : ℕ} (i : Fin N) {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ I.carrier) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound I.carrier volume ∧
      ∀ y ∈ I.carrier, ∀ x : Fin N → ℝ, StrictMono x → (∀ j, x j ∈ Icc a b) →
        ‖q.eval y * newtonDividedDifferenceDensity p.density t x i y‖ ≤ bound y := by
  obtain ⟨bound,hInt,hBound⟩ := h.exists_weighted_startDerivative_majorant q ht i.val hab hJ
  refine ⟨fun y => bound y / (i.val.factorial : ℝ),hInt.div_const _,?_⟩
  intro y hy x hx hxJ
  let s := Finset.Iic i
  have hcard : s.card = i.val + 1 := Fin.card_Iic i
  let e := s.orderIsoOfFin hcard
  have hSmooth : ContDiffOn ℝ ∞ (fun u => p.density t u y) I.carrier :=
    (p.smooth t ht).comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun u hu => ⟨hu,hy⟩)
  obtain ⟨z,hz,hEq⟩ := newtonPrefixEvaluation_meanValue_full I.isOpen_carrier I.convex_carrier
    (fun u => p.density t u y) hSmooth (fun j => x (e j))
    (hx.comp ((Subtype.strictMono_coe (· ∈ s)).comp e.strictMono)) (fun j => hJ (hxJ (e j)))
  have hzJ : z ∈ Icc a b := ⟨(hxJ (e 0)).1.trans hz.1,hz.2.trans (hxJ (e (Fin.last i.val))).2⟩
  change ‖q.eval y * newtonPrefixEvaluation x i (fun u => p.density t u y)‖ ≤ _
  rw [newtonPrefixEvaluation_eq_finiteNodeDividedDifference,
    finiteNodeDividedDifference_eq_orderedEnumeration (Finset.Iic i) hcard, hEq]
  rw [← mul_div_assoc, norm_div, Real.norm_eq_abs (i.val.factorial : ℝ),
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (hBound y hy z hzJ) (Nat.cast_nonneg _)


private theorem exists_weak_start_interval {N : ℕ} {I : Interval} (hN : 0 < N)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) :
    ∃ a b : ℝ, Icc a b ⊆ I.carrier ∧ ∀ i, x i ∈ Ioo a b := by
  let i : Fin N := ⟨0,hN⟩
  let j : Fin N := ⟨N-1, by omega⟩
  obtain ⟨l,u,h0,hL⟩ := mem_nhds_iff_exists_Ioo_subset.mp (I.isOpen_carrier.mem_nhds (hx.1 i))
  obtain ⟨v,r,h1,hR⟩ := mem_nhds_iff_exists_Ioo_subset.mp (I.isOpen_carrier.mem_nhds (hx.1 j))
  let a := (l+x i)/2
  let b := (x j+r)/2
  have ha : a < x i := by dsimp [a]; linarith [h0.1]
  have hb : x j < b := by dsimp [b]; linarith [h1.2]
  have haI : a ∈ I.carrier := hL ⟨by dsimp [a]; linarith [h0.1],ha.trans h0.2⟩
  have hbI : b ∈ I.carrier := hR ⟨h1.1.trans hb,by dsimp [b]; linarith [h1.2]⟩
  refine ⟨a,b,I.convex_carrier.ordConnected.out haI hbI,fun k => ?_⟩
  have hlow : i ≤ k := by change 0 ≤ k.val; omega
  have hhigh : k ≤ j := by change k.val ≤ N-1; have := k.isLt; omega
  exact ⟨ha.trans_le (hx.2 hlow),(hx.2 hhigh).trans_lt hb⟩

private theorem continuousOn_newtonDensity_terminal {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) {t : ℝ} (ht : 0 < t) {N : ℕ}
    (x : Fin N → ℝ) (hx : ∀ j, x j ∈ I.carrier) (i : Fin N) :
    ContinuousOn (newtonDividedDifferenceDensity p.density t x i) I.carrier := by
  unfold newtonDividedDifferenceDensity newtonPrefixEvaluation
  apply continuousOn_finsetSum
  intro m _
  exact ((p.contDiffOn_density_right t ht (x m) (hx m)).continuousOn).div_const _

/-- Every weakly ordered initial row, with any collision pattern, has real
Newton rows whose polynomially weighted differences converge in L¹. -/
theorem ScalarStartDerivativeLocalL1.exists_weightedL1_confluentNewtonRow
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (h : ScalarStartDerivativeLocalL1 p) {t : ℝ} (ht : 0 < t) {N : ℕ}
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) (i : Fin N) :
    ∃ F : ℝ → ℝ, ContinuousOn F I.carrier ∧
      (∀ y ∈ I.carrier, Tendsto (fun z => newtonDividedDifferenceDensity p.density t z i y)
        (𝓝[{z | strictChamber I z}] x) (𝓝 (F y))) ∧
      ∀ q : Polynomial ℝ,
        IntegrableOn (fun y => q.eval y * F y) I.carrier volume ∧
        Tendsto (fun z => ∫ y in I.carrier,
          ‖q.eval y * (newtonDividedDifferenceDensity p.density t z i y - F y)‖)
          (𝓝[{z | strictChamber I z}] x) (𝓝 0) := by
  classical
  obtain ⟨F,hCont,hLim⟩ := p.exists_continuousOn_confluentNewtonDensity t ht x hx.1 i
  refine ⟨F,hCont,hLim,fun q => ?_⟩
  let l := 𝓝[{z | strictChamber I z}] x
  let μ := (volume : Measure ℝ).restrict I.carrier
  let : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_strictChamber x hx)
  obtain ⟨a,b,hJ,hxJ⟩ := exists_weak_start_interval (show 0 < N from Nat.zero_lt_of_lt i.isLt) x hx
  have hab : a ≤ b := ((hxJ i).1.trans (hxJ i).2).le
  obtain ⟨bound,hInt,hBound⟩ := h.exists_weighted_newtonDensity_majorant q ht i hab hJ
  have hStart : ∀ᶠ z in l, strictChamber I z ∧ ∀ j, z j ∈ Icc a b := by
    apply Filter.Eventually.and self_mem_nhdsWithin
    apply Filter.eventually_all.mpr
    intro j
    exact ((continuous_apply j).tendsto x |>.mono_left nhdsWithin_le_nhds)
      (Filter.mem_of_superset (Ioo_mem_nhds (hxJ j).1 (hxJ j).2) Ioo_subset_Icc_self)
  have hLimitBound (y : ℝ) (hy : y ∈ I.carrier) : ‖q.eval y * F y‖ ≤ bound y := by
    apply le_of_tendsto ((tendsto_const_nhds.mul (hLim y hy)).norm)
    exact hStart.mono (fun z hz => hBound y hy z hz.1.2 hz.2)
  have hMeas : AEStronglyMeasurable (fun y => q.eval y * F y) μ :=
    (q.continuous.continuousOn.mul hCont).aestronglyMeasurable I.measurableSet_carrier
  have hFI : Integrable (fun y => q.eval y * F y) μ :=
    hInt.mono' hMeas ((ae_restrict_mem I.measurableSet_carrier).mono hLimitBound)
  refine ⟨hFI,?_⟩
  have hMeasZ : ∀ᶠ z in l, AEStronglyMeasurable
      (fun y => ‖q.eval y * (newtonDividedDifferenceDensity p.density t z i y - F y)‖) μ := by
    filter_upwards [hStart] with z hz
    exact (q.continuous.continuousOn.mul
      ((continuousOn_newtonDensity_terminal p ht z hz.1.1 i).sub hCont)).norm.aestronglyMeasurable
        I.measurableSet_carrier
  have hD : ∀ᶠ z in l, ∀ᵐ y ∂μ,
      ‖‖q.eval y * (newtonDividedDifferenceDensity p.density t z i y - F y)‖‖ ≤ 2 * ‖bound y‖ := by
    filter_upwards [hStart] with z hz
    filter_upwards [ae_restrict_mem (μ := volume) I.measurableSet_carrier] with y hy
    rw [Real.norm_of_nonneg (norm_nonneg _),mul_sub]
    apply (norm_sub_le _ _).trans
    have h₁ := (hBound y hy z hz.1.2 hz.2).trans (le_abs_self (bound y))
    have h₂ := (hLimitBound y hy).trans (le_abs_self (bound y))
    simpa only [Real.norm_eq_abs, two_mul] using add_le_add h₁ h₂
  have hL : ∀ᵐ y ∂μ, Tendsto
      (fun z => ‖q.eval y * (newtonDividedDifferenceDensity p.density t z i y - F y)‖) l (𝓝 0) := by
    filter_upwards [ae_restrict_mem (μ := volume) I.measurableSet_carrier] with y hy
    simpa only [sub_self,mul_zero,norm_zero] using
      ((tendsto_const_nhds (x := q.eval y)).mul ((hLim y hy).sub_const (F y))).norm
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun y => 2 * ‖bound y‖) hMeasZ hD (hInt.norm.const_mul _) hL


private theorem norm_andreiefIntegrand_le_common {N : ℕ} (f g : Fin N → ℝ → ℝ)
    (y : Fin N → ℝ) (B : ℝ → ℝ)
    (hB : ∀ i j k, ‖f i (y k) * g j (y k)‖ ≤ B (y k)) :
    ‖andreiefIntegrand f g y‖ ≤ (N.factorial : ℝ)^2 * ∏ j, B (y j) := by
  unfold andreiefIntegrand
  rw [norm_mul]
  apply le_trans (mul_le_mul (norm_det_le_sum_permutation_products _)
    (norm_det_le_sum_permutation_products _) (norm_nonneg _)
    (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _))))
  rw [Finset.sum_mul_sum]
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), ∑ _τ : Equiv.Perm (Fin N), ∏ j, B (y j) := by
      apply Finset.sum_le_sum
      intro σ _
      apply Finset.sum_le_sum
      intro τ _
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod₀
      · intro j _; positivity
      · intro j _
        simpa only [Matrix.of_apply,← norm_mul] using hB (σ j) (τ j) j
    _ = _ := by simp [Fintype.card_perm,pow_two,mul_assoc]

/-- The real entrance density expressed by confluent Newton rows. -/
def newtonEntranceDensity {N : ℕ} (C : Coefficients) (t : ℝ)
    (F : Fin N → ℝ → ℝ) (y : Fin N → ℝ) : ℝ :=
  Real.exp (-t * vandermondeEigenvalue C N) * vandermonde y *
    (Matrix.of (fun i j => F i (y j))).det

/-- Removing the starting Vandermonde by divided differences is exact before
passing to any weak initial row. -/
theorem doobDensity_eq_newtonEntranceDensity {N : ℕ} (C : Coefficients)
    (p : ScalarDensity) (t : ℝ) (x y : Fin N → ℝ) :
    doobDensity C p t x y =
      newtonEntranceDensity C t (fun i => newtonDividedDifferenceDensity p t x i) y := by
  have hM : Matrix.of (fun i j => newtonDividedDifferenceDensity p t x i (y j)) =
      newtonDividedDifferenceRows x (Matrix.of (fun i j => p t (x i) (y j))) := by
    ext i j
    rw [newtonDividedDifferenceRows_apply]
    rfl
  unfold newtonEntranceDensity doobDensity
  rw [hM,det_newtonDividedDifferenceRows]
  change _ = Real.exp (-t * vandermondeEigenvalue C N) * vandermonde y *
    ((Matrix.det (fun i j => p t (x i) (y j))) / vandermonde x)
  ring

private theorem vandermonde_eq_monomialDet {N : ℕ} (y : Fin N → ℝ) :
    vandermonde y = (Matrix.of (fun i j : Fin N => y j ^ i.val)).det := by
  change _ = (Matrix.vandermonde y).transpose.det
  rw [Matrix.det_transpose, Matrix.det_vandermonde]
  unfold vandermonde
  congr 1
  ext i
  congr 1
  ext j
  simp

/-- All strict-start densities near a weak row have a single integrable
Lebesgue majorant, from the scalar derivative estimates. -/
theorem ScalarStartDerivativeLocalL1.exists_doobDensity_majorant
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (h : ScalarStartDerivativeLocalL1 p) {t : ℝ} (ht : 0 < t) {N : ℕ}
    (hN : 0 < N) (x : Fin N → ℝ) (hx : Direction.up.chamber I x) :
    ∃ bound : (Fin N → ℝ) → ℝ, Integrable bound (chamberLebesgue I N) ∧
      ∀ᶠ z in 𝓝[{z | strictChamber I z}] x,
        ∀ y, strictChamber I y → ‖doobDensity C p.density t z y‖ ≤ bound y := by
  classical
  obtain ⟨a,b,hJ,hxJ⟩ := exists_weak_start_interval hN x hx
  let i₀ : Fin N := ⟨0,hN⟩
  have hab : a ≤ b := ((hxJ i₀).1.trans (hxJ i₀).2).le
  have hRows (i j : Fin N) := h.exists_weighted_newtonDensity_majorant
    (Polynomial.X ^ j.val) ht i hab hJ
  choose B hInt hBound using hRows
  let W (y : ℝ) := ∑ i : Fin N, ∑ j : Fin N, ‖B i j y‖
  have hW : IntegrableOn W I.carrier volume :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hInt i j).norm))
  let bound (y : Fin N → ℝ) := Real.exp (-t * vandermondeEigenvalue C N) *
    (N.factorial : ℝ)^2 * ∏ j, W (y j)
  refine ⟨bound, ?_, ?_⟩
  · have hProd := (Integrable.fintype_prod (fun _ : Fin N => hW)).const_mul
      (Real.exp (-t * vandermondeEigenvalue C N) * (N.factorial : ℝ)^2)
    change Integrable bound ((Measure.pi fun _ : Fin N => volume).restrict {y | strictChamber I y})
    rw [← restricted_product_measure_strictChamber I N]
    exact hProd.restrict
  have hStart : ∀ᶠ z in 𝓝[{z | strictChamber I z}] x,
      strictChamber I z ∧ ∀ j, z j ∈ Icc a b := by
    apply Filter.Eventually.and self_mem_nhdsWithin
    apply Filter.eventually_all.mpr
    intro j
    exact ((continuous_apply j).tendsto x |>.mono_left nhdsWithin_le_nhds)
      (Filter.mem_of_superset (Ioo_mem_nhds (hxJ j).1 (hxJ j).2) Ioo_subset_Icc_self)
  filter_upwards [hStart] with z hz y hy
  rw [doobDensity_eq_newtonEntranceDensity]
  unfold newtonEntranceDensity
  rw [mul_assoc, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    (by dsimp [bound]; rw [mul_assoc])
  rw [vandermonde_eq_monomialDet, mul_comm]
  change ‖andreiefIntegrand (fun i => newtonDividedDifferenceDensity p.density t z i)
    (fun i y => y ^ i.val) y‖ ≤ _
  apply norm_andreiefIntegrand_le_common
  intro i j k
  have hb : ‖(y k)^j.val * newtonDividedDifferenceDensity p.density t z i (y k)‖ ≤ B i j (y k) := by
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using hBound i j (y k) (hy.1 k) z hz.1.2 hz.2
  have hs : ‖B i j (y k)‖ ≤ W (y k) := by
    apply (Finset.single_le_sum (fun r _ => norm_nonneg (B i r (y k))) (Finset.mem_univ j)).trans
    exact Finset.single_le_sum (fun r _ => Finset.sum_nonneg (fun s _ => norm_nonneg (B r s (y k))))
      (Finset.mem_univ i)
  simpa only [mul_comm] using hb.trans ((le_abs_self _).trans hs)


private theorem continuousOn_newtonEntranceDensity {I : Interval} {C : Coefficients} {N : ℕ}
    (t : ℝ) (F : Fin N → ℝ → ℝ) (hF : ∀ i, ContinuousOn (F i) I.carrier) :
    ContinuousOn (newtonEntranceDensity C t F) {y | strictChamber I y} := by
  apply ContinuousOn.mul
  · exact (continuous_const.mul (continuous_vandermonde N)).continuousOn
  apply continuous_id.matrix_det.comp_continuousOn
  exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
    (hF i).comp (continuous_apply j).continuousOn (fun y hy => hy.1 j)

private theorem tendsto_newtonEntranceDensity {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} {N : ℕ} {t : ℝ} {x : Fin N → ℝ}
    {F : Fin N → ℝ → ℝ}
    (hF : ∀ i y, y ∈ I.carrier → Tendsto
      (fun z => newtonDividedDifferenceDensity p.density t z i y)
      (𝓝[{z | strictChamber I z}] x) (𝓝 (F i y)))
    (y : Fin N → ℝ) (hy : strictChamber I y) :
    Tendsto (fun z => doobDensity C p.density t z y)
      (𝓝[{z | strictChamber I z}] x) (𝓝 (newtonEntranceDensity C t F y)) := by
  simp_rw [doobDensity_eq_newtonEntranceDensity]
  unfold newtonEntranceDensity
  apply tendsto_const_nhds.mul
  apply continuous_id.matrix_det.continuousAt.tendsto.comp
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hF i (y j) (hy.1 j)

set_option maxHeartbeats 1000000 in
/-- The strict Doob densities have an integrable probability-density limit at
all weakly ordered starts, including arbitrary partial collisions. -/
theorem ScalarStartDerivativeLocalL1.exists_probability_newtonEntranceDensity
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (h : ScalarStartDerivativeLocalL1 p) (hMoment : PolynomialDensityAgreement I C p)
    {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 0 < N)
    (hKM : ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) :
    ∃ F : Fin N → ℝ → ℝ,
      (∀ i, ContinuousOn (F i) I.carrier ∧ ∀ y ∈ I.carrier,
        Tendsto (fun z => newtonDividedDifferenceDensity p.density t z i y)
          (𝓝[{z | strictChamber I z}] x) (𝓝 (F i y))) ∧
      let d := newtonEntranceDensity C t F
      Integrable d (chamberLebesgue I N) ∧ (0 ≤ᵐ[chamberLebesgue I N] d) ∧
        (∫ y, d y ∂chamberLebesgue I N) = 1 ∧
        IsProbabilityMeasure ((chamberLebesgue I N).withDensity (fun y => ENNReal.ofReal (d y))) ∧
        Tendsto (fun z => ∫ y, ‖doobDensity C p.density t z y - d y‖ ∂chamberLebesgue I N)
          (𝓝[{z | strictChamber I z}] x) (𝓝 0) := by
  classical
  have hRows (i : Fin N) := p.exists_continuousOn_confluentNewtonDensity t ht x hx.1 i
  choose F hCont hLim using hRows
  refine ⟨F,fun i => ⟨hCont i,hLim i⟩,?_⟩
  let l := 𝓝[{z | strictChamber I z}] x
  let ν := chamberLebesgue I N
  let d := newtonEntranceDensity C t F
  let : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_strictChamber x hx)
  obtain ⟨bound,hInt,hBound⟩ := h.exists_doobDensity_majorant ht hN x hx
  have hAE : ∀ᵐ y ∂ν, strictChamber I y :=
    ae_restrict_mem (μ := Measure.pi fun _ : Fin N => volume) (measurableSet_strictChamber I N)
  have hPoint (y : Fin N → ℝ) (hy : strictChamber I y) :
      Tendsto (fun z => doobDensity C p.density t z y) l (𝓝 (d y)) :=
    tendsto_newtonEntranceDensity hLim y hy
  have hDL (y : Fin N → ℝ) (hy : strictChamber I y) : ‖d y‖ ≤ bound y :=
    le_of_tendsto (hPoint y hy).norm (hBound.mono fun z hz => hz y hy)
  have hMeas : AEStronglyMeasurable d ν :=
    (continuousOn_newtonEntranceDensity t F hCont).aestronglyMeasurable (measurableSet_strictChamber I N)
  have hdInt : Integrable d ν := hInt.mono' hMeas (hAE.mono hDL)
  have hM : ∀ᶠ z in l, AEStronglyMeasurable (doobDensity C p.density t z) ν := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (continuousOn_doobDensity_end p t ht z hz.1).aestronglyMeasurable
      (measurableSet_strictChamber I N)
  have hD : ∀ᶠ z in l, ∀ᵐ y ∂ν, ‖doobDensity C p.density t z y‖ ≤ bound y :=
    hBound.mono fun z hz => hAE.mono fun y hy => hz y hy
  have hT : Tendsto (fun z => ∫ y, doobDensity C p.density t z y ∂ν) l (𝓝 (∫ y, d y ∂ν)) :=
    tendsto_integral_filter_of_dominated_convergence bound hM hD hInt (hAE.mono hPoint)
  have hMass : (∫ y, d y ∂ν) = 1 := by
    have he : (fun z => ∫ y, doobDensity C p.density t z y ∂ν) =ᶠ[l] fun _ => (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (doobDensity_normalization_of_polynomialDensityAgreement I C p t ht z hz hMoment).2
    exact tendsto_nhds_unique hT (tendsto_const_nhds.congr' he.symm)
  have hPosStrict (z : Fin N → ℝ) (hz : strictChamber I z) :
      0 ≤ᵐ[ν] doobDensity C p.density t z := by
    filter_upwards [hKM z hz,hAE] with y hy hyI
    exact mul_nonneg
      (div_nonneg (mul_nonneg (Real.exp_pos _).le (vandermonde_pos_of_strictMono hyI.2).le)
        (vandermonde_pos_of_strictMono hz.2).le) hy
  obtain ⟨u,hu⟩ := Filter.exists_seq_tendsto l
  have hUS : ∀ᶠ m in atTop, strictChamber I (u m) := hu self_mem_nhdsWithin
  have hPos : 0 ≤ᵐ[ν] d := by
    have hEach : ∀ᵐ y ∂ν, ∀ m, strictChamber I (u m) → 0 ≤ doobDensity C p.density t (u m) y := by
      apply ae_all_iff.mpr
      intro m
      by_cases hm : strictChamber I (u m)
      · exact (hPosStrict (u m) hm).mono fun _ hy _ => hy
      · exact ae_of_all _ fun _ h => (hm h).elim
    filter_upwards [hAE,hEach] with y hy hys
    exact ge_of_tendsto ((hPoint y hy).comp hu) (hUS.mono fun m hm => hys m hm)
  have hProb : IsProbabilityMeasure (ν.withDensity (fun y => ENNReal.ofReal (d y))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hdInt hPos,hMass,ENNReal.ofReal_one]
  refine ⟨hdInt,hPos,hMass,hProb,?_⟩
  have hDom : ∀ᶠ z in l, ∀ᵐ y ∂ν, ‖‖doobDensity C p.density t z y - d y‖‖ ≤ 2 * ‖bound y‖ := by
    filter_upwards [hD] with z hz
    filter_upwards [hz,hAE] with y hzy hy
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    apply (norm_sub_le _ _).trans
    have h₁ := hzy.trans (le_abs_self (bound y))
    have h₂ := (hDL y hy).trans (le_abs_self (bound y))
    simpa only [Real.norm_eq_abs,two_mul] using add_le_add h₁ h₂
  have hLimit : ∀ᵐ y ∂ν, Tendsto (fun z => ‖doobDensity C p.density t z y - d y‖) l (𝓝 0) :=
    hAE.mono fun y hy => by simpa only [sub_self,norm_zero] using ((hPoint y hy).sub_const (d y)).norm
  change Tendsto (fun z => ∫ y, ‖(doobDensity C p.density t z - d) y‖ ∂ν) l (𝓝 0)
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun y => 2 * ‖bound y‖) (hM.mono fun z hz => (hz.sub hMeas).norm)
      hDom (hInt.norm.const_mul _) hLimit


private theorem integral_withDensity_ofReal_eq {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {d : A → ℝ} (hd : Integrable d μ) (hn : 0 ≤ᵐ[μ] d) (f : A → ℝ) :
    (∫ y, f y ∂μ.withDensity (fun y => ENNReal.ofReal (d y))) = ∫ y, d y * f y ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hn.mono fun y hy => by simp only [ENNReal.toReal_ofReal hy,smul_eq_mul])

/-- L¹ convergence of real probability densities gives convergence for every
bounded Borel test, as needed to pass the positive-time Markov identity. -/
theorem tendsto_integral_withDensity_ofReal_of_L1
    {A Z : Type*} [MeasurableSpace A] {μ : Measure A} {l : Filter Z}
    {ρ : Z → A → ℝ} {d : A → ℝ} (hd : Integrable d μ) (hn : 0 ≤ᵐ[μ] d)
    (hρ : ∀ᶠ z in l, Integrable (ρ z) μ ∧ 0 ≤ᵐ[μ] ρ z)
    (hL1 : Tendsto (fun z => ∫ y, ‖ρ z y - d y‖ ∂μ) l (𝓝 0))
    (f : A → ℝ) (hf : Measurable f) {B : ℝ} (_hB : 0 ≤ B) (hBound : ∀ y, ‖f y‖ ≤ B) :
    Tendsto (fun z => ∫ y, f y ∂μ.withDensity (fun y => ENNReal.ofReal (ρ z y))) l
      (𝓝 (∫ y, f y ∂μ.withDensity (fun y => ENNReal.ofReal (d y)))) := by
  rw [integral_withDensity_ofReal_eq hd hn f]
  have hEq : (fun z => ∫ y, ρ z y * f y ∂μ) =ᶠ[l]
      fun z => ∫ y, f y ∂μ.withDensity (fun y => ENNReal.ofReal (ρ z y)) :=
    hρ.mono fun z hz => (integral_withDensity_ofReal_eq hz.1 hz.2 f).symm
  apply Filter.Tendsto.congr' hEq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hZero : Tendsto (fun z => B * ∫ y, ‖ρ z y - d y‖ ∂μ) l (𝓝 0) := by
    simpa only [mul_zero] using hL1.const_mul B
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hZero
  filter_upwards [hρ] with z hz
  have hfi := hf.aestronglyMeasurable (μ := μ)
  have hiρ := hz.1.mul_bdd hfi (ae_of_all _ hBound)
  have hid := hd.mul_bdd hfi (ae_of_all _ hBound)
  rw [← integral_sub hiρ hid, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hz.1.sub hd).norm.const_mul B)
  filter_upwards [] with y
  rw [← sub_mul,norm_mul,mul_comm B]
  exact mul_le_mul_of_nonneg_left (hBound y) (norm_nonneg _)

/-- Limits against bounded Borel tests preserve positive-time consistency
with a fixed Markov continuation kernel. -/
theorem positiveTime_consistency_of_boundedBorel_limits
    {A Z : Type*} [MeasurableSpace A] {l : Filter Z} [l.NeBot]
    (K : ℝ≥0 → ProbabilityTheory.Kernel A A) [∀ t, ProbabilityTheory.IsMarkovKernel (K t)]
    (Q : ℝ≥0 → Z → Measure A) (ν : ℝ≥0 → Measure A)
    (hν : ∀ t, 0 < t → IsProbabilityMeasure (ν t))
    (hConv : ∀ t, 0 < t → ∀ f : A → ℝ, Measurable f → (∀ y, ‖f y‖ ≤ 1) →
      Tendsto (fun z => ∫ y, f y ∂Q t z) l (𝓝 (∫ y, f y ∂ν t)))
    (hComp : ∀ s t, 0 < s → 0 < t → ∀ᶠ z in l, Q (s+t) z = (Q s z).bind (K t)) :
    ∀ s t, 0 < s → 0 < t → ν (s+t) = (ν s).bind (K t) := by
  intro s t hs ht
  let : IsProbabilityMeasure (ν s) := hν s hs
  let : IsProbabilityMeasure (ν (s+t)) := hν (s+t) (add_pos hs ht)
  apply Measure.ext
  intro S hS
  have hKernelMeas : Measurable (fun y => ((K t) y S).toReal) :=
    ((K t).measurable_coe hS).ennreal_toReal
  have hKernelBound (y : A) : ‖((K t) y S).toReal‖ ≤ 1 := by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (measure_mono (subset_univ S) : (K t) y S ≤ (K t) y univ))
  have hKernel := hConv s hs _ hKernelMeas hKernelBound
  have hEvent := hConv (s+t) (add_pos hs ht) (S.indicator (fun _ => (1 : ℝ)))
    (measurable_const.indicator hS) (fun y => by by_cases hy : y ∈ S <;> simp [hy])
  simp only [integral_indicator_const (1 : ℝ) hS,smul_eq_mul,mul_one,Measure.real] at hEvent
  have hInt (m : Measure A) : (∫ y, ((K t) y S).toReal ∂m) = (m.bind (K t) S).toReal := by
    rw [integral_toReal ((K t).measurable_coe hS).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _), Measure.bind_apply hS (K t).aemeasurable]
  rw [hInt (ν s)] at hKernel
  have hEq : (fun z => ∫ y, ((K t) y S).toReal ∂Q s z) =ᶠ[l]
      (fun z => (Q (s+t) z S).toReal) := by
    filter_upwards [hComp s t hs ht] with z hz
    rw [hInt (Q s z),hz]
  have he := tendsto_nhds_unique (hKernel.congr' hEq) hEvent
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he.symm


/-- Extend a strict-state continuation to the ambient space by keeping every
exterior starting point fixed. The physical rows are unchanged. -/
def ambientContinuationKernel {A : Type*} [MeasurableSpace A] {S : Set A}
    (hS : MeasurableSet S) (K : ProbabilityTheory.Kernel S S) : ProbabilityTheory.Kernel A A := by
  classical
  let F := K.map (Subtype.val : S → A)
  exact ⟨fun x => if h : x ∈ S then F ⟨x,h⟩ else Measure.dirac x,
    F.measurable.dite (g := fun x : ↥(Sᶜ) => Measure.dirac x.val)
      (Measure.measurable_dirac.comp measurable_subtype_coe) hS⟩

@[simp] theorem ambientContinuationKernel_apply {A : Type*} [MeasurableSpace A] {S : Set A}
    (hS : MeasurableSet S) (K : ProbabilityTheory.Kernel S S) (x : S) :
    ambientContinuationKernel hS K x.val = Measure.map Subtype.val (K x) := by
  simp only [ambientContinuationKernel,ProbabilityTheory.Kernel.coe_mk,dite_eq_left x.property,
    ProbabilityTheory.Kernel.map_apply _ measurable_subtype_coe]

instance ambientContinuationKernel_isMarkov {A : Type*} [MeasurableSpace A] {S : Set A}
    (hS : MeasurableSet S) (K : ProbabilityTheory.Kernel S S) [ProbabilityTheory.IsMarkovKernel K] :
    ProbabilityTheory.IsMarkovKernel (ambientContinuationKernel hS K) := by
  classical
  constructor
  intro x
  by_cases hx : x ∈ S
  · rw [show x = (⟨x,hx⟩ : S).val from rfl,ambientContinuationKernel_apply]
    infer_instance
  · change IsProbabilityMeasure (if h : x ∈ S then (K.map Subtype.val) ⟨x,h⟩ else Measure.dirac x)
    rw [dite_eq_right hx]
    infer_instance

theorem ambientContinuationKernel_comp {A : Type*} [MeasurableSpace A] {S : Set A}
    (hS : MeasurableSet S) (K L : ProbabilityTheory.Kernel S S)
    [ProbabilityTheory.IsMarkovKernel K] [ProbabilityTheory.IsMarkovKernel L] :
    ambientContinuationKernel hS (L ∘ₖ K) =
      ambientContinuationKernel hS L ∘ₖ ambientContinuationKernel hS K := by
  classical
  ext x U hU
  by_cases hx : x ∈ S
  · let z : S := ⟨x,hx⟩
    have hxEq : x = z.val := rfl
    rw [hxEq,ambientContinuationKernel_apply,ProbabilityTheory.Kernel.comp_apply' _ _ _ hU,
      ambientContinuationKernel_apply,Measure.map_apply measurable_subtype_coe hU,
      ProbabilityTheory.Kernel.comp_apply' _ _ _ (measurable_subtype_coe hU),
      lintegral_map (ProbabilityTheory.Kernel.measurable_coe _ hU) measurable_subtype_coe]
    apply lintegral_congr
    intro y
    rw [ambientContinuationKernel_apply,Measure.map_apply measurable_subtype_coe hU]
  · have hKx : ambientContinuationKernel hS K x = Measure.dirac x := by
      simp [ambientContinuationKernel,hx]
    have hLx : ambientContinuationKernel hS L x = Measure.dirac x := by
      simp [ambientContinuationKernel,hx]
    have hLKx : ambientContinuationKernel hS (L ∘ₖ K) x = Measure.dirac x := by
      simp [ambientContinuationKernel,hx]
    rw [hLKx,ProbabilityTheory.Kernel.comp_apply' _ _ _ hU,hKx,lintegral_dirac' x ((ambientContinuationKernel hS L).measurable_coe hU),hLx]


set_option maxHeartbeats 1200000 in
/-- For every weak initial row the Newton density limits form a probability
entrance consistent with the actual strict continuation at all positive times. -/
theorem ScalarStartDerivativeLocalL1.exists_positiveTime_entrance
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (h : ScalarStartDerivativeLocalL1 p) (hMoment : PolynomialDensityAgreement I C p)
    {N : ℕ} (hN : 0 < N)
    (hKM : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (K : ℝ≥0 → ProbabilityTheory.Kernel (Fin N → ℝ) (Fin N → ℝ))
    [∀ t, ProbabilityTheory.IsMarkovKernel (K t)]
    (hDensity : ∀ t, 0 < t → ∀ z, strictChamber I z →
      K t z = (chamberLebesgue I N).withDensity (fun y => ENNReal.ofReal (doobDensity C p.density t z y)))
    (hComp : ∀ s t, 0 < s → 0 < t → K (s+t) = K t ∘ₖ K s)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) :
    ∃ ν : ℝ≥0 → Measure (Fin N → ℝ), ν 0 = Measure.dirac x ∧
      (∀ t, IsProbabilityMeasure (ν t)) ∧
      (∀ t, 0 < t → ∀ᵐ y ∂ν t, strictChamber I y) ∧
      (∀ s t, 0 < s → 0 < t → ν (s+t) = (ν s).bind (K t)) ∧
      ∀ t, 0 < t → ∀ f : (Fin N → ℝ) → ℝ, Measurable f → (∀ y, ‖f y‖ ≤ 1) →
        Tendsto (fun z => ∫ y, f y ∂K t z) (𝓝[{z | strictChamber I z}] x) (𝓝 (∫ y, f y ∂ν t)) := by
  classical
  let T := {t : ℝ≥0 // 0 < t}
  have hRows (t : T) := h.exists_probability_newtonEntranceDensity hMoment
    (by exact_mod_cast t.property : (0 : ℝ) < t.val) hN (hKM t.val (by exact_mod_cast t.property)) x hx
  choose F hF hData using hRows
  let ν (t : ℝ≥0) : Measure (Fin N → ℝ) := if ht : 0 < t then
    (chamberLebesgue I N).withDensity
      (fun y => ENNReal.ofReal (newtonEntranceDensity C t (F ⟨t,ht⟩) y)) else Measure.dirac x
  have hNu (t : ℝ≥0) (ht : 0 < t) : ν t = (chamberLebesgue I N).withDensity
      (fun y => ENNReal.ofReal (newtonEntranceDensity C t (F ⟨t,ht⟩) y)) := dite_eq_left ht
  have hProb (t : ℝ≥0) : IsProbabilityMeasure (ν t) := by
    by_cases ht : 0 < t
    · rw [hNu t ht]
      exact (hData ⟨t,ht⟩).2.2.2.1
    · simp only [ν,dite_eq_right ht]
      infer_instance
  have hConv (t : ℝ≥0) (ht : 0 < t) (f : (Fin N → ℝ) → ℝ)
      (hf : Measurable f) (hBound : ∀ y, ‖f y‖ ≤ 1) :
      Tendsto (fun z => ∫ y, f y ∂K t z) (𝓝[{z | strictChamber I z}] x) (𝓝 (∫ y, f y ∂ν t)) := by
    rw [hNu t ht]
    have hPos (z : Fin N → ℝ) (hz : strictChamber I z) :
        0 ≤ᵐ[chamberLebesgue I N] doobDensity C p.density t z := by
      filter_upwards [hKM t (by exact_mod_cast ht) z hz,
        ae_restrict_mem (μ := Measure.pi fun _ : Fin N => volume) (measurableSet_strictChamber I N)] with y hy hyI
      exact mul_nonneg
        (div_nonneg (mul_nonneg (Real.exp_pos _).le (vandermonde_pos_of_strictMono hyI.2).le)
          (vandermonde_pos_of_strictMono hz.2).le) hy
    have hE : (fun z => ∫ y, f y ∂(chamberLebesgue I N).withDensity
        (fun y => ENNReal.ofReal (doobDensity C p.density t z y))) =ᶠ[𝓝[{z | strictChamber I z}] x]
          (fun z => ∫ y, f y ∂K t z) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [hDensity t ht z hz]
    apply Filter.Tendsto.congr' hE
    exact tendsto_integral_withDensity_ofReal_of_L1 (hData ⟨t,ht⟩).1 (hData ⟨t,ht⟩).2.1
      ((show ∀ᶠ z in 𝓝[{z | strictChamber I z}] x, strictChamber I z from self_mem_nhdsWithin).mono fun z hz => ⟨
        (doobDensity_normalization_of_polynomialDensityAgreement I C p t
          (by exact_mod_cast ht) z hz hMoment).1,hPos z hz⟩)
      (hData ⟨t,ht⟩).2.2.2.2 f hf zero_le_one hBound
  refine ⟨ν,?_,hProb,?_,?_,hConv⟩
  · simp [ν]
  · intro t ht
    rw [hNu t ht]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (μ := Measure.pi fun _ : Fin N => volume) (measurableSet_strictChamber I N))
  · let l := 𝓝[{z | strictChamber I z}] x
    let : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_strictChamber x hx)
    apply positiveTime_consistency_of_boundedBorel_limits K (fun t z => K t z) ν
      (fun t _ => hProb t) hConv
    intro s t hs ht
    refine Eventually.of_forall fun z => ?_
    rw [hComp s t hs ht]
    rfl


private theorem tendsto_strictDoob_boundedTest
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (h : ScalarStartDerivativeLocalL1 p) (hMoment : PolynomialDensityAgreement I C p)
    {N : ℕ} (hN : 0 < N)
    (hKM : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (K : ℝ≥0 → Kernel (Fin N → ℝ) (Fin N → ℝ))
    (hDensity : ∀ t, 0 < t → ∀ z, strictChamber I z →
      K t z = (chamberLebesgue I N).withDensity (fun y => ENNReal.ofReal (doobDensity C p.density t z y)))
    {t : ℝ≥0} (ht : 0 < t) {x : Fin N → ℝ} (hx : strictChamber I x)
    (f : (Fin N → ℝ) → ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖ ≤ 1) :
    Tendsto (fun z => ∫ y, f y ∂K t z) (𝓝[{z | strictChamber I z}] x) (𝓝 (∫ y, f y ∂K t x)) := by
  let ν := chamberLebesgue I N
  let l := 𝓝[{z | strictChamber I z}] x
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hPos (z : Fin N → ℝ) (hz : strictChamber I z) : 0 ≤ᵐ[ν] doobDensity C p.density t z := by
    filter_upwards [hKM t ht' z hz,
      ae_restrict_mem (μ := Measure.pi fun _ : Fin N => volume) (measurableSet_strictChamber I N)] with y hy hyI
    exact mul_nonneg
      (div_nonneg (mul_nonneg (Real.exp_pos _).le (vandermonde_pos_of_strictMono hyI.2).le)
        (vandermonde_pos_of_strictMono hz.2).le) hy
  have hI (z : Fin N → ℝ) (hz : strictChamber I z) : Integrable (doobDensity C p.density t z) ν :=
    (doobDensity_normalization_of_polynomialDensityAgreement I C p t ht' z hz hMoment).1
  have hIntEq (z : Fin N → ℝ) (hz : strictChamber I z) :
      (∫ y, f y ∂K t z) = ∫ y, doobDensity C p.density t z y * f y ∂ν := by
    rw [hDensity t ht z hz,integral_withDensity_ofReal_eq (hI z hz) (hPos z hz)]
  obtain ⟨bound,hInt,hBound⟩ := h.exists_doobDensity_majorant ht' hN x ⟨hx.1,hx.2.monotone⟩
  have hMeas : ∀ᶠ z in l, AEStronglyMeasurable (fun y => doobDensity C p.density t z y * f y) ν := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hI z hz).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hD : ∀ᶠ z in l, ∀ᵐ y ∂ν, ‖doobDensity C p.density t z y * f y‖ ≤ bound y := by
    filter_upwards [hBound] with z hz
    filter_upwards [ae_restrict_mem (μ := Measure.pi fun _ : Fin N => volume)
      (measurableSet_strictChamber I N)] with y hy
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hB y)).trans (hz y hy)
  have hPoint : ∀ᵐ y ∂ν, Tendsto (fun z => doobDensity C p.density t z y * f y) l
      (𝓝 (doobDensity C p.density t x y * f y)) := by
    filter_upwards [ae_restrict_mem (μ := Measure.pi fun _ : Fin N => volume)
      (measurableSet_strictChamber I N)] with y hy
    exact (continuousOn_doobDensity_start p t ht' y hy.1 x hx).mul_const _
  have hT := tendsto_integral_filter_of_dominated_convergence bound hMeas hD hInt hPoint
  rw [hIntEq x hx]
  apply hT.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (hIntEq z hz).symm

private theorem boundedTest_tendsto_of_unitTest_tendsto
    {A Z : Type*} [MeasurableSpace A] {l : Filter Z} (M : Z → Measure A) (ν : Measure A)
    (h : ∀ f : A → ℝ, Measurable f → (∀ y, ‖f y‖ ≤ 1) →
      Tendsto (fun z => ∫ y, f y ∂M z) l (𝓝 (∫ y, f y ∂ν)))
    (f : A → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ y, ‖f y‖ ≤ B) :
    Tendsto (fun z => ∫ y, f y ∂M z) l (𝓝 (∫ y, f y ∂ν)) := by
  let c := max B 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  have hBound (y : A) : ‖f y / c‖ ≤ 1 := by
    rw [norm_div,Real.norm_of_nonneg hc.le,div_le_one hc]
    exact (hB y).trans (le_max_left _ _)
  have H := (h (fun y => f y / c) (hf.div_const c) hBound).const_mul c
  simp only [integral_div] at H
  simpa only [mul_div_cancel₀ _ hc.ne'] using H

private def splitWeakStart {N : ℕ} (n : ℕ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  x i + (1 / ((n : ℝ)+1)) * i.val

private theorem continuous_splitWeakStart {N : ℕ} (n : ℕ) : Continuous (splitWeakStart (N := N) n) :=
  continuous_pi fun _ => (continuous_apply _).add continuous_const

private theorem tendsto_splitWeakStart {I : Interval} {N : ℕ}
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) :
    Tendsto (fun n => splitWeakStart n x) atTop (𝓝[{z | strictChamber I z}] x) := by
  have hT : Tendsto (fun n => splitWeakStart n x) atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [splitWeakStart,zero_mul,add_zero] using (tendsto_const_nhds (x := x i)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (i.val : ℝ))
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨hT,?_⟩
  have hOpen : IsOpen {z : Fin N → ℝ | ∀ i, z i ∈ I.carrier} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => I.isOpen_carrier.preimage (continuous_apply i)
  filter_upwards [hT (hOpen.mem_nhds hx.1)] with n hn
  refine ⟨hn,fun i j hij => ?_⟩
  apply add_lt_add_of_le_of_lt (hx.2 hij.le)
  apply mul_lt_mul_of_pos_left (by exact_mod_cast hij)
  positivity


set_option maxHeartbeats 1600000 in
/-- The actual strict semigroup extends measurably to every weak interior row.
The extension is the limit of the strict-start laws, in the exact sense used
by the noncolliding semigroup definition. -/
theorem ScalarStartDerivativeLocalL1.exists_noncollidingSemigroup
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (h : ScalarStartDerivativeLocalL1 p) (hMoment : PolynomialDensityAgreement I C p)
    {N : ℕ} (hN : 0 < N)
    (hKM : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (K : ℝ≥0 → Kernel (Fin N → ℝ) (Fin N → ℝ)) [∀ t, IsMarkovKernel (K t)]
    (hDensity : ∀ t, 0 < t → ∀ z, strictChamber I z →
      K t z = (chamberLebesgue I N).withDensity (fun y => ENNReal.ofReal (doobDensity C p.density t z y)))
    (hComp : ∀ s t, 0 < s → 0 < t → K (s+t) = K t ∘ₖ K s) :
    ∃ Q : NoncollidingSemigroup I C N p,
      ∀ (t : ℝ≥0), 0 < t → ∀ x, strictChamber I x → Q.transition t x = K t x := by
  classical
  let S := {x : Fin N → ℝ | Direction.up.chamber I x}
  have hS : MeasurableSet S := measurableSet_weakUpChamber I N
  have hRows (x : S) := h.exists_positiveTime_entrance hMoment hN hKM K hDensity hComp x.val x.property
  choose ν hZero hProb hSupport hEnter hConv using hRows
  let T (t : ℝ≥0) (x : Fin N → ℝ) : Measure (Fin N → ℝ) :=
    if hx : x ∈ S then ν ⟨x,hx⟩ t else Measure.dirac x
  have hT (t : ℝ≥0) (x : S) : T t x.val = ν x t := dite_eq_left x.property
  have hT0 (x : Fin N → ℝ) : T 0 x = Measure.dirac x := by
    by_cases hx : x ∈ S
    · rw [show T 0 x = ν ⟨x,hx⟩ 0 from dite_eq_left hx,hZero ⟨x,hx⟩]
    · exact dite_eq_right hx
  have hProbability (t : ℝ≥0) (x : Fin N → ℝ) : IsProbabilityMeasure (T t x) := by
    by_cases hx : x ∈ S
    · rw [show T t x = ν ⟨x,hx⟩ t from dite_eq_left hx]
      exact hProb ⟨x,hx⟩ t
    · rw [show T t x = Measure.dirac x from dite_eq_right hx]
      infer_instance
  have hStrict (t : ℝ≥0) (ht : 0 < t) (x : Fin N → ℝ) (hx : strictChamber I x) :
      T t x = K t x := by
    let z : S := ⟨x,hx.1,hx.2.monotone⟩
    rw [show x = z.val from rfl,hT]
    let : IsProbabilityMeasure (ν z t) := hProb z t
    let : (𝓝[{z | strictChamber I z}] z.val).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_strictChamber z.val z.property)
    apply Measure.ext
    intro U hU
    let f := U.indicator (fun _ : Fin N → ℝ => (1 : ℝ))
    have hf : Measurable f := measurable_const.indicator hU
    have hB (y : Fin N → ℝ) : ‖f y‖ ≤ 1 := by by_cases hy : y ∈ U <;> simp [f,hy]
    have h₁ := hConv z t ht f hf hB
    have h₂ := tendsto_strictDoob_boundedTest h hMoment hN hKM K hDensity ht hx f hf hB
    have he := tendsto_nhds_unique h₁ h₂
    simp only [f,integral_indicator_const (1 : ℝ) hU,smul_eq_mul,mul_one,Measure.real] at he
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he
  have hMeas (t : ℝ≥0) : Measurable (T t) := by
    by_cases ht : 0 < t
    · have hSub : Measurable (fun x : S => ν x t) := by
        apply Measure.measurable_of_measurable_coe
        intro U hU
        have hReal : Measurable (fun x : S => (ν x t U).toReal) := by
          apply measurable_of_tendsto_metrizable
            (f := fun n (x : S) => ((K t) (splitWeakStart n x.val) U).toReal)
          · intro n
            exact (((K t).measurable_coe hU).comp
              ((continuous_splitWeakStart n).measurable.comp measurable_subtype_coe)).ennreal_toReal
          apply tendsto_pi_nhds.mpr
          intro x
          have hLimit := (hConv x t ht (U.indicator (fun _ => (1 : ℝ)))
            (measurable_const.indicator hU) (fun y => by by_cases hy : y ∈ U <;> simp [hy])).comp
              (tendsto_splitWeakStart x.val x.property)
          simpa only [Function.comp_def,integral_indicator_const (1 : ℝ) hU,smul_eq_mul,mul_one,Measure.real] using hLimit
        convert hReal.ennreal_ofReal using 1
        funext x
        let : IsProbabilityMeasure (ν x t) := hProb x t
        exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      exact hSub.dite (g := fun x : ↥(Sᶜ) => Measure.dirac x.val)
        (Measure.measurable_dirac.comp measurable_subtype_coe) hS
    · have ht0 : t = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt ht)
      subst t
      rw [show T 0 = Measure.dirac from funext hT0]
      exact Measure.measurable_dirac
  refine ⟨{ transition := T
            zero := fun x _ => hT0 x
            probability := fun t x _ => hProbability t x
            measurable := fun t U hU => (Measure.measurable_coe hU).comp (hMeas t)
            compose := ?_
            positiveTimeSupport := ?_
            strictStartDensity := ?_
            entranceLimit := ?_ },hStrict⟩
  · intro s t x hx U hU
    let z : S := ⟨x,hx⟩
    by_cases hs : s = 0
    · subst s
      rw [zero_add,hT0]
      simpa only [Function.comp_def] using
        (lintegral_dirac' x ((Measure.measurable_coe hU).comp (hMeas t))).symm
    by_cases ht : t = 0
    · subst t
      rw [add_zero]
      simp_rw [hT0,Measure.dirac_apply' _ hU]
      exact (lintegral_indicator_one hU).symm
    have hs' : 0 < s := pos_iff_ne_zero.mpr hs
    have ht' : 0 < t := pos_iff_ne_zero.mpr ht
    rw [show x = z.val from rfl,hT (s+t),hEnter z s t hs' ht',Measure.bind_apply hU (K t).aemeasurable,hT s]
    apply lintegral_congr_ae
    filter_upwards [hSupport z s hs'] with y hy
    rw [hStrict t ht' y hy]
  · intro t ht x hx
    rw [show T t x = ν ⟨x,hx⟩ t from dite_eq_left hx]
    exact hSupport ⟨x,hx⟩ t ht
  · intro t ht x hx
    rw [hStrict t ht x hx,hDensity t ht x hx]
  intro t ht x hx f hf hB
  obtain ⟨B,hBound⟩ := hB
  have H := boundedTest_tendsto_of_unitTest_tendsto (fun z => K t z) (ν ⟨x,hx⟩ t)
    (hConv ⟨x,hx⟩ t ht) f hf.measurable B hBound
  rw [show T t x = ν ⟨x,hx⟩ t from dite_eq_left hx]
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [hStrict t ht z hz]

end
end ExactSolIPS
