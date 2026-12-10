module

public import ExactSolIPS.Section6InverseDensity
public import ExactSolIPS.ScalarDerivativeDomination
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiating the cancelled density in (105) against a Borel event,
using the same polynomial bounds as the signed-array marginals. -/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace ExactSolIPS
noncomputable section

/-- Differentiating a single moving determinant row also differentiates the
signed density with the fixed array support of (46). -/
theorem hasDerivAt_reflectedArrayDeterminantDensity_update {I : Interval} {N : ℕ}
    (f : Fin N → ℝ → ℝ) (k : Fin N) (A : ReflectedArray N) {g : ℝ → ℝ → ℝ}
    {d : ℝ → ℝ} {s : ℝ}
    (hg : ∀ j : Fin N, HasDerivAt (fun u => g u (reflectedArrayTop A j))
      (d (reflectedArrayTop A j)) s) :
    HasDerivAt (fun u => reflectedArrayDeterminantDensity I (update f k (g u)) A)
      (reflectedArrayDeterminantDensity I (update f k d) A) s := by
  classical
  by_cases hA : ReflectedArraySupport I A
  · simp only [reflectedArrayDeterminantDensity, ite_eq_left hA]
    let M := Matrix.of (fun i j : Fin N => f i (reflectedArrayTop A j))
    let L : (Fin N → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      ((Matrix.detRowAlternating (n := Fin N) (R := ℝ)).toMultilinearMap.toLinearMap M k)
    have h : HasDerivAt (fun u => L (fun j => g u (reflectedArrayTop A j)))
        (L (fun j => d (reflectedArrayTop A j))) s :=
      L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pi.mpr hg)
    have hEq (row : ℝ → ℝ) : L (fun j => row (reflectedArrayTop A j)) =
        (Matrix.of (fun i j : Fin N => update f k row i (reflectedArrayTop A j))).det := by
      change (M.updateRow k (fun j => row (reflectedArrayTop A j))).det = _
      congr 1
      ext i j
      by_cases hi : i = k <;> simp [hi, Matrix.updateRow_apply, M]
    simpa only [hEq] using h
  · simpa only [reflectedArrayDeterminantDensity, ite_eq_right hA] using hasDerivAt_const s (0 : ℝ)

private theorem integrable_reflectedArrayMajorantWeight_update {I : Interval} {N : ℕ}
    (f : Fin N → ℝ → ℝ) (hMoments : ∀ i, PolynomialWeightIntegrable I (f i))
    (k : Fin N) (b : ℝ → ℝ) (hb : Integrable b (volume.restrict I.carrier))
    (σ : Equiv.Perm (Fin N)) (a : ReflectedArraySite N) :
    Integrable (reflectedArrayMajorantWeight
      (update f k (fun y => b y / (1 + y ^ 2) ^ Fintype.card (ReflectedLowerSite N))) σ a)
      (volume.restrict I.carrier) := by
  classical
  let W := fun y : ℝ => (1 + y ^ 2) ^ Fintype.card (ReflectedLowerSite N)
  change Integrable (reflectedArrayMajorantWeight (update f k (fun y => b y / W y)) σ a) _
  by_cases ha : a.1.val + 1 = N
  · let j := (reflectedTopSiteEquiv N).symm ⟨a, ha⟩
    have hj : (reflectedTopSite j).val = a := congrArg Subtype.val
      ((reflectedTopSiteEquiv N).apply_symm_apply ⟨a, ha⟩)
    rw [← hj]
    have hEq : reflectedArrayMajorantWeight (update f k (fun y => b y / W y)) σ
        (reflectedTopSite j).val = fun y => W y * ‖update f k (fun y => b y / W y) (σ j) y‖ :=
      funext fun y => reflectedArrayMajorantWeight_top _ _ _ _
    rw [hEq]
    by_cases h : σ j = k
    · rw [h]
      simp only [update_self]
      have heq : (fun y => W y * ‖b y / W y‖) = fun y => ‖b y‖ := by
        funext y
        have hy : 0 < W y := by dsimp [W]; positivity
        rw [norm_div, Real.norm_of_nonneg hy.le, mul_comm (W y), div_mul_cancel₀ _ hy.ne']
      change Integrable (fun y => W y * ‖b y / W y‖) _
      rw [heq]
      exact hb.norm
    · simp only [update_of_ne h]
      have he : (fun y => W y * ‖f (σ j) y‖) =
          reflectedArrayMajorantWeight f σ (reflectedTopSite j).val :=
        funext fun y => (reflectedArrayMajorantWeight_top f σ j y).symm
      rw [he]
      exact reflectedArrayMajorantWeight_integrable f hMoments σ (reflectedTopSite j).val
  · have hEq : reflectedArrayMajorantWeight (update f k (fun y => b y / W y)) σ a =
        reflectedArrayMajorantWeight f σ a := by
      funext y
      unfold reflectedArrayMajorantWeight
      rw [dite_eq_right ha, dite_eq_right ha]
    rw [hEq]
    exact reflectedArrayMajorantWeight_integrable f hMoments σ a

/-- A compact-uniform weighted derivative bound for one scalar row suffices
to differentiate the signed array density on any measurable event. -/
theorem hasDerivAt_integral_reflectedArrayDeterminantDensity_update {I : Interval} {N : ℕ}
    (f : Fin N → ℝ → ℝ) (hMoments : ∀ i, PolynomialWeightIntegrable I (f i))
    (k : Fin N) (B : Set (ReflectedArray N)) {s : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 s) {g d : ℝ → ℝ → ℝ}
    (hMom : ∀ u ∈ U, PolynomialWeightIntegrable I (g u) ∧ PolynomialWeightIntegrable I (d u))
    (hDiff : ∀ᵐ y ∂volume.restrict I.carrier, ∀ u ∈ U,
      HasDerivAt (fun v => g v y) (d u y) u)
    {b : ℝ → ℝ} (hb : Integrable b (volume.restrict I.carrier))
    (hBound : ∀ᵐ y ∂volume.restrict I.carrier, ∀ u ∈ U,
      (1 + y ^ 2) ^ Fintype.card (ReflectedLowerSite N) * ‖d u y‖ ≤ b y) :
    HasDerivAt (fun u => ∫ A in B, reflectedArrayDeterminantDensity I (update f k (g u)) A
      ∂reflectedArrayReference I N)
      (∫ A in B, reflectedArrayDeterminantDensity I (update f k (d s)) A
        ∂reflectedArrayReference I N) s := by
  classical
  let μ := reflectedArrayReference I N
  let F (u : ℝ) := reflectedArrayDeterminantDensity I (update f k (g u))
  let D (u : ℝ) := reflectedArrayDeterminantDensity I (update f k (d u))
  let W := fun y : ℝ => (1 + y ^ 2) ^ Fintype.card (ReflectedLowerSite N)
  let fBound := update f k (fun y => b y / W y)
  let bound := fun A : ReflectedArray N =>
    ∑ σ : Equiv.Perm (Fin N), ∏ a : ReflectedArraySite N,
      reflectedArrayMajorantWeight fBound σ a (A a)
  have hIntBound : Integrable bound μ := by
    apply integrable_finsetSum
    intro σ _
    exact Integrable.fintype_prod fun a =>
      integrable_reflectedArrayMajorantWeight_update f hMoments k b hb σ a
  have hIntRows (r : ℝ → ℝ) (hr : PolynomialWeightIntegrable I r) :
      Integrable (reflectedArrayDeterminantDensity I (update f k r)) (μ.restrict B) := by
    apply Integrable.integrableOn
    apply integrable_reflectedArrayDeterminantDensity_of_moments
    intro i
    by_cases hi : i = k
    · simpa only [hi, update_self] using hr
    · simpa only [update_of_ne hi] using hMoments i
  have hLift {P : ℝ → Prop} (h : ∀ᵐ y ∂volume.restrict I.carrier, P y) :
      ∀ᵐ A ∂μ, ∀ j : Fin N, P (reflectedArrayTop A j) := by
    rw [ae_all_iff]
    intro j
    have he := (Measure.tendsto_eval_ae_ae
      (μ := fun _ : ReflectedArraySite N => volume.restrict I.carrier)
      (i := (reflectedTopSite j).val)).eventually h
    simpa only [reflectedArrayTop_eq_site, μ, reflectedArrayReference] using he
  have hDom : ∀ᵐ A ∂μ.restrict B, ∀ u ∈ U, ‖D u A‖ ≤ bound A := by
    apply ae_restrict_of_ae
    filter_upwards [hLift hBound] with A hA u hu
    refine (reflectedArrayDeterminantDensity_norm_bound I _ A).trans ?_
    apply Finset.sum_le_sum
    intro σ _
    apply Finset.prod_le_prod₀ (fun a _ => reflectedArrayMajorantWeight_nonnegative _ _ _ _)
    intro a _
    by_cases ha : a.1.val + 1 = N
    · let j := (reflectedTopSiteEquiv N).symm ⟨a, ha⟩
      have hj : (reflectedTopSite j).val = a := congrArg Subtype.val
        ((reflectedTopSiteEquiv N).apply_symm_apply ⟨a, ha⟩)
      rw [← hj, reflectedArrayMajorantWeight_top, reflectedArrayMajorantWeight_top,
        ← reflectedArrayTop_eq_site A j]
      dsimp only [fBound]
      by_cases h : σ j = k
      · rw [h, update_self, update_self]
        let y := reflectedArrayTop A j
        change W y * ‖d u y‖ ≤ W y * ‖b y / W y‖
        have hy : 0 < W y := by dsimp [W]; positivity
        rw [norm_div, Real.norm_of_nonneg hy.le, mul_comm (W y) (‖b y‖ / W y),
          div_mul_cancel₀ _ hy.ne']
        exact (hA j u hu).trans (le_abs_self _)
      · simp only [update_of_ne h, le_rfl]
    · simp only [reflectedArrayMajorantWeight, dite_eq_right ha, le_rfl]
  have hDerivative : ∀ᵐ A ∂μ.restrict B, ∀ u ∈ U, HasDerivAt (fun v => F v A) (D u A) u := by
    apply ae_restrict_of_ae
    filter_upwards [hLift hDiff] with A hA u hu
    exact hasDerivAt_reflectedArrayDeterminantDensity_update f k A (fun j => hA j u hu)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D) hU
    (Filter.mem_of_superset hU fun u hu => (hIntRows _ (hMom u hu).1).aestronglyMeasurable)
    (hIntRows _ (hMom s (mem_of_mem_nhds hU)).1)
    (hIntRows _ (hMom s (mem_of_mem_nhds hU)).2).aestronglyMeasurable hDom
    hIntBound.integrableOn hDerivative).2

/-- The cancelled determinant integrated over an event, allowing different
starting-derivative orders on its rows. -/
def section6ArrayIntegral {I : Interval} {C : Coefficients} {N : ℕ}
    (p : LevelTransitions I C N) (t : ℝ) (B : Set (ReflectedArray N))
    (m : Fin N → ℕ) (x : Fin N → ℝ) : ℝ :=
  ∫ A in B, reflectedArrayDeterminantDensity I (fun i => levelStartDerivative p N (m i) t (x i)) A
    ∂reflectedArrayReference I N

/-- The scalar compact-uniform polynomial moments imply the dominated
single-coordinate differentiation rule for the actual interlacing array. -/
theorem hasDerivAt_section6ArrayIntegral_update {I : Interval} {C : Coefficients} {N : ℕ}
    (p : LevelTransitions I C N) (hN : 0 < N) (hBounds : ReflectedStartDerivativeBounds p)
    (hLocal : ScalarStartDerivativeLocalL1 (p ⟨N - 1, by omega⟩))
    (t : ℝ) (ht : 0 < t) (B : Set (ReflectedArray N)) (m : Fin N → ℕ)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (k : Fin N) :
    HasDerivAt (fun u => section6ArrayIntegral p t B m (update x k u))
      (section6ArrayIntegral p t B (update m k (m k + 1)) x) (x k) := by
  classical
  let pTop := p ⟨N - 1, by omega⟩
  let d : ℕ → ℝ → ℝ → ℝ := fun r => levelStartDerivative p N r t
  let f := fun i => d (m i) (x i)
  let W := fun y : ℝ => (1 + y ^ 2) ^ Fintype.card (ReflectedLowerSite N)
  let q : Polynomial ℂ := (1 + Polynomial.X ^ 2) ^ Fintype.card (ReflectedLowerSite N)
  have hLevel : levelDensity p N = pTop.density := by
    unfold levelDensity
    rw [dite_eq_left ⟨hN, le_rfl⟩]
  have hWeighted (r : ℕ) (u y : ℝ) :
      polynomialWeightedDensityDerivative pTop q t r u y = ((d r u y * W y : ℝ) : ℂ) := by
    unfold polynomialWeightedDensityDerivative
    rw [Complex.ofReal_mul]
    congr 1
    · simp only [d, levelStartDerivative, hLevel]
    · simp [q, W]
  obtain ⟨U, hU, hUI, b, hb, hBound, hDeriv⟩ :=
    hLocal.polynomialDensityLocalDomination.dominated_derivative q t ht (m k) (x k) (hx k)
  have hPos (y : ℝ) : 0 < W y := by dsimp [W]; positivity
  have hDerivative : ∀ᵐ y ∂volume.restrict I.carrier, ∀ u ∈ U,
      HasDerivAt (fun v => d (m k) v y) (d (m k + 1) u y) u := by
    filter_upwards [hDeriv] with y hy u hu
    have h : HasDerivAt (fun v => polynomialWeightedDensityDerivative pTop q t (m k) v y)
        (polynomialWeightedDensityDerivative pTop q t (m k + 1) u y) u := hy u hu
    simp_rw [hWeighted] at h
    have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h
    simp only [comp_def, Complex.reCLM_apply, Complex.ofReal_re] at he
    simpa only [mul_div_cancel_right₀ _ (hPos y).ne'] using he.div_const (W y)
  have hBound' : ∀ᵐ y ∂volume.restrict I.carrier, ∀ u ∈ U, W y * ‖d (m k + 1) u y‖ ≤ b y := by
    filter_upwards [hBound] with y hy u hu
    have h : ‖polynomialWeightedDensityDerivative pTop q t (m k + 1) u y‖ ≤ b y := hy u hu
    rw [hWeighted, Complex.norm_real, norm_mul, Real.norm_of_nonneg (hPos y).le, mul_comm] at h
    exact h
  have hMom (r : ℕ) (u : ℝ) (hu : u ∈ I.carrier) : PolynomialWeightIntegrable I (d r u) :=
    (hBounds N r hN le_rfl t ht u hu).1
  have h := hasDerivAt_integral_reflectedArrayDeterminantDensity_update f (fun i => hMom _ _ (hx i))
    k B hU (fun u hu => ⟨hMom _ _ (hUI hu), hMom _ _ (hUI hu)⟩) hDerivative hb hBound'
  have hRows (u : ℝ) : update f k (d (m k) u) = fun i => d (m i) (update x k u i) := by
    funext i
    by_cases hi : i = k <;> simp [f, hi]
  have hRows' : update f k (d (m k + 1) (x k)) =
      fun i => d (update m k (m k + 1) i) (x i) := by
    funext i
    by_cases hi : i = k <;> simp [f, hi]
  simpa only [section6ArrayIntegral, hRows, hRows', d] using h

/-- Repeat the exchange along a single starting coordinate. -/
theorem iteratedDeriv_section6ArrayIntegral_update {I : Interval} {C : Coefficients} {N : ℕ}
    (p : LevelTransitions I C N) (hN : 0 < N) (hBounds : ReflectedStartDerivativeBounds p)
    (hLocal : ScalarStartDerivativeLocalL1 (p ⟨N - 1, by omega⟩))
    (t : ℝ) (ht : 0 < t) (B : Set (ReflectedArray N)) (m : Fin N → ℕ)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (k : Fin N) (r : ℕ) :
    EqOn (iteratedDeriv r (fun u => section6ArrayIntegral p t B m (update x k u)))
      (fun u => section6ArrayIntegral p t B (update m k (m k + r)) (update x k u)) I.carrier := by
  induction r with
  | zero => simp [EqOn, iteratedDeriv_zero]
  | succ r ih =>
    intro u hu
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv r (fun v => section6ArrayIntegral p t B m (update x k v)) =ᶠ[𝓝 u]
        fun v => section6ArrayIntegral p t B (update m k (m k + r)) (update x k v) :=
      Filter.mem_of_superset (I.isOpen_carrier.mem_nhds hu) ih
    rw [he.deriv_eq]
    have hx' : ∀ i, update x k u i ∈ I.carrier := by
      intro i
      by_cases hi : i = k
      · simpa [hi] using hu
      · simpa [hi] using hx i
    have h := (hasDerivAt_section6ArrayIntegral_update p hN hBounds hLocal t ht B
      (update m k (m k + r)) (update x k u) hx' k).deriv
    simpa only [update_self, update_idem, Nat.add_assoc] using h

def section6PrefixOrders {N : ℕ} (m : Fin N → ℕ) (k : ℕ) (i : Fin N) : ℕ :=
  if i.val < k then m i else 0

/-- Apply the one-coordinate exchange successively in (102)'s coordinate order. -/
theorem coordinateDerivativeProduct_section6ArrayIntegral {I : Interval} {C : Coefficients}
    {N : ℕ} (p : LevelTransitions I C N) (hN : 0 < N) (hBounds : ReflectedStartDerivativeBounds p)
    (hLocal : ScalarStartDerivativeLocalL1 (p ⟨N - 1, by omega⟩))
    (t : ℝ) (ht : 0 < t) (B : Set (ReflectedArray N)) (m : Fin N → ℕ) (k : ℕ) :
    EqOn (coordinateDerivativeProduct m k (section6ArrayIntegral p t B (fun _ => 0)))
      (section6ArrayIntegral p t B (section6PrefixOrders m k)) {x | ∀ i, x i ∈ I.carrier} := by
  induction k with
  | zero =>
    have h : section6PrefixOrders m 0 = fun _ => 0 := by funext i; simp [section6PrefixOrders]
    rw [h]
    exact fun _ _ => rfl
  | succ k ih =>
    intro x hx
    by_cases hk : k < N
    · let i : Fin N := ⟨k, hk⟩
      rw [coordinateDerivativeProduct, dite_eq_left hk]
      have he : (fun u => coordinateDerivativeProduct m k (section6ArrayIntegral p t B (fun _ => 0))
          (update x i u)) =ᶠ[𝓝 (x i)]
          fun u => section6ArrayIntegral p t B (section6PrefixOrders m k) (update x i u) := by
        filter_upwards [I.isOpen_carrier.mem_nhds (hx i)] with u hu
        apply ih
        intro j
        by_cases hj : j = i
        · simpa [hj] using hu
        · simpa [hj] using hx j
      rw [he.iteratedDeriv_eq]
      have hp : update (section6PrefixOrders m k) i (section6PrefixOrders m k i + m i) =
          section6PrefixOrders m (k + 1) := by
        funext j
        by_cases hj : j = i
        · simp [hj, i, section6PrefixOrders]
        · have hji : j.val ≠ k := fun heq => hj (Fin.ext heq)
          have heq : (j.val < k + 1) = (j.val < k) := propext (by omega)
          simp [update_of_ne hj, section6PrefixOrders, heq]
      have h := iteratedDeriv_section6ArrayIntegral_update p hN hBounds hLocal t ht B
        (section6PrefixOrders m k) x hx i (m i) (hx i)
      rw [hp] at h
      simpa only [update_eq_self] using h
    · rw [coordinateDerivativeProduct, dite_eq_right hk]
      have hp : section6PrefixOrders m k = section6PrefixOrders m (k + 1) := by
        funext i
        have hi := i.isLt
        simp [section6PrefixOrders, show i.val < k by omega, show i.val < k + 1 by omega]
      rw [← hp]
      exact ih hx

/-- Event evaluations for the cancelled representative of (105), including
starting configurations with coincident particles. -/
theorem section6NormalizedNegativeDerivatives_integral_cancelledDoobGibbsProfile
    {I : Interval} {C : Coefficients}
    {N : ℕ} (p : LevelTransitions I C N) (hN : 0 < N) (hBounds : ReflectedStartDerivativeBounds p)
    (hLocal : ScalarStartDerivativeLocalL1 (p ⟨N - 1, by omega⟩))
    (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (B : Set (ReflectedArray N)) :
    section6NormalizedNegativeDerivatives
      (fun z => ∫ A in B, section6CancelledDoobGibbsProfile p t z A ∂reflectedArrayReference I N) x =
        ∫ A in B, reflectedArrayDensity p x t A ∂reflectedArrayReference I N := by
  let c := Real.exp (-t * vandermondeEigenvalue C N) * section6FibreNormalizer N
  have hProfile : (fun z => ∫ A in B, section6CancelledDoobGibbsProfile p t z A
        ∂reflectedArrayReference I N) = fun z => c * section6ArrayIntegral p t B (fun _ => 0) z := by
    funext z
    simp only [section6CancelledDoobGibbsProfile, integral_const_mul, c, section6ArrayIntegral]
    have hZero : (fun i : Fin N => levelStartDerivative p N 0 t (z i)) =
        fun i => levelDensity p N t (z i) := by
      funext i y
      exact congrFun (iteratedDeriv_zero (f := fun u => levelDensity p N t u y)) (z i)
    rw [hZero]
  unfold section6NormalizedNegativeDerivatives
  rw [hProfile, coordinateDerivativeProduct_const_mul,
    coordinateDerivativeProduct_section6ArrayIntegral p hN hBounds hLocal t ht B rightEdgeDerivativeOrders N hx,
    sum_rightEdgeDerivativeOrders]
  simp_rw [section6ArrayIntegral, section6PrefixOrders, ite_eq_left (Fin.isLt _)]
  unfold reflectedArrayDensity reflectedArrayPrefactor
  rw [section6_level_exponent_eq_vandermondeEigenvalue, integral_const_mul]
  have hTerminal : reflectedArrayTerminalFunctions p x t =
      fun i => levelStartDerivative p N (rightEdgeDerivativeOrders i) t (x i) := by
    funext i y
    exact reflectedArrayTerminalFunctions_eq_derivative p x t i y
  rw [hTerminal]
  dsimp [c, levelStartDerivative, rightEdgeDerivativeOrders]
  field_simp [(section6FibreNormalizer_pos N).ne']

/-- Proposition 6.7 at the level of event evaluations. The differential
operator acts on the integrated Doob--Gibbs density as in (105). -/
theorem section6RightEdgeInverse_integral_doobGibbsDensity {I : Interval} {C : Coefficients}
    {N : ℕ} (p : LevelTransitions I C N) (hN : 0 < N) (hBounds : ReflectedStartDerivativeBounds p)
    (hLocal : ScalarStartDerivativeLocalL1 (p ⟨N - 1, by omega⟩))
    (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ) (hx : strictChamber I x) (B : Set (ReflectedArray N)) :
    section6RightEdgeInverse (fun z => ∫ A in B, section6DoobGibbsDensity p t z A
      ∂reflectedArrayReference I N) x =
      ∫ A in B, reflectedArrayDensity p x t A ∂reflectedArrayReference I N := by
  have hCancel : EqOn
      (fun z => (∫ A in B, section6DoobGibbsDensity p t z A ∂reflectedArrayReference I N) * vandermonde z)
      (fun z => ∫ A in B, section6CancelledDoobGibbsProfile p t z A ∂reflectedArrayReference I N)
      {z | strictChamber I z} := by
    intro z hz
    change (∫ A in B, section6DoobGibbsDensity p t z A ∂reflectedArrayReference I N) * vandermonde z =
      ∫ A in B, section6CancelledDoobGibbsProfile p t z A ∂reflectedArrayReference I N
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun A => section6DoobGibbsDensity_mul_vandermonde p t A hz)
  unfold section6RightEdgeInverse
  rw [section6NormalizedNegativeDerivatives, coordinateDerivativeProduct_congrOn
    rightEdgeDerivativeOrders (isOpen_strictChamber I N) hCancel N hx]
  exact section6NormalizedNegativeDerivatives_integral_cancelledDoobGibbsProfile p hN hBounds hLocal t ht x hx.1 B

end
end ExactSolIPS
