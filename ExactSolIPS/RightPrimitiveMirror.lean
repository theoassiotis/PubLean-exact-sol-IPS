module

public import ExactSolIPS.ReflectedEdgeLaws
public import ExactSolIPS.ReflectedArrayAlgebra
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.GroupTheory.Perm.Fin

/-! Spatial reflection and the hatted terminal row in Proposition 4.6. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal

namespace ExactSolIPS
noncomputable section

/-- Spatial reflection of an interval, including infinite endpoints. -/
def Interval.mirror (I : Interval) : Interval := ⟨-I.upper, -I.lower⟩

@[simp] theorem Interval.mirror_mirror (I : Interval) : I.mirror.mirror = I := by
  cases I
  simp [mirror]

@[simp] theorem Interval.neg_mem_mirror_carrier (I : Interval) (y : ℝ) :
    -y ∈ I.mirror.carrier ↔ y ∈ I.carrier := by
  simp [mirror, Interval.carrier, EReal.coe_neg, and_comm]

theorem Interval.mirror_carrier (I : Interval) :
    I.mirror.carrier = (fun z : ℝ => -z) ⁻¹' I.carrier := by
  ext z
  simpa only [neg_neg, mem_preimage] using I.neg_mem_mirror_carrier (-z)

/-- The signed right primitive of any order is the left primitive after
reversing space, with one minus sign per integration. -/
theorem rightIntegral_eq_mirror_leftIntegral (I : Interval) (m : ℕ) (f : ℝ → ℝ) (y : ℝ) :
    rightIntegral I m f y = (-1 : ℝ)^m * leftIntegral I.mirror m (fun z => f (-z)) (-y) := by
  by_cases hm : m = 0
  · simp [rightIntegral, leftIntegral, hm]
  simp only [rightIntegral, leftIntegral, ite_eq_right hm]
  congr 1
  have hker : (fun z => leftIntegralKernel m (-y) z * f (-z)) = (Iio (-y)).indicator
      (fun z => (-z - y)^(m-1) / ((m-1).factorial : ℝ) * f (-z)) := by
    ext z
    by_cases hz : z < -y <;> simp [leftIntegralKernel, hz, sub_eq_add_neg, add_comm]
  rw [hker, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hset : Iio (-y) ∩ I.mirror.carrier = (fun z : ℝ => -z) ⁻¹' (I.carrier ∩ Ioi y) := by
    ext z
    change (z < -y ∧ z ∈ I.mirror.carrier) ↔ -z ∈ I.carrier ∧ y < -z
    rw [I.mirror_carrier]
    change (z < -y ∧ -z ∈ I.carrier) ↔ -z ∈ I.carrier ∧ y < -z
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by first | assumption | linarith, by first | assumption | linarith⟩
  rw [hset]
  exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun z => (z-y)^(m-1)/((m-1).factorial : ℝ) * f z) _).symm

/-- Absolute polynomial moments are preserved by spatial reflection. -/
theorem PolynomialWeightIntegrable.mirror {I : Interval} {f : ℝ → ℝ}
    (hf : PolynomialWeightIntegrable I f) : PolynomialWeightIntegrable I.mirror (fun z => f (-z)) := by
  intro d
  have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr
    (hf.polynomial_mul ((-Polynomial.X)^d))
  simpa [I.mirror_carrier, Function.comp_def] using! h

private theorem continuousOn_mirror {I : Interval} {f : ℝ → ℝ} (hf : ContinuousOn f I.carrier) :
    ContinuousOn (fun z => f (-z)) I.mirror.carrier :=
  hf.comp continuous_neg.continuousOn (fun _ hz => by simpa only [I.mirror_carrier, mem_preimage] using hz)

theorem rightIntegral_const_mul (I : Interval) (m : ℕ) (a : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    rightIntegral I m (fun z => a * f z) y = a * rightIntegral I m f y := by
  rw [rightIntegral_eq_mirror_leftIntegral, rightIntegral_eq_mirror_leftIntegral, leftIntegral_const_mul]
  ring

theorem rightIntegral_congr_on (I : Interval) {f g : ℝ → ℝ} (hfg : EqOn f g I.carrier)
    (m : ℕ) (y : ℝ) (hy : y ∈ I.carrier) : rightIntegral I m f y = rightIntegral I m g y := by
  rw [rightIntegral_eq_mirror_leftIntegral, rightIntegral_eq_mirror_leftIntegral]
  congr 1
  exact leftIntegral_congr_on I.mirror (fun _ hz => hfg (by simpa only [I.mirror_carrier, mem_preimage] using hz)) _ _
    ((I.neg_mem_mirror_carrier y).mpr hy)

/-- Iterating the actual first upper-tail integral recovers the factorial
kernel at every order under absolute polynomial moments. -/
theorem PolynomialWeightIntegrable.rightIntegral_succ_comp {I : Interval} {f : ℝ → ℝ}
    (hf : PolynomialWeightIntegrable I f) (m : ℕ) (y : ℝ) (hy : y ∈ I.carrier) :
    rightIntegral I (m+1) f y = rightIntegral I 1 (rightIntegral I m f) y := by
  rw [rightIntegral_eq_mirror_leftIntegral, rightIntegral_eq_mirror_leftIntegral,
    hf.mirror.leftPrimitiveFubini.composition m (-y) ((I.neg_mem_mirror_carrier y).mpr hy)]
  simp_rw [rightIntegral_eq_mirror_leftIntegral I m f, neg_neg]
  rw [leftIntegral_const_mul, pow_succ, pow_one]
  ring

/-- The signed upper-endpoint integral has derivative its previous order
on the original interval. -/
theorem hasDerivAt_rightIntegral_succ_of_moments (I : Interval) (f : ℝ → ℝ)
    (hf : PolynomialWeightIntegrable I f) (hc : ContinuousOn f I.carrier)
    (m : ℕ) (y : ℝ) (hy : y ∈ I.carrier) :
    HasDerivAt (rightIntegral I (m+1) f) (rightIntegral I m f y) y := by
  have h := leftPrimitiveDerivativeTower_of_moments I.mirror _ hf.mirror (continuousOn_mirror hc)
    (m+1) (by omega) (-y) ((I.neg_mem_mirror_carrier y).mpr hy)
  have hcomp := ((h.comp y (hasDerivAt_id y).neg).const_mul ((-1:ℝ)^(m+1)))
  rw [rightIntegral_eq_mirror_leftIntegral I m]
  convert hcomp using 1
  · ext z
    exact rightIntegral_eq_mirror_leftIntegral I (m+1) f z
  · simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- Transfer an oriented diagonal identity to all lower or higher column
orders. The result uses ordinary arrival derivatives above the diagonal. -/
theorem rightIntegral_transfer_primitive_identity (I : Interval) (f g : ℝ → ℝ)
    (hf : PolynomialWeightIntegrable I f) (hfc : ContinuousOn f I.carrier)
    (hg : PolynomialWeightIntegrable I g) (b : ℕ) (a : ℝ)
    (hbase : EqOn (rightIntegral I b f) (fun z => a*g z) I.carrier)
    (m : ℕ) (y : ℝ) (hy : y ∈ I.carrier) :
    rightIntegral I m f y = a * reflectedDifferintegral .down I b m g y := by
  have hleft : EqOn (leftIntegral I.mirror b (fun z => f (-z)))
      (fun z => ((-1:ℝ)^b*a)*g (-z)) I.mirror.carrier := by
    intro z hz
    have h := hbase (by simpa only [I.mirror_carrier, mem_preimage] using hz)
    rw [rightIntegral_eq_mirror_leftIntegral, neg_neg] at h
    calc
      _ = (-1:ℝ)^b * ((-1:ℝ)^b * leftIntegral I.mirror b (fun z => f (-z)) z) := by
        rw [← mul_assoc, ← mul_pow]
        simp
      _ = _ := by rw [h]; ring
  have h := leftIntegral_transfer_primitive_identity I.mirror (fun z => f (-z))
    (fun z => g (-z)) hf.mirror (continuousOn_mirror hfc) hg.mirror b _ hleft m (-y)
    ((I.neg_mem_mirror_carrier y).mpr hy)
  rw [rightIntegral_eq_mirror_leftIntegral, h]
  unfold reflectedDifferintegral leftDifferintegral
  split_ifs with hbm
  · rw [rightIntegral_eq_mirror_leftIntegral]
    have hm : m = b + (m - b) := by omega
    conv_lhs => rw [show (-1:ℝ)^m = (-1)^b*(-1)^(m-b) by rw [←pow_add, ←hm]]
    ring_nf
    simp
  · rw [iteratedDeriv_comp_neg, smul_eq_mul, neg_neg]
    have hb : b = m + (b - m) := by omega
    rw [show (-1:ℝ)^b = (-1)^m*(-1)^(b-m) by rw [←pow_add, ←hb]]
    ring_nf
    simp

/-- Local upper-tail integrability of a positive-order hatted primitive.
An unbounded left endpoint imposes no additional global condition. -/
theorem PolynomialWeightIntegrable.rightIntegral_tail {I : Interval} {f : ℝ → ℝ}
    (hf : PolynomialWeightIntegrable I f) (k : ℕ) (b : ℝ) (hb : b ∈ I.carrier) :
    IntegrableOn (rightIntegral I (k+1) f) (I.carrier ∩ Ioi b) volume := by
  have hleft := hf.mirror.leftIntegral_tail k (-b) ((I.neg_mem_mirror_carrier b).mpr hb)
  have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr (hleft.const_mul ((-1:ℝ)^(k+1)))
  have hs : (Neg.neg : ℝ → ℝ) ⁻¹' (I.mirror.carrier ∩ Iio (-b)) = I.carrier ∩ Ioi b := by
    ext z
    simp
  rw [hs] at h
  have he : rightIntegral I (k+1) f = fun z =>
      (-1:ℝ)^(k+1) * leftIntegral I.mirror (k+1) (fun w => f (-w)) (-z) :=
    funext (rightIntegral_eq_mirror_leftIntegral I (k+1) f)
  rwa [he]

private theorem signs_mul_of_le {i j : ℕ} (h : j ≤ i) :
    (-1 : ℝ)^i * (-1)^j = (-1)^(i-j) := by
  calc
    _ = ((-1:ℝ)^(i-j) * (-1)^j) * (-1)^j := by
      congr 1
      rw [← pow_add, Nat.sub_add_cancel h]
    _ = _ := by rw [mul_assoc, ← mul_pow]; simp

/-- A signed arrival order under space reversal contributes the product of
the row sign and the column sign, on either side of the diagonal. -/
theorem reflectedDifferintegral_down_eq_mirror (I : Interval) (j i : ℕ) (f : ℝ → ℝ) (y : ℝ) :
    reflectedDifferintegral .down I j i f y =
      ((-1:ℝ)^i * (-1)^j) * leftDifferintegral I.mirror j i (fun z => f (-z)) (-y) := by
  by_cases h : j ≤ i
  · simp only [reflectedDifferintegral, leftDifferintegral, ite_eq_left h, signs_mul_of_le h,
      rightIntegral_eq_mirror_leftIntegral]
  · simp only [reflectedDifferintegral, leftDifferintegral, ite_eq_right h, iteratedDeriv_comp_neg,
      smul_eq_mul, neg_neg]
    rw [mul_comm ((-1:ℝ)^i) ((-1)^j), signs_mul_of_le (by omega : i ≤ j), ← mul_assoc, ← mul_pow]
    simp

/-- Negating all positions and mirroring each scalar row transports the
entire hatted determinant to the left-primitive determinant. Its row
and column signs cancel at every rank. -/
theorem det_reflectedDifferintegral_down_eq_mirror {N : ℕ} (I : Interval)
    (f : Fin N → ℝ → ℝ) (y : Fin N → ℝ) :
    (Matrix.of fun i j : Fin N => reflectedDifferintegral .down I j.val i.val (f i) (y j)).det =
      (Matrix.of fun i j : Fin N => leftDifferintegral I.mirror j.val i.val (fun z => f i (-z)) (-y j)).det := by
  let A := Matrix.of fun i j : Fin N => leftDifferintegral I.mirror j.val i.val (fun z => f i (-z)) (-y j)
  let s := fun i : Fin N => (-1:ℝ)^i.val
  have he : (Matrix.of fun i j : Fin N => reflectedDifferintegral .down I j.val i.val (f i) (y j)) =
      Matrix.of fun i j => s i * (s j * A i j) := by
    ext i j
    change reflectedDifferintegral .down I j.val i.val (f i) (y j) = _
    rw [reflectedDifferintegral_down_eq_mirror, mul_assoc]
    rfl
  rw [he]
  calc
    _ = (∏ i, s i) * (Matrix.of fun i j => s j * A i j).det :=
      Matrix.det_mul_column s (Matrix.of fun i j => s j * A i j)
    _ = _ := by
      rw [Matrix.det_mul_row s A, ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [s, ← mul_pow, A]

/-- Any number of ordinary derivatives of a hatted primitive has the
source signed order. This includes differentiation past the diagonal. -/
theorem iteratedDeriv_rightIntegral_of_moments (I : Interval) (f : ℝ → ℝ)
    (hf : PolynomialWeightIntegrable I f) (hc : ContinuousOn f I.carrier)
    (j i : ℕ) (y : ℝ) (hy : y ∈ I.carrier) :
    iteratedDeriv j (rightIntegral I i f) y = reflectedDifferintegral .down I j i f y := by
  have he : rightIntegral I i f = fun z =>
      (-1:ℝ)^i * leftIntegral I.mirror i (fun w => f (-w)) (-z) :=
    funext (rightIntegral_eq_mirror_leftIntegral I i f)
  have ht := leftPrimitiveDerivativeTower_of_moments I.mirror _ hf.mirror (continuousOn_mirror hc)
  rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_comp_neg, smul_eq_mul,
    iteratedDeriv_leftIntegral _ ht j i (-y) ((I.neg_mem_mirror_carrier y).mpr hy),
    reflectedDifferintegral_down_eq_mirror, mul_assoc]

/-- Equation (43) after differentiating the starting coordinate. The
upper primitive is oriented and hence has the same prefactor as (42). -/
def ReflectedRightAdjacentDerivativeConvolution {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) : Prop :=
  ∀ j m : ℕ, 1 ≤ j → j < N → ∀ t : ℝ, 0 < t → ∀ x ∈ I.carrier,
    ∀ y ∈ I.carrier, rightIntegral I 1 (levelStartDerivative p (j+1) (m+1) t x) y =
      -Real.exp (t * C₀.c N j) * levelStartDerivative p j m t x y

/-- Every strictly positive order of starting differentiation annihilates
the total mass, by the exchange with the constant polynomial. -/
theorem centered_iteratedStartDerivative_of_exchange {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (hEx : PolynomialDensityDerivativeExchange I C₀ p)
    (m : ℕ) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier) :
    let f := fun y => iteratedDeriv (m+1) (fun u : ℝ => p.density t u y) x
    IntegrableOn f I.carrier volume ∧ (∫ y in I.carrier, f y) = 0 := by
  let T : ℝ≥0 := t.toNNReal
  have hT : (T : ℝ) = t := Real.coe_toNNReal _ ht.le
  have hTpos : 0 < T := by exact_mod_cast hT ▸ ht
  have hmass (u : ℝ) (hu : u ∈ I.carrier) : (∫ y in I.carrier, (p.density t u y : ℂ)) = 1 := by
    let : IsProbabilityMeasure (p.transition T (fun _ => u)) := p.transitionProbability T u hu
    simpa only [Polynomial.eval_one, mul_one, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      one_smul, hT] using (p.polynomial_integral_eq_density T hTpos u hu (1 : Polynomial ℂ)).2.symm
  have hnear : (fun u => ∫ y in I.carrier, (p.density t u y : ℂ)) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [I.isOpen_carrier.mem_nhds hx] with u hu using hmass u hu
  obtain ⟨hi, he⟩ := hEx (1 : Polynomial ℂ) t ht (m+1) x hx
  simp only [Polynomial.eval_one, mul_one, hnear.iteratedDeriv_eq, iteratedDeriv_const,
    Nat.succ_ne_zero, ite_false] at hi he
  rw [integral_complex_ofReal] at he
  exact ⟨hi.re, Complex.ofReal_eq_zero.mp he⟩

/-- Starting derivatives of the scalar kernels are centered. Their lower
and upper oriented integrals therefore give the same adjacent step. -/
theorem reflectedRightAdjacentDerivativeConvolution_of_left {I : Interval}
    {C₀ : Coefficients} {N : ℕ} {p : LevelTransitions I C₀ N}
    (hleft : ReflectedAdjacentDerivativeConvolution p)
    (hEx : ∀ i : Fin N, PolynomialDensityDerivativeExchange I (C₀.atLevel N (i.val + 1)) (p i)) :
    ReflectedRightAdjacentDerivativeConvolution p := by
  intro j m hj hjN t ht x hx y hy
  let i : Fin N := ⟨j, hjN⟩
  have hd : levelDensity p (j + 1) = (p i).density := by
    unfold levelDensity
    rw [dite_eq_left (by omega : 0 < j + 1 ∧ j + 1 ≤ N)]
    rfl
  have hfn : levelStartDerivative p (j+1) (m+1) t x =
      fun y => iteratedDeriv (m+1) (fun u : ℝ => (p i).density t u y) x := by
    funext y
    simp only [levelStartDerivative, hd]
  have h := centered_iteratedStartDerivative_of_exchange (p i) (hEx i) m t ht x hx
  have hcenter : IntegrableOn (levelStartDerivative p (j+1) (m+1) t x) I.carrier volume ∧
      (∫ z in I.carrier, levelStartDerivative p (j+1) (m+1) t x z) = 0 := by
    simpa only [hfn] using! h
  rw [← leftIntegral_one_eq_rightIntegral_of_centered I _ y hcenter.1 hcenter.2]
  exact hleft j m hj hjN t ht x hx y hy

/-- Repeated hatted convolution from an arbitrary starting derivative on
level `k+q` down to level `k`. -/
theorem rightIntegral_levelStartDerivative_shift_eq {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (hAdjacent : ReflectedRightAdjacentDerivativeConvolution p)
    (hBounds : ReflectedStartDerivativeBounds p) (k : ℕ) (hk : 1 ≤ k)
    (r q : ℕ) (hqN : k+q ≤ N) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier) :
    EqOn (rightIntegral I q (levelStartDerivative p (k+q) (r+q) t x))
      (fun y => reflectedBridgeFactor C₀ N (k+q) k t * levelStartDerivative p k r t x y)
      I.carrier := by
  induction q with
  | zero => intro y _; simp [rightIntegral, reflectedBridgeFactor]
  | succ q ih =>
    have hj : 1 ≤ k+q := by omega
    have hjN : k+q < N := by omega
    have hf := hBounds (k+q+1) (r+q+1) (by omega) (by omega) t ht x hx
    have hg := hBounds (k+q) (r+q) hj (by omega) t ht x hx
    intro y hy
    have hs := rightIntegral_transfer_primitive_identity I
      (levelStartDerivative p (k+q+1) (r+q+1) t x) (levelStartDerivative p (k+q) (r+q) t x)
      hf.1 hf.2 hg.1 1 (-Real.exp (t * C₀.c N (k+q)))
      (hAdjacent (k+q) (r+q) hj hjN t ht x hx) (q+1) y hy
    simp only [reflectedDifferintegral, ite_eq_left (by omega : 1 ≤ q+1), Nat.add_sub_cancel] at hs
    rw [ih (by omega) hy] at hs
    rw [show k+(q+1) = k+q+1 by omega, reflectedBridgeFactor_succ C₀ N (k+q) k (by omega) t]
    simpa only [mul_assoc, Nat.add_assoc] using hs

/-- The scalar entry of (41) expressed using the common signed array's
terminal row, with the hatted order coming from the arrival column. -/
theorem reflectedDifferintegral_down_eq_topPrimitive {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (hAdjacent : ReflectedRightAdjacentDerivativeConvolution p)
    (hBounds : ReflectedStartDerivativeBounds p) (x : Fin N → ℝ) (i j : Fin N)
    (hx : x i ∈ I.carrier) (t : ℝ) (ht : 0 < t) (y : ℝ) (hy : y ∈ I.carrier) :
    reflectedDifferintegral .down I j.val i.val ((p i).density t (x i)) y =
      reflectedTransitionRowFactor C₀ N (i.val+1) t *
        rightIntegral I (N-(j.val+1)) (reflectedTopRowFunctions p t x i) y := by
  let k := i.val + 1
  let n := j.val + 1
  have hk : 1 ≤ k := by omega
  have hkN : k ≤ N := i.isLt
  have hnN : n ≤ N := j.isLt
  have hd : levelDensity p k = (p i).density := by
    unfold levelDensity
    rw [dite_eq_left ⟨hk, hkN⟩]
    rfl
  have hbase := rightIntegral_levelStartDerivative_shift_eq p hAdjacent hBounds k hk 0 (N-k)
    (by omega) t ht (x i) hx
  simp only [zero_add, Nat.add_sub_of_le hkN, levelStartDerivative, iteratedDeriv_zero, hd] at hbase
  have hf := hBounds N (N-k) (by omega) le_rfl t ht (x i) hx
  have hg := hBounds k 0 hk hkN t ht (x i) hx
  have hg0 : levelStartDerivative p k 0 t (x i) = (p i).density t (x i) := by
    funext z
    simp only [levelStartDerivative, hd, iteratedDeriv_zero]
  have h := rightIntegral_transfer_primitive_identity I _ _ hf.1 hf.2
    (by simpa only [hg0] using! hg.1)
    (N-k) (reflectedBridgeFactor C₀ N N k t) hbase (N-n) y hy
  have hord : reflectedDifferintegral .down I (N-k) (N-n) ((p i).density t (x i)) y =
      reflectedDifferintegral .down I j.val i.val ((p i).density t (x i)) y := by
    by_cases hji : j.val ≤ i.val
    · simp only [reflectedDifferintegral, ite_eq_left hji,
        ite_eq_left (show N-k ≤ N-n by dsimp [k, n]; omega)]
      rw [show N-n-(N-k) = i.val-j.val by dsimp [k,n]; omega]
    · simp only [reflectedDifferintegral, ite_eq_right hji,
        ite_eq_right (show ¬N-k ≤ N-n by dsimp [k,n]; omega)]
      rw [show N-k-(N-n) = j.val-i.val by dsimp [k,n]; omega]
  rw [hord] at h
  change _ = reflectedTransitionRowFactor C₀ N k t * rightIntegral I (N-n)
    (levelStartDerivative p N (N-k) t (x i)) y
  rw [h, ← mul_assoc, reflectedTransitionRowFactor_mul_bridge, one_mul]

/-- Proposition 4.6's hatted analogue of the top-primitive determinant in
(47), before reversing the order of its arrival columns. -/
theorem reflectedTransitionDeterminant_down_eq_topPrimitives {I : Interval}
    {C₀ : Coefficients} {N : ℕ} {p : LevelTransitions I C₀ N}
    (hAdjacent : ReflectedRightAdjacentDerivativeConvolution p) (hBounds : ReflectedStartDerivativeBounds p)
    (x y : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (hy : ∀ j, y j ∈ I.carrier)
    (t : ℝ) (ht : 0 < t) :
    reflectedTransitionDeterminant .down p t x y =
      (∏ i : Fin N, reflectedTransitionRowFactor C₀ N (i.val+1) t) *
        (Matrix.of (fun i j : Fin N => rightIntegral I (N-(j.val+1))
          (reflectedTopRowFunctions p t x i) (y j))).det := by
  let A := Matrix.of (fun i j : Fin N => rightIntegral I (N-(j.val+1)) (reflectedTopRowFunctions p t x i) (y j))
  rw [← Matrix.det_mul_column (fun i : Fin N => reflectedTransitionRowFactor C₀ N (i.val+1) t) A]
  unfold reflectedTransitionDeterminant
  congr 1
  ext i j
  exact reflectedDifferintegral_down_eq_topPrimitive p hAdjacent hBounds x i j (hx i) t ht (y j) (hy j)


/-- A free column in the left-edge integration uses a closed upper tail.
The signed primitive defined using a strict upper tail gives exactly the
same integral against Lebesgue measure. -/
theorem rightIntegral_one_eq_hattedPrimitiveOne (I : Interval) (f : ℝ → ℝ) (y : ℝ) :
    rightIntegral I 1 f y = hattedPrimitiveOne I f y := by
  rw [hattedPrimitiveOne_eq_neg_upperTail, upperTailIntegral, integral_Ici_eq_integral_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_comm (Ioi y) I.carrier]
  simp [rightIntegral]

/-- Exact signature of reversing all `N` columns, obtained by counting the
`j` preceding columns of each column `j`. -/
theorem sign_fin_reverse (N : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin N)).sign = (-1 : ℤˣ)^(N*(N-1)/2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  calc
    _ = ∏ j : Fin N, (-1 : ℤˣ)^j.val := by
      apply Finset.prod_congr rfl
      intro j _
      rw [← Fin.card_Iio j, ← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      have hij : i < j := Finset.mem_Iio.mp hi
      simp [Fin.revPerm_apply, Fin.rev_lt_rev, not_lt_of_ge hij.le]
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]

/-- The reversal of the top-level integration variables in (49)–(50).
This identity applies to an arbitrary real matrix before or after integration. -/
theorem det_reverse_columns (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    (A.submatrix id (Fin.revPerm : Equiv.Perm (Fin N))).det =
      (-1 : ℝ)^(N*(N-1)/2) * A.det := by
  simpa only [sign_fin_reverse, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one, zsmul_eq_mul] using
      Matrix.det_permute' (Fin.revPerm : Equiv.Perm (Fin N)) A

/-- Reversing the arrival columns cancels the triangular sign in the
product of the transition row factors. The only scalar left outside the
hatted determinant is the exponential in (45). -/
theorem reflectedTransitionDeterminant_down_eq_reversedTopPrimitives {I : Interval}
    {C₀ : Coefficients} {N : ℕ} {p : LevelTransitions I C₀ N}
    (hAdjacent : ReflectedRightAdjacentDerivativeConvolution p) (hBounds : ReflectedStartDerivativeBounds p)
    (x y : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (hy : ∀ j, y j ∈ I.carrier)
    (t : ℝ) (ht : 0 < t) :
    reflectedTransitionDeterminant .down p t x y =
      Real.exp (-(t * ∑ k ∈ Finset.Ico 1 N, (k : ℝ) * C₀.c N k)) *
        (Matrix.of (fun i j : Fin N => rightIntegral I j.val
          (reflectedTopRowFunctions p t x i) (y j.rev))).det := by
  rw [reflectedTransitionDeterminant_down_eq_topPrimitives hAdjacent hBounds x y hx hy t ht,
    prod_reflectedTransitionRowFactor]
  let A := Matrix.of (fun i j : Fin N => rightIntegral I (N-(j.val+1))
    (reflectedTopRowFunctions p t x i) (y j))
  have hind (j : Fin N) : N-(j.rev.val+1) = j.val := by
    rw [Fin.val_rev]
    omega
  have hr' : (Matrix.of (fun i j : Fin N => rightIntegral I j.val
      (reflectedTopRowFunctions p t x i) (y j.rev))).det = (-1 : ℝ)^(N*(N-1)/2) * A.det := by
    have hm : A.submatrix id (Fin.revPerm : Equiv.Perm (Fin N)) = Matrix.of
        (fun i j : Fin N => rightIntegral I j.val (reflectedTopRowFunctions p t x i) (y j.rev)) := by
      ext i j
      change rightIntegral I (N-(j.rev.val+1)) (reflectedTopRowFunctions p t x i) (y j.rev) = _
      rw [hind]
      rfl
    simpa only [hm] using det_reverse_columns N A
  rw [hr']
  dsimp [A]
  ring

/-- Extracting the signs of the upper-tail primitives gives exactly the
unsigned iterated-integration coefficient preceding (49), with the
arrival columns still in their original edge order. -/
theorem reflectedTransitionDeterminant_down_eq_unsignedTopPrimitives {I : Interval}
    {C₀ : Coefficients} {N : ℕ} {p : LevelTransitions I C₀ N}
    (hAdjacent : ReflectedRightAdjacentDerivativeConvolution p) (hBounds : ReflectedStartDerivativeBounds p)
    (x y : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (hy : ∀ j, y j ∈ I.carrier)
    (t : ℝ) (ht : 0 < t) :
    reflectedTransitionDeterminant .down p t x y =
      Real.exp (-(t * ∑ k ∈ Finset.Ico 1 N, (k : ℝ) * C₀.c N k)) *
        (Matrix.of (fun i j : Fin N => leftIntegral I.mirror (N-(j.val+1))
          (fun z => reflectedTopRowFunctions p t x i (-z)) (-y j))).det := by
  let A := Matrix.of fun i j : Fin N => leftIntegral I.mirror (N-(j.val+1))
    (fun z => reflectedTopRowFunctions p t x i (-z)) (-y j)
  let s := fun j : Fin N => (-1:ℝ)^(N-(j.val+1))
  have hs : (∏ j, s j) = (-1:ℝ)^(N*(N-1)/2) := by
    unfold s
    rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun j => N-(j+1)), ← Finset.sum_range_id]
    congr 1
    calc
      _ = ∑ j ∈ Finset.range N, (N - 1 - j) := Finset.sum_congr rfl (fun _ _ => by omega)
      _ = _ := Finset.sum_range_reflect (fun j : ℕ => j) N
  have he : (Matrix.of fun i j : Fin N => rightIntegral I (N-(j.val+1))
      (reflectedTopRowFunctions p t x i) (y j)) = Matrix.of fun i j => s j * A i j := by
    ext i j
    exact rightIntegral_eq_mirror_leftIntegral I _ _ _
  rw [reflectedTransitionDeterminant_down_eq_topPrimitives hAdjacent hBounds x y hx hy t ht,
    prod_reflectedTransitionRowFactor, he, Matrix.det_mul_row s A, hs]
  change _ = _ * A.det
  ring_nf
  simp

/-- Scalar analytic inputs for the hatted left-edge determinant. Local
domination yields the differentiated lower step, while polynomial exchange
with the constant test supplies centering of every starting derivative. -/
theorem reflectedTransitionDeterminant_down_eq_reversedTopPrimitives_of_localDomination {I : Interval}
    {C₀ : Coefficients} {N : ℕ} {p : LevelTransitions I C₀ N}
    (hAdjacent : ReflectedAdjacentKernelIdentity p) (hBounds : ReflectedStartDerivativeBounds p)
    (hLocal : ReflectedLeftIntegralLocalDomination p)
    (hEx : ∀ i : Fin N, PolynomialDensityDerivativeExchange I (C₀.atLevel N (i.val+1)) (p i))
    (x y : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (hy : ∀ j, y j ∈ I.carrier)
    (t : ℝ) (ht : 0 < t) :
    reflectedTransitionDeterminant .down p t x y =
      Real.exp (-(t * ∑ k ∈ Finset.Ico 1 N, (k : ℝ) * C₀.c N k)) *
        (Matrix.of (fun i j : Fin N => rightIntegral I j.val
          (reflectedTopRowFunctions p t x i) (y j.rev))).det :=
  reflectedTransitionDeterminant_down_eq_reversedTopPrimitives
    (reflectedRightAdjacentDerivativeConvolution_of_left
      (reflectedAdjacentDerivativeConvolution_of_identity p hAdjacent
        (reflectedLeftIntegralDerivativeExchange_of_localDomination p hBounds hLocal)) hEx)
    hBounds x y hx hy t ht


end
end ExactSolIPS
