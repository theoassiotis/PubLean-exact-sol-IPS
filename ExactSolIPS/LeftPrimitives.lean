module

public import ExactSolIPS.ReflectedKernelReduction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

open MeasureTheory Polynomial Filter Set
open scoped BigOperators Topology ContDiff

namespace ExactSolIPS
noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Equation (12) for `m=1`, as an ordinary lower-tail integral of the zero extension. -/
theorem leftIntegral_one_eq_Iio (I : Interval) (f : ℝ → ℝ) (x : ℝ) :
    leftIntegral I 1 f x = ∫ y in Iio x, I.carrier.indicator f y := by
  have hPoint : (fun y : ℝ => leftIntegralKernel 1 x y * f y) = (Iio x).indicator f := by
    funext y
    by_cases hy : y < x <;> simp [leftIntegralKernel, hy]
  simp only [leftIntegral, Nat.one_ne_zero, ite_false]
  rw [hPoint, integral_indicator measurableSet_Iio,
    integral_indicator I.measurableSet_carrier]
  simp only [Measure.restrict_restrict measurableSet_Iio,
    Measure.restrict_restrict I.measurableSet_carrier, inter_comm]

/-- Tail integrability of a function on the source interval gives tail integrability
of its zero extension. No integrability at the opposite infinite endpoint is required. -/
theorem zeroExtension_integrableOn_Iio (I : Interval) (f : ℝ → ℝ) (b : ℝ)
    (hf : IntegrableOn f (I.carrier ∩ Iio b) volume) :
    IntegrableOn (I.carrier.indicator f) (Iio b) volume := by
  change Integrable (I.carrier.indicator f) (volume.restrict (Iio b))
  rw [integrable_indicator_iff I.measurableSet_carrier]
  simpa only [IntegrableOn, Measure.restrict_restrict I.measurableSet_carrier, inter_comm] using hf

/-- Actual FTC for the first left primitive, using an integrable lower tail
and continuity at the interior differentiation point. -/
theorem hasDerivAt_leftIntegral_one (I : Interval) (f : ℝ → ℝ) (x b : ℝ)
    (hx : x ∈ I.carrier) (hxb : x < b)
    (hTail : IntegrableOn f (I.carrier ∩ Iio b) volume) (hCont : ContinuousAt f x) :
    HasDerivAt (leftIntegral I 1 f) (f x) x := by
  let g := I.carrier.indicator f
  have hg : IntegrableOn g (Iio b) volume := zeroExtension_integrableOn_Iio I f b hTail
  have hgx : IntegrableOn g (Iio x) volume := hg.mono_set (Iio_subset_Iio (le_of_lt hxb))
  have hgLocal : g =ᶠ[𝓝 x] f := by
    filter_upwards [I.isOpen_carrier.mem_nhds hx] with u hu
    simp [g, hu]
  have hgCont : ContinuousAt g x := hCont.congr hgLocal.symm
  have hMeas : StronglyMeasurableAtFilter g (𝓝 x) volume :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hg.aestronglyMeasurable (Iio_mem_nhds hxb)
  have hFTC := intervalIntegral.integral_hasDerivAt_right
    (IntervalIntegrable.refl (f := g) (μ := volume) (a := x)) hMeas hgCont
  have hD : HasDerivAt
      (fun u : ℝ => (∫ y in Iio x, g y) + ∫ y in x..u, g y) (f x) x := by
    simpa [g, hx] using hFTC.const_add (∫ y in Iio x, g y)
  apply hD.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hxb] with u hu
  rw [leftIntegral_one_eq_Iio]
  have hsub := intervalIntegral.integral_Iio_sub_Iio'
    (hg.mono_set (Iio_subset_Iio (le_of_lt hu))) hgx
  linarith [hsub]

/-- The actual first-order FTC under global integrability on the source interval. -/
theorem hasDerivAt_leftIntegral_one_of_integrable (I : Interval) (f : ℝ → ℝ)
    (hf : IntegrableOn f I.carrier volume) (x : ℝ) (hx : x ∈ I.carrier)
    (hCont : ContinuousAt f x) : HasDerivAt (leftIntegral I 1 f) (f x) x :=
  hasDerivAt_leftIntegral_one I f x (x + 1) hx (by linarith)
    (hf.mono_set inter_subset_left) hCont

/-- Polynomial-weight integrability, the scalar moment input used for (12). -/
def PolynomialWeightIntegrable (I : Interval) (f : ℝ → ℝ) : Prop :=
  ∀ d : ℕ, IntegrableOn (fun y : ℝ => y ^ d * f y) I.carrier volume

/-- Monomial moment bounds integrate every polynomial weight. -/
theorem PolynomialWeightIntegrable.polynomial_mul {I : Interval} {f : ℝ → ℝ}
    (hMoments : PolynomialWeightIntegrable I f) (q : Polynomial ℝ) :
    IntegrableOn (fun y : ℝ => q.eval y * f y) I.carrier volume := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add, add_mul] using! hp.add hq
  | monomial d a =>
    simpa only [eval_monomial, mul_assoc] using! (hMoments d).const_mul a

/-- The explicit kernel integrand in (12) is absolutely integrable under the
source polynomial moment assumption, for every fixed endpoint and every order. -/
theorem PolynomialWeightIntegrable.leftIntegral_integrand {I : Interval} {f : ℝ → ℝ}
    (hMoments : PolynomialWeightIntegrable I f) (k : ℕ) (x : ℝ) :
    IntegrableOn (fun y : ℝ => leftIntegralKernel k x y * f y) I.carrier volume := by
  have hp := hMoments.polynomial_mul
    (C (1 / ((k - 1).factorial : ℝ)) * (C x - X) ^ (k - 1))
  have hi := hp.indicator (measurableSet_Iio (a := x))
  convert hi using 1
  ext y
  by_cases hy : y < x
  · simp [leftIntegralKernel, hy, div_eq_mul_inv, mul_comm]
  · simp [leftIntegralKernel, hy]

/-- First-order FTC with exactly the polynomial-weight integrability input and
local continuity needed for the scalar diffusion application. -/
theorem hasDerivAt_leftIntegral_one_of_moments (I : Interval) (f : ℝ → ℝ)
    (hMoments : PolynomialWeightIntegrable I f) (x : ℝ) (hx : x ∈ I.carrier)
    (hCont : ContinuousAt f x) : HasDerivAt (leftIntegral I 1 f) (f x) x := by
  apply hasDerivAt_leftIntegral_one_of_integrable I f _ x hx hCont
  simpa using hMoments 0

/-- The exact convolution/Fubini obligations for successive source left primitives.
The lower-tail bound is local in its upper cutoff, so growing primitives on an
unbounded right interval do not acquire a false global L¹ requirement. -/
structure LeftPrimitiveFubini (I : Interval) (f : ℝ → ℝ) : Prop where
  lowerTail : ∀ (k : ℕ) (x : ℝ), x ∈ I.carrier → ∃ b : ℝ, x < b ∧
    IntegrableOn (leftIntegral I k f) (I.carrier ∩ Iio b) volume
  composition : ∀ (k : ℕ) (y : ℝ), y ∈ I.carrier →
    leftIntegral I (k + 1) f y = leftIntegral I 1 (leftIntegral I k f) y

/-- General primitive FTC, consuming only the explicit convolution/tail input
and continuity of the preceding primitive. -/
theorem hasDerivAt_leftIntegral_succ_of_Fubini (I : Interval) (f : ℝ → ℝ)
    (hFubini : LeftPrimitiveFubini I f) (k : ℕ)
    (hCont : ContinuousOn (leftIntegral I k f) I.carrier) (x : ℝ) (hx : x ∈ I.carrier) :
    HasDerivAt (leftIntegral I (k + 1) f) (leftIntegral I k f x) x := by
  obtain ⟨b, hxb, hTail⟩ := hFubini.lowerTail k x hx
  have h := hasDerivAt_leftIntegral_one I (leftIntegral I k f) x b hx hxb hTail
    (hCont.continuousAt (I.isOpen_carrier.mem_nhds hx))
  apply h.congr_of_eventuallyEq
  filter_upwards [I.isOpen_carrier.mem_nhds hx] with y hy
  exact hFubini.composition k y hy

/-- All successive primitives are continuous on the source interval. -/
theorem continuousOn_leftIntegral_of_Fubini (I : Interval) (f : ℝ → ℝ)
    (hFubini : LeftPrimitiveFubini I f) (hCont : ContinuousOn f I.carrier) (k : ℕ) :
    ContinuousOn (leftIntegral I k f) I.carrier := by
  induction k with
  | zero => simpa [leftIntegral] using! hCont
  | succ k ih =>
    intro x hx
    exact (hasDerivAt_leftIntegral_succ_of_Fubini I f hFubini k ih x hx).continuousAt.continuousWithinAt

/-- The named derivative tower from the kernel reduction is a consequence of
actual FTC and the explicit convolution/Fubini package. -/
theorem leftPrimitiveDerivativeTower_of_Fubini (I : Interval) (f : ℝ → ℝ)
    (hFubini : LeftPrimitiveFubini I f) (hCont : ContinuousOn f I.carrier) :
    LeftPrimitiveDerivativeTower I f := by
  intro k hk x hx
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using! hasDerivAt_leftIntegral_succ_of_Fubini I f hFubini j
    (continuousOn_leftIntegral_of_Fubini I f hFubini hCont j) x hx

/-- Local smoothness propagates to all left primitives once their actual FTC
tower is known. This supplies every finite-sum regularity premise in §4.2. -/
theorem contDiffOn_leftIntegral_of_tower (I : Interval) (f : ℝ → ℝ)
    (hTower : LeftPrimitiveDerivativeTower I f) (hSmooth : ContDiffOn ℝ ∞ f I.carrier)
    (k : ℕ) : ContDiffOn ℝ ∞ (leftIntegral I k f) I.carrier := by
  induction k with
  | zero => simpa [leftIntegral] using! hSmooth
  | succ k ih =>
    rw [contDiffOn_infty_iff_deriv_of_isOpen I.isOpen_carrier]
    refine ⟨?_, ?_⟩
    · intro x hx
      exact (hTower (k + 1) (by omega) x hx).differentiableAt.differentiableWithinAt
    · apply ih.congr
      intro x hx
      simpa only [Nat.add_sub_cancel] using (hTower (k + 1) (by omega) x hx).deriv

/-- Pointwise finite-order regularity used by the kernel formula. -/
theorem contDiffAt_leftIntegral_of_Fubini (I : Interval) (f : ℝ → ℝ)
    (hFubini : LeftPrimitiveFubini I f) (hSmooth : ContDiffOn ℝ ∞ f I.carrier)
    (k m : ℕ) (x : ℝ) (hx : x ∈ I.carrier) :
    ContDiffAt ℝ (m : ℕ) (leftIntegral I k f) x := by
  have h := contDiffOn_leftIntegral_of_tower I f
    (leftPrimitiveDerivativeTower_of_Fubini I f hFubini hSmooth.continuousOn) hSmooth k
  exact (h.of_le (by simp)).contDiffAt (I.isOpen_carrier.mem_nhds hx)

/-- Smoothness in the terminal coordinate comes from the actual scalar kernel's
joint interior smoothness; no extra scalar regularity hypothesis is introduced. -/
theorem ScalarTransitions.contDiffOn_density_right {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier) :
    ContDiffOn ℝ ∞ (p.density t x) I.carrier := by
  have h := (p.smooth t ht).comp
    (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => And.intro hx hy)
  exact h

/-- The level-indexed terminal density has the same proved interior smoothness. -/
theorem levelDensity_contDiffOn_right {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (k : ℕ) (hk : 0 < k) (hkN : k ≤ N)
    (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier) :
    ContDiffOn ℝ ∞ (levelDensity p k t x) I.carrier := by
  simpa only [levelDensity, dite_eq_left (And.intro hk hkN)] using
    (p ⟨k - 1, by omega⟩).contDiffOn_density_right t ht x hx

/-- The finite-sum smoothness input in §4.2 follows from the derivative towers
and the actual transition model's smoothness. -/
theorem reflectedBiorthogonalKernel_eq_reflectedKernel_of_towers
    {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (hRepresentation : ReflectedPsi62Representation p)
    (x : Fin N → ℝ) (hNodes : ∀ a, x a ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (u v : Fin N × ℝ) (hu : u.2 ∈ I.carrier)
    (hTower : ∀ k ∈ Finset.Icc 1 (v.1.val + 1),
      LeftPrimitiveDerivativeTower I (levelDensity p k t (particle x k))) :
    reflectedBiorthogonalKernel p x t u v = reflectedKernel p x t u v := by
  apply reflectedBiorthogonalKernel_eq_reflectedKernel p hRepresentation x hNodes t ht u v hu hTower
  intro k hk
  have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  have hkN : k ≤ N := by have := (Finset.mem_Icc.mp hk).2; omega
  have hx : particle x k ∈ I.carrier := by
    simp only [particle, dite_eq_left (And.intro hk0 hkN)]
    exact hNodes _
  have hSmooth := levelDensity_contDiffOn_right p k hk0 hkN t ht (particle x k) hx
  exact ((contDiffOn_leftIntegral_of_tower I _ (hTower k hk) hSmooth k).of_le (by simp)).contDiffAt
    (I.isOpen_carrier.mem_nhds hu)

/-- Kernel reduction with both FTC and finite-sum regularity obtained from the
explicit convolution/tail package and the actual scalar transition kernels. -/
theorem reflectedBiorthogonalKernel_eq_reflectedKernel_of_Fubini
    {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (hRepresentation : ReflectedPsi62Representation p)
    (x : Fin N → ℝ) (hNodes : ∀ a, x a ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (u v : Fin N × ℝ) (hu : u.2 ∈ I.carrier)
    (hFubini : ∀ k ∈ Finset.Icc 1 (v.1.val + 1),
      LeftPrimitiveFubini I (levelDensity p k t (particle x k))) :
    reflectedBiorthogonalKernel p x t u v = reflectedKernel p x t u v := by
  apply reflectedBiorthogonalKernel_eq_reflectedKernel_of_towers
    p hRepresentation x hNodes t ht u v hu
  intro k hk
  have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  have hkN : k ≤ N := by have := (Finset.mem_Icc.mp hk).2; omega
  have hx : particle x k ∈ I.carrier := by
    simp only [particle, dite_eq_left (And.intro hk0 hkN)]
    exact hNodes _
  exact leftPrimitiveDerivativeTower_of_Fubini I _ (hFubini k hk)
    (levelDensity_contDiffOn_right p k hk0 hkN t ht (particle x k) hx).continuousOn

/- The analytic obligations discharged in `LeftPrimitiveFubini.lean` for obtaining
`LeftPrimitiveFubini` solely from `PolynomialWeightIntegrable` are the actual two-integral Fubini identity
on `y<z<x` and the local tail bound

  ∫_{I∩(-∞,b)} |leftIntegral I k f(z)| dz
    ≤ (1/k!) ∫_{I∩(-∞,b)} (b-y)^k |f(y)| dy.

The right-hand side is finite by the polynomial-weight assumption. No global
integrability of a primitive at an unbounded right endpoint is asserted.
The first-order FTC and fixed-endpoint kernel integrability above are proved
without those composition/tail inputs; the following module proves them. -/

end
end ExactSolIPS
