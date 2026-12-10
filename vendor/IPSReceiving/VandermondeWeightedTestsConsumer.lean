import VandermondeGeneratorConsumer
import InterlacingDiffusions.Analysis.C12LocalJets

open ExactSolIPS Set InterlacingDiffusions.Analysis
open scoped BigOperators ContDiff

noncomputable section

namespace ExactSolIPS

/-- The real independent-particle generator used by the compact Itô tests. -/
def realVectorGenerator {N : ℕ} (C : Coefficients) (f : (Fin N → ℝ) → ℝ)
    (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (C.a (x i) * deriv (deriv (coordinateSection f x i)) (x i) +
    C.b (x i) * deriv (coordinateSection f x i) (x i))

/-- The real generator with the literal repulsive drift of (25). -/
def realRepulsiveGenerator {N : ℕ} (C : Coefficients) (f : (Fin N → ℝ) → ℝ)
    (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (C.a (x i) * deriv (deriv (coordinateSection f x i)) (x i) +
    repulsiveDrift C i x * deriv (coordinateSection f x i) (x i))

private theorem deriv_ofReal_fun {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    deriv (fun t => (f t : ℂ)) = fun t => ((deriv f t : ℝ) : ℂ) := by
  funext t
  have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hf t).hasDerivAt
  simpa only [Function.comp_def,Complex.ofRealCLM_apply] using hd.deriv

private theorem coordinateSection_real_derivatives {N : ℕ} {f : (Fin N → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : Fin N → ℝ) (i : Fin N) :
    deriv (coordinateSection (fun y => (f y : ℂ)) x i) (x i) =
        ((deriv (coordinateSection f x i) (x i) : ℝ) : ℂ) ∧
      deriv (deriv (coordinateSection (fun y => (f y : ℂ)) x i)) (x i) =
        ((deriv (deriv (coordinateSection f x i)) (x i) : ℝ) : ℂ) := by
  let F := coordinateSection f x i
  have hF := contDiff_coordinateSection hf x i
  have he : coordinateSection (fun y => (f y : ℂ)) x i = fun t => (F t : ℂ) := rfl
  rw [he, deriv_ofReal_fun (hF.differentiable (by decide)), deriv_ofReal_fun hF.differentiable_deriv_two]
  exact ⟨rfl,rfl⟩

theorem realVectorGenerator_ofReal {N : ℕ} (C : Coefficients)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (x : Fin N → ℝ) :
    vectorGenerator C (fun y => (f y : ℂ)) x = (realVectorGenerator C f x : ℂ) := by
  unfold vectorGenerator realVectorGenerator
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [(coordinateSection_real_derivatives hf x i).1,(coordinateSection_real_derivatives hf x i).2]

/-- The generator identity for real tests, in a form that can be passed
directly to the original Brownian compact-prefix Itô formula. -/
theorem realVectorGenerator_vandermonde_mul {N : ℕ} (C : Coefficients)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {x : Fin N → ℝ} (hx : StrictMono x) :
    realVectorGenerator C (fun y => vandermonde y * f y) x =
      vandermonde x * (vandermondeEigenvalue C N * f x + realRepulsiveGenerator C f x) := by
  let V (y : Fin N → ℝ) := vandermonde y
  let g (y : Fin N → ℝ) := (f y : ℂ)
  have hV : ContDiff ℝ 2 V := contDiff_vandermonde_generator 2
  have hG : ContDiff ℝ 2 g := Complex.ofRealCLM.contDiff.comp hf
  have h := vectorGenerator_mul_vandermonde C hG hx
  have he : ((fun y => (V y : ℂ)) * g) = fun y => ((V y * f y : ℝ) : ℂ) := by
    funext y
    simp only [Pi.mul_apply,Complex.ofReal_mul,g]
  change vectorGenerator C ((fun y => (V y : ℂ)) * g) x = _ at h
  rw [he,realVectorGenerator_ofReal C (hV.mul hf)] at h
  apply Complex.ofReal_injective
  unfold realRepulsiveGenerator
  push_cast
  simpa only [g, (coordinateSection_real_derivatives hf x _).1,
    (coordinateSection_real_derivatives hf x _).2] using h

private theorem realVectorGenerator_const_mul {N : ℕ} (C : Coefficients) (e : ℝ)
    (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    realVectorGenerator C (fun y => e * f y) x = e * realVectorGenerator C f x := by
  unfold realVectorGenerator coordinateSection
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [deriv_const_mul_field', deriv_const_mul_field]
  ring

/-- The Vandermonde likelihood numerator in the finite-horizon tilt. -/
def weightedVandermondeTest {N : ℕ} (C : Coefficients) (f : (Fin N → ℝ) → ℝ)
    (t : ℝ) (x : Fin N → ℝ) : ℝ :=
  Real.exp (-t * vandermondeEigenvalue C N) * (vandermonde x * f x)

/-- Including the time derivative of the likelihood cancels the eigenvalue
term exactly. This is the generator side of the stopped tilted test. -/
theorem weightedVandermondeTest_time_add_generator {N : ℕ} (C : Coefficients)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {x : Fin N → ℝ} (hx : StrictMono x)
    (t : ℝ) :
    deriv (fun u => weightedVandermondeTest C f u x) t +
        realVectorGenerator C (weightedVandermondeTest C f t) x =
      weightedVandermondeTest C (realRepulsiveGenerator C f) t x := by
  have hn (u : ℝ) : HasDerivAt (fun r : ℝ => -r * vandermondeEigenvalue C N)
      (-vandermondeEigenvalue C N) u := by
    simpa only [Pi.neg_apply,id_eq,neg_one_mul] using
      ((hasDerivAt_id u).neg).mul_const (vandermondeEigenvalue C N)
  have hd := ((hn t).exp.mul_const (vandermonde x*f x)).deriv
  unfold weightedVandermondeTest
  rw [hd,realVectorGenerator_const_mul,realVectorGenerator_vandermonde_mul C hf hx]
  ring

private theorem coordinateSection_second_deriv_eq_hessian {N : ℕ}
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (x : Fin N → ℝ) (i : Fin N) :
    deriv (deriv (coordinateSection f x i)) (x i) =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single i 1) := by
  let e : Fin N → ℝ := Pi.single i 1
  let g (y : Fin N → ℝ) := fderiv ℝ f y e
  have hF := hf.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hLine : deriv (coordinateSection f x i) = coordinateSection g x i := by
    funext u
    let y := Function.update x i u
    have hCoord : coordinateSection f y i = coordinateSection f x i := by
      funext s
      simp [coordinateSection,y,Function.update_idem]
    have hy : y i = u := Function.update_self _ _ _
    have hD := (hasDerivAt_coordinateSection (hF y) i).deriv
    rwa [hCoord,hy] at hD
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)) x
  have hG := hd.hasFDerivAt.clm_apply (hasFDerivAt_const e x)
  have hG' : HasFDerivAt g ((fderiv ℝ (fderiv ℝ f) x).flip e) x := by
    simpa only [g, ContinuousLinearMap.comp_zero, add_zero, zero_add] using hG
  rw [hLine,(hasDerivAt_coordinateSection hG'.differentiableAt i).deriv,hG'.fderiv]
  rfl

/-- The timed Vandermonde test has the genuine joint jets used by the
compact Itô source theorem. A smaller chart is obtained by restriction. -/
def weightedVandermondeJets {N : ℕ} (C : Coefficients) {f : (Fin N → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) : C12JetsOn univ (weightedVandermondeTest C f) :=
  (C12Jets.of_contDiff (show ContDiff ℝ ∞ (Function.uncurry (weightedVandermondeTest C f)) by
    have hV : ContDiff ℝ ∞ (vandermonde : (Fin N → ℝ) → ℝ) := contDiff_vandermonde_generator ∞
    unfold Function.uncurry weightedVandermondeTest
    fun_prop)).on univ

                                                                    
                                                               
theorem weightedVandermondeJets_generator {N : ℕ} (C : Coefficients)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) {x : Fin N → ℝ} (hx : StrictMono x) (t : ℝ) :
    let J := weightedVandermondeJets C hf
    J.time t x + (∑ i : Fin N, (C.a (x i) * J.secondPartial i i t x + C.b (x i) * J.partial i t x)) =
      weightedVandermondeTest C (realRepulsiveGenerator C f) t x := by
  intro J
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by simp
  have hS : ContDiff ℝ 2 (weightedVandermondeTest C f t) := by
    have hV : ContDiff ℝ 2 (vandermonde : (Fin N → ℝ) → ℝ) := contDiff_vandermonde_generator 2
    exact contDiff_const.mul (hV.mul (hf.of_le h2))
  have hX : (t,x) ∈ (univ : Set (ℝ × (Fin N → ℝ))) := mem_univ _
  rw [J.time_eq_deriv hX, ← weightedVandermondeTest_time_add_generator C (hf.of_le h2) hx t]
  congr 1
  unfold realVectorGenerator
  apply Finset.sum_congr rfl
  intro i _
  have hFirst := (hasDerivAt_coordinateSection (hS.differentiable (by decide) x) i).deriv
  have hSecond := coordinateSection_second_deriv_eq_hessian hS x i
  simp only [C12JetsOn.secondPartial,C12JetsOn.«partial»,J.space_eq_fderiv hX,
    J.hessian_eq_fderiv isOpen_univ hX,hFirst,hSecond]

#print axioms realVectorGenerator_vandermonde_mul
#print axioms weightedVandermondeTest_time_add_generator
#print axioms weightedVandermondeJets_generator

end ExactSolIPS
