module

public import InterlacingDiffusions.Analysis.ScalarLamperti
public import InterlacingDiffusions.Analysis.ScalarDiffusionC2Extension

/-! The inverse of the physical Lamperti change of variables on its
actual interior image, with C² extensions on compact charts. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
namespace InterlacingDiffusions

/-- The inverse on the image of the original state interval. -/
def scalarLampertiInverse (a : ℝ → ℝ) (I : Set ℝ) (c : ℝ) : ℝ → ℝ :=
  Function.invFunOn (scalarLampertiPrimitive a c) I

namespace ScalarDiffusionRegularOn
variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

theorem lampertiPrimitive_strictMonoOn {c : ℝ} (hc : c ∈ I) :
    StrictMonoOn (scalarLampertiPrimitive a c) I := by
  apply strictMonoOn_of_deriv_pos R.ordConnected.convex
    (R.lampertiPrimitive_contDiffOn hc).continuousOn
  intro x hx
  rw [(R.hasDerivAt_lampertiPrimitive hc (interior_subset hx)).deriv]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive x (interior_subset hx))))

theorem lampertiInverse_lamperti {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) :
    scalarLampertiInverse a I c (scalarLampertiPrimitive a c x) = x :=
  (R.lampertiPrimitive_strictMonoOn hc).injOn.leftInvOn_invFunOn hx

private theorem lampertiInverse_local {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ 2 g (scalarLampertiPrimitive a c x) ∧
      (∀ᶠ y in 𝓝 (scalarLampertiPrimitive a c x),
        scalarLampertiPrimitive a c (g y) = y ∧ g y ∈ I ∧
          scalarLampertiInverse a I c y = g y) := by
  let f := scalarLampertiPrimitive a c
  have hf : ContDiffAt ℝ 2 f x :=
    (R.lampertiPrimitive_contDiffOn hc).contDiffAt (R.isOpen.mem_nhds hx)
  have hd : scalarLampertiSlope a x ≠ 0 :=
    (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive x hx)))).ne'
  have hD := (R.hasDerivAt_lampertiPrimitive hc hx).hasFDerivAt_equiv hd
  let g := hf.localInverse hD (by norm_num)
  have hg : ContDiffAt ℝ 2 g (f x) := hf.to_localInverse hD (by norm_num)
  have hright : ∀ᶠ y in 𝓝 (f x), f (g y) = y :=
    (hf.hasStrictFDerivAt' hD (by norm_num)).eventually_right_inverse
  have hgx : g (f x) = x := hf.localInverse_apply_image hD (by norm_num)
  have hmem : ∀ᶠ y in 𝓝 (f x), g y ∈ I := by
    apply hg.continuousAt.preimage_mem_nhds
    rw [hgx]
    exact R.isOpen.mem_nhds hx
  refine ⟨g, hg, ?_⟩
  filter_upwards [hright, hmem] with y hy hyI
  exact ⟨hy, hyI, (congrArg _ hy.symm).trans (R.lampertiInverse_lamperti hc hyI)⟩

theorem lampertiImage_isOpen {c : ℝ} (hc : c ∈ I) :
    IsOpen (scalarLampertiPrimitive a c '' I) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨g, _, he⟩ := R.lampertiInverse_local hc hx
  filter_upwards [he] with y hy
  exact ⟨g y, hy.2.1, hy.1⟩

theorem lampertiInverse_contDiffOn {c : ℝ} (hc : c ∈ I) :
    ContDiffOn ℝ 2 (scalarLampertiInverse a I c) (scalarLampertiPrimitive a c '' I) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨g, hg, he⟩ := R.lampertiInverse_local hc hx
  exact (hg.congr_of_eventuallyEq (he.mono fun _ h => h.2.2)).contDiffWithinAt

/-- The inverse derivative in unit-noise coordinates is the original
noise coefficient, evaluated at the physical point. -/
theorem hasDerivAt_lampertiInverse_image {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) :
    HasDerivAt (scalarLampertiInverse a I c) (Real.sqrt (2*a x)) (scalarLampertiPrimitive a c x) := by
  have hx' : scalarLampertiPrimitive a c x ∈ scalarLampertiPrimitive a c '' I := ⟨x,hx,rfl⟩
  have hC := (R.lampertiInverse_contDiffOn hc).continuousOn.continuousAt
    ((R.lampertiImage_isOpen hc).mem_nhds hx')
  have hD := R.hasDerivAt_lampertiPrimitive hc hx
  have hD₀ : scalarLampertiSlope a x ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive x hx))).ne'
  have hD' : HasDerivAt (scalarLampertiPrimitive a c) (scalarLampertiSlope a x)
      (scalarLampertiInverse a I c (scalarLampertiPrimitive a c x)) := by
    rwa [R.lampertiInverse_lamperti hc hx]
  have e := HasDerivAt.of_local_left_inverse hC hD' hD₀ (by
    filter_upwards [(R.lampertiImage_isOpen hc).mem_nhds hx'] with z hz
    exact Function.invFunOn_eq hz)
  simpa only [scalarLampertiSlope,inv_inv] using e

/-- The physical coordinate recovered from the unit-noise chart has the
original drift under the unit-noise generator. -/
theorem lampertiInverse_generator_image {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) :
    scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) x *
        deriv (scalarLampertiInverse a I c) (scalarLampertiPrimitive a c x) +
      (1/2 : ℝ)*deriv (deriv (scalarLampertiInverse a I c)) (scalarLampertiPrimitive a c x) = b x := by
  let f := scalarLampertiPrimitive a c
  let g := scalarLampertiInverse a I c
  have hfy : f x ∈ f '' I := ⟨x,hx,rfl⟩
  have hf1 : HasDerivAt f (deriv f x) x :=
    (R.hasDerivAt_lampertiPrimitive hc hx).differentiableAt.hasDerivAt
  have hf2 : HasDerivAt (deriv f) (deriv (deriv f) x) x := by
    apply DifferentiableAt.hasDerivAt
    exact ((R.lampertiPrimitive_contDiffOn hc).contDiffAt (R.isOpen.mem_nhds hx)).derivWithin
      (m := 1) (by norm_num) |>.differentiableAt (by norm_num)
  have hg2 : HasDerivAt (deriv g) (deriv (deriv g) (f x)) (f x) := by
    apply DifferentiableAt.hasDerivAt
    exact ((R.lampertiInverse_contDiffOn hc).contDiffAt ((R.lampertiImage_isOpen hc).mem_nhds hfy)).derivWithin
      (m := 1) (by norm_num) |>.differentiableAt (by norm_num)
  have hProd := (hg2.comp x hf1).mul hf2
  have hRel : deriv (deriv g) (f x) * deriv f x * deriv f x +
      deriv g (f x) * deriv (deriv f) x = 0 := by
    have heq : (fun z => deriv g (f z)*deriv f z) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [R.isOpen.mem_nhds hx] with z hz
      change deriv g (f z)*deriv f z = 1
      rw [(R.hasDerivAt_lampertiInverse_image hc hz).deriv,mul_comm]
      exact R.lampertiPrimitive_normalizes_noise hc hz
    simpa only [Function.comp_apply,deriv_const'] using (hProd.congr_of_eventuallyEq heq.symm).deriv.symm
  have hσ : Real.sqrt (2*a x)^2 = 2*a x :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (R.positive x hx).le)
  have hNorm : deriv f x*deriv g (f x) = 1 := by
    rw [(R.hasDerivAt_lampertiInverse_image hc hx).deriv]
    exact R.lampertiPrimitive_normalizes_noise hc hx
  have hSquare : deriv f x * deriv f x * (2*a x) = 1 := by
    rw [← hσ,pow_two,← (R.hasDerivAt_lampertiInverse_image hc hx).deriv]
    calc
      _ = (deriv f x * deriv g (f x)) * (deriv f x * deriv g (f x)) := by ring
      _ = 1 := by rw [hNorm,mul_one]
  change (a x * deriv (deriv f) x + b x * deriv f x) * deriv g (f x) +
    (1/2 : ℝ) * deriv (deriv g) (f x) = b x
  calc
    _ = (1/2 : ℝ) * (2*a x) *
        (deriv (deriv g) (f x) * deriv f x * deriv f x +
          deriv g (f x) * deriv (deriv f) x) + b x * (deriv f x * deriv g (f x)) := by
      linear_combination (-(1/2 : ℝ) * deriv (deriv g) (f x)) * hSquare
    _ = _ := by rw [hRel,hNorm,mul_zero,zero_add,mul_one]

/-- A globally C² test agrees locally with the true inverse at every
point of the image of a closed physical interior chart. -/
theorem exists_lampertiInverse_C2_extension {c l u : ℝ} (hc : c ∈ I) (hlu : l ≤ u)
    (hseg : Icc l u ⊆ I) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      ∀ x ∈ Icc l u, g =ᶠ[𝓝 (scalarLampertiPrimitive a c x)] scalarLampertiInverse a I c := by
  have hmono := (R.lampertiPrimitive_strictMonoOn hc).monotoneOn.mono hseg
  have himage := ContinuousOn.image_Icc_of_monotoneOn hlu
    ((R.lampertiPrimitive_contDiffOn hc).continuousOn.mono hseg) hmono
  have hEnds : scalarLampertiPrimitive a c l ≤ scalarLampertiPrimitive a c u :=
    hmono ⟨le_rfl,hlu⟩ ⟨hlu,le_rfl⟩ hlu
  obtain ⟨g,hg,hS,_,he⟩ := exists_scalar_C2_segment_extension (R.lampertiImage_isOpen hc)
    (R.lampertiInverse_contDiffOn hc) hEnds (himage ▸ image_mono hseg)
  refine ⟨g,hg,hS,fun x hx => he _ ?_⟩
  rw [← himage]
  exact ⟨x,hx,rfl⟩

end ScalarDiffusionRegularOn
end InterlacingDiffusions
