module

public import InterlacingDiffusions.Analysis.EdgeDeterminantDensityData
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarJointSmooth
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarMomentsSource

/-! All density data for the literal right and left reflecting faces,
supplied by the actual scalar laws with the coefficients of §4. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology ContDiff

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  {b : ℝ → ℝ}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)

private theorem actualDensity_fixedTime_measurable {t : ℝ≥0} (ht : 0 < t) :
    Measurable (uncurry (actualLifetimeRegularDensity F R hNull hanchor hscale t)) := by
  classical
  let D : Set (ℝ × ℝ) := {z | z.1 ∈ I}
  have hD : MeasurableSet D := measurable_fst R.isOpen.measurableSet
  let e : D → (I × {r : ℝ≥0 // 0 < r}) × ℝ :=
    fun z => ((⟨z.val.1,z.property⟩,⟨t,ht⟩),z.val.2)
  have he : Measurable e :=
    (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk measurable_const).prodMk
      (measurable_snd.comp measurable_subtype_coe)
  have hm := ((actualLifetimeRegularDensity_measurable F R hNull hanchor hscale).comp he).dite
    (measurable_const (a := (0 : ℝ))) hD
  convert hm using 1
  funext z
  change actualLifetimeRegularDensity F R hNull hanchor hscale t z.1 z.2 =
    if hz : z.1 ∈ I then actualLifetimeRegularDensity F R hNull hanchor hscale t z.1 z.2 else 0
  by_cases hz : z.1 ∈ I
  · rw [dite_eq_left hz]
  · rw [dite_eq_right hz]
    simp [actualLifetimeRegularDensity,lifetimeHalfTimeLebesgueDensity,halfTimeRieszDensity,
      actualLifetimeRieszRow,hz]

private theorem integrable_actualDensity_mul_of_kernel
    {t : ℝ≥0} (ht : 0 < t) (x : I) {f : ℝ → ℝ}
    (hf : Integrable f (F.kernel R (x,t))) :
    Integrable (fun z => f z * actualLifetimeRegularDensity F R hNull hanchor hscale t x.val z)
      volume := by
  have hP := actualLifetimeRegularDensity_properties F R hNull hanchor hscale ht
  rw [(hP.1 x).2] at hf
  have h := (integrable_withDensity_iff_integrable_smul₀'
    (hP.1 x).1.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hf
  apply h.congr
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [ENNReal.toReal_ofReal (hP.2.1 x z),smul_eq_mul,mul_comm]

/-- Canonical density at all source ranks, with the real time variable
expected by the literal integer-index entries. -/
def actualEdgeRankDensity {n : ℕ} (d : Fin (n+1) → ℝ → ℝ)
    (families : ∀ i, LifetimeScalarKernelFamily a (d i) E hB ℱ hBa hind)
    (regular : ∀ i, ScalarDiffusionRegularOn a (d i) I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)
    (i : Fin (n+1)) (t x y : ℝ) : ℝ :=
  actualLifetimeRegularDensity (families i) (regular i) hNull hanchor hscale t.toNNReal x y

/-- The actual scalar rank densities supply every moment, regularity,
and mixed derivative needed at the two adjacent reflecting faces.
The coefficient hypotheses are precisely their quadratic/affine form. -/
theorem actualEdgeRankDensity_boundaryData {n : ℕ} (d : Fin (n+1) → ℝ → ℝ)
    (families : ∀ i, LifetimeScalarKernelFamily a (d i) E hB ℱ hBa hind)
    (regular : ∀ i, ScalarDiffusionRegularOn a (d i) I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)
    (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
    (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
    (hb : ∀ i, ∀ z ∈ I, d i z = b₁ i*z+b₀ i)
    {t : ℝ} (ht : 0 < t) :
    let p := actualEdgeRankDensity d families regular hNull hanchor hscale
    EdgeBoundaryDensityData I p t ∧
      EdgeBoundaryDensityData ((fun z : ℝ => -z) ⁻¹' I) (fun i => edgeReflectDensity (p i)) t := by
  let p := actualEdgeRankDensity d families regular hNull hanchor hscale
  have ht₀ := Real.toNNReal_pos.mpr ht
  have hA : ContDiffOn ℝ ∞ a I :=
    (show ContDiff ℝ ∞ (fun z : ℝ => a₂*z^2+a₁*z+a₀) by fun_prop).contDiffOn.congr
      (fun z hz => ha z hz)
  have hB (i : Fin (n+1)) : ContDiffOn ℝ ∞ (d i) I :=
    (show ContDiff ℝ ∞ (fun z : ℝ => b₁ i*z+b₀ i) by fun_prop).contDiffOn.congr
      (fun z hz => hb i z hz)
  have hMoment (i : Fin (n+1)) (x : I) (f : Polynomial ℝ) :
      Integrable (fun z => f.eval z * p i t x.val z) volume :=
    integrable_actualDensity_mul_of_kernel (families i) (regular i) hNull hanchor hscale ht₀ x
      ((families i).integrable_kernel_polynomial_of_quadratic_affine (regular i)
        a₂ a₁ a₀ (b₁ i) (b₀ i) ha (hb i) f x t.toNNReal)
  have hData : EdgeBoundaryDensityData I p t := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i
      exact actualDensity_fixedTime_measurable (families i) (regular i) hNull hanchor hscale ht₀
    · intro i x hx y _
      exact (actualLifetimeRegularDensity_properties (families i) (regular i)
        hNull hanchor hscale ht₀).2.1 ⟨x,hx⟩ y
    · intro i
      exact actualLifetimeRegularDensity_continuousOn_pair
        (families i) (regular i) hNull hanchor hscale ht₀
    · intro i j _ x hx y _
      have h := (hMoment i ⟨x,hx⟩
        (((Polynomial.C y - Polynomial.X)^j) * Polynomial.C ((j.factorial : ℝ)⁻¹))).integrableOn
        (s := I ∩ Iic y)
      simpa only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,
        Polynomial.eval_C,Polynomial.eval_X,edgePrimitiveWeight,div_eq_mul_inv] using h
    · intro i
      exact actualLifetimeRegularDensity_start_deriv_continuousOn_pair
        (families i) (regular i) hNull hanchor hscale ht₀
    · intro i j _ x hx y hy
      have h := actualLifetimeRegularDensity_contDiffOn_pair_of_smooth
        (families i) (regular i) hNull hanchor hscale hA (hB i) ht₀
      exact hasDerivAt_edgeIteratedTerminal_of_contDiffOn (regular i).isOpen (regular i).ordConnected
        (regular i).isOpen j (h.of_le (by simp)) hx hy
  refine ⟨hData,hData.reflected ?_⟩
  intro i j _ x hx y _
  have h := (hMoment i ⟨x,hx⟩
      (((Polynomial.X - Polynomial.C y)^j) * Polynomial.C ((j.factorial : ℝ)⁻¹))).integrableOn
    (s := I ∩ Ici y)
  simpa only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,
    Polynomial.eval_C,Polynomial.eval_X,edgePrimitiveWeight,div_eq_mul_inv] using h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
