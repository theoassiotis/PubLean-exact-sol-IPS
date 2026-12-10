import InfiniteDyson.AndreiefChainIntegrability

/-! Absolute convergence of finite marked Andréief chains by scalar
propagation. The positive envelope is integrated backwards through the
actual measures of the links, including any atoms. The is
`InfiniteDyson.AndreiefChainIntegrability`. -/

open MeasureTheory Finset Matrix InfiniteDyson
open scoped BigOperators Classical

namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Backwards propagation of a terminal bound by the absolute scalar
kernels and their actual integration measures. -/
def andreiefNormEnvelope (W : ℝ → ℝ) : List AndreiefChainStep → ℝ → ℝ
  | [], x => W x
  | s :: L, x => ∫ y, ‖s.kernel x y‖ * andreiefNormEnvelope W L y ∂s.measure

/-- Every scalar integral in the recursive envelope is absolutely
integrable at each starting coordinate. -/
def AndreiefNormEnvelopeIntegrable (W : ℝ → ℝ) : List AndreiefChainStep → Prop
  | [] => True
  | s :: L => AndreiefNormEnvelopeIntegrable W L ∧
      ∀ x, Integrable (fun y => ‖s.kernel x y‖ * andreiefNormEnvelope W L y) s.measure

theorem andreiefNormEnvelope_nonneg {W : ℝ → ℝ} (hW : ∀ x, 0 ≤ W x)
    (L : List AndreiefChainStep) (x : ℝ) : 0 ≤ andreiefNormEnvelope W L x := by
  induction L generalizing x with
  | nil => exact hW x
  | cons s L ih => exact integral_nonneg fun y => mul_nonneg (norm_nonneg _) (ih y)

theorem measurable_andreiefNormEnvelope {W : ℝ → ℝ} (hW : Measurable W) (L : List AndreiefChainStep)
    (hK : ∀ s ∈ L, Measurable (Function.uncurry s.kernel)) : Measurable (andreiefNormEnvelope W L) := by
  induction L with
  | nil => exact hW
  | cons s L ih =>
    have hm := ih (fun t ht => hK t (List.mem_cons_of_mem s ht))
    have hxy : Measurable (fun p : ℝ × ℝ => ‖s.kernel p.1 p.2‖ * andreiefNormEnvelope W L p.2) :=
      (hK s List.mem_cons_self).norm.mul (hm.comp measurable_snd)
    exact hxy.stronglyMeasurable.integral_prod_right.measurable

/-- A scalar majorant `V` for the tail envelope gives the next L¹ step
and propagates the bound through the actual, possibly atomic measure.
The comparison is needed only almost everywhere for the current measure. -/
theorem AndreiefNormEnvelopeIntegrable.cons_of_majorant {W V : ℝ → ℝ}
    {s : AndreiefChainStep} {L : List AndreiefChainStep}
    (htail : AndreiefNormEnvelopeIntegrable W L) (hW : ∀ x, 0 ≤ W x) (hWm : Measurable W)
    (hK : ∀ t ∈ s :: L, Measurable (Function.uncurry t.kernel))
    (hbound : ∀ᵐ y ∂s.measure, andreiefNormEnvelope W L y ≤ V y)
    (hV : ∀ x, Integrable (fun y => ‖s.kernel x y‖ * V y) s.measure) :
    AndreiefNormEnvelopeIntegrable W (s :: L) ∧ ∀ x, andreiefNormEnvelope W (s :: L) x ≤
      ∫ y, ‖s.kernel x y‖ * V y ∂s.measure := by
  have hm := measurable_andreiefNormEnvelope hWm L (fun t ht => hK t (List.mem_cons_of_mem s ht))
  have hup (x : ℝ) : (fun y => ‖s.kernel x y‖ * andreiefNormEnvelope W L y) ≤ᵐ[s.measure]
      fun y => ‖s.kernel x y‖ * V y := hbound.mono fun y hy => mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have hi (x : ℝ) : Integrable (fun y => ‖s.kernel x y‖ * andreiefNormEnvelope W L y) s.measure := by
    apply (hV x).mono' ((((hK s List.mem_cons_self).comp (measurable_const.prodMk measurable_id)).norm.mul hm).aestronglyMeasurable)
    filter_upwards [hup x] with y hy
    change ‖‖s.kernel x y‖ * andreiefNormEnvelope W L y‖ ≤ ‖s.kernel x y‖ * V y
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (andreiefNormEnvelope_nonneg hW L y))]
    exact hy
  exact ⟨⟨htail, hi⟩, fun x => integral_mono_ae (hi x) (hV x) (hup x)⟩

/-- Integrating the positive Leibniz majorant of one determinant gives
`n!` times a product of exact scalar integrals. -/
theorem kernelNormPermanent_integral_eq_factorial {n : ℕ} {U : ℝ → ℝ} (s : AndreiefChainStep)
    (hU : ∀ x, Integrable (fun y => ‖s.kernel x y‖ * U y) s.measure) (x : Fin n → ℝ) :
    let μ := Measure.pi fun _ : Fin n => s.measure
    let F := fun y : Fin n → ℝ => kernelNormPermanent s.kernel x y * ∏ j, U (y j)
    Integrable F μ ∧ (∫ y, F y ∂μ) =
      (n.factorial : ℝ) * ∏ j, ∫ y, ‖s.kernel (x j) y‖ * U y ∂s.measure := by
  dsimp only
  have he : (fun y : Fin n → ℝ => kernelNormPermanent s.kernel x y * ∏ j, U (y j)) =
      fun y => ∑ σ : Equiv.Perm (Fin n), ∏ j, ‖s.kernel (x (σ j)) (y j)‖ * U (y j) := by
    funext y
    simp only [kernelNormPermanent, sum_mul, ← prod_mul_distrib]
  have hi (σ : Equiv.Perm (Fin n)) := Integrable.fintype_prod (fun j => hU (x (σ j)))
  rw [he]
  refine ⟨integrable_finsetSum _ (fun σ _ => hi σ), ?_⟩
  rw [integral_finsetSum _ (fun σ _ => hi σ)]
  calc
    _ = ∑ _σ : Equiv.Perm (Fin n), ∏ j, ∫ y, ‖s.kernel (x j) y‖ * U y ∂s.measure := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [integral_fintype_prod_eq_prod (fun j y => ‖s.kernel (x (σ j)) y‖ * U y)]
      exact Equiv.prod_comp σ (fun j => ∫ y, ‖s.kernel (x j) y‖ * U y ∂s.measure)
    _ = _ := by simp [Fintype.card_perm]

private theorem integrable_mul_of_envelope {s : AndreiefChainStep} {g : ℝ → ℂ} {U : ℝ → ℝ}
    (hs : Measurable (Function.uncurry s.kernel)) (hg : Measurable g) (hu : ∀ y, ‖g y‖ ≤ U y)
    (x : ℝ) (hI : Integrable (fun y => ‖s.kernel x y‖ * U y) s.measure) :
    Integrable (fun y => s.kernel x y * g y) s.measure := by
  apply hI.mono' ((hs.comp (measurable_const.prodMk measurable_id)).mul hg).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by
    change ‖s.kernel x y * g y‖ ≤ ‖s.kernel x y‖ * U y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hu y) (norm_nonneg _)

/-- Each folded complex terminal row is measurable and bounded in norm by
the corresponding scalar envelope, with constant one at every level. -/
theorem scalarAndreiefChain_le_normEnvelope {W : ℝ → ℝ} {g : ℝ → ℂ} (hg : Measurable g)
    (hb : ∀ x, ‖g x‖ ≤ W x) (L : List AndreiefChainStep)
    (hK : ∀ s ∈ L, Measurable (Function.uncurry s.kernel)) (hI : AndreiefNormEnvelopeIntegrable W L) :
    Measurable (scalarAndreiefChain L g) ∧ ∀ x, ‖scalarAndreiefChain L g x‖ ≤ andreiefNormEnvelope W L x := by
  induction L with
  | nil => exact ⟨hg, hb⟩
  | cons s L ih =>
    have hs := hK s List.mem_cons_self
    obtain ⟨hm, hu⟩ := ih (fun t ht => hK t (List.mem_cons_of_mem s ht)) hI.1
    have hm' : Measurable (fun p : ℝ × ℝ => s.kernel p.1 p.2 * scalarAndreiefChain L g p.2) :=
      hs.mul (hm.comp measurable_snd)
    refine ⟨hm'.stronglyMeasurable.integral_prod_right.measurable, fun x => ?_⟩
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono (integrable_mul_of_envelope hs hm hu x (hI.2 x)).norm (hI.2 x)
    intro y
    change ‖s.kernel x y * scalarAndreiefChain L g y‖ ≤ ‖s.kernel x y‖ * andreiefNormEnvelope W L y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hu y) (norm_nonneg _)

/-- The full labelled determinant chain is absolutely integrable. Each
transition determinant and the terminal determinant contribute one factor
of `n!` to the explicit absolute bound. -/
theorem finiteAndreiefChain_integrable_normEnvelope {n : ℕ} {W : ℝ → ℝ} (hW : ∀ x, 0 ≤ W x)
    (q : Fin n → ℝ → ℂ) (hqm : ∀ i, Measurable (q i)) (hqb : ∀ i x, ‖q i x‖ ≤ W x)
    (L : List AndreiefChainStep) (hK : ∀ s ∈ L, Measurable (Function.uncurry s.kernel))
    (hI : AndreiefNormEnvelopeIntegrable W L) (x : Fin n → ℝ) :
    Integrable (finiteAndreiefChainIntegrand L q x) (finiteRowChainMeasure n L) ∧
      (∫ z, ‖finiteAndreiefChainIntegrand L q x z‖ ∂finiteRowChainMeasure n L) ≤
        (n.factorial : ℝ) ^ (L.length + 1) * ∏ j, andreiefNormEnvelope W L (x j) := by
  induction L generalizing x with
  | nil =>
    refine ⟨?_, ?_⟩
    · change Integrable (fun _ : PUnit => (Matrix.of fun i j => q i (x j)).det) (Measure.dirac PUnit.unit)
      exact integrable_const _
    change (∫ _ : PUnit, ‖(Matrix.of fun i j => q i (x j)).det‖ ∂Measure.dirac PUnit.unit) ≤ _
    rw [integral_dirac' _ _ stronglyMeasurable_const]
    simpa only [List.length_nil, zero_add, pow_one, andreiefNormEnvelope] using norm_terminalDet_le_weight hW q hqb x
  | cons s L ih =>
    let μ := Measure.pi fun _ : Fin n => s.measure
    let ν := finiteRowChainMeasure n L
    let C : ℝ := (n.factorial : ℝ) ^ (L.length + 1)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    let G := fun y : Fin n → ℝ => kernelNormPermanent s.kernel x y * ∏ j, andreiefNormEnvelope W L (y j)
    let F (p : (Fin n → ℝ) × FiniteRowChain n L.length) :=
      (Matrix.of fun i j => s.kernel (x i) (p.1 j)).det * finiteAndreiefChainIntegrand L q p.1 p.2
    have htail := ih (fun t ht => hK t (List.mem_cons_of_mem s ht)) hI.1
    have hm : AEStronglyMeasurable F (μ.prod ν) :=
      ((measurable_finiteAndreiefChainIntegrand q hqm (s :: L) hK).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hsections (y : Fin n → ℝ) : Integrable (fun z => F (y, z)) ν := by
      change Integrable (fun z => (Matrix.of fun i j => s.kernel (x i) (y j)).det *
        finiteAndreiefChainIntegrand L q y z) (finiteRowChainMeasure n L)
      exact (htail y).1.const_mul _
    have hbound (y : Fin n → ℝ) : (∫ z, ‖F (y, z)‖ ∂ν) ≤ C * G y := by
      change (∫ z, ‖(Matrix.of fun i j => s.kernel (x i) (y j)).det * finiteAndreiefChainIntegrand L q y z‖ ∂ν) ≤ _
      simp_rw [norm_mul, integral_const_mul]
      have hle := mul_le_mul (norm_det_le_kernelNormPermanent s.kernel x y) (htail y).2
        (integral_nonneg fun _ => norm_nonneg _) (kernelNormPermanent_nonneg s.kernel x y)
      simpa only [G, C, mul_left_comm] using hle
    obtain ⟨hg, he⟩ := kernelNormPermanent_integral_eq_factorial s hI.2 x
    have hmajor : Integrable (fun y => C * G y) μ := hg.const_mul C
    have houter : Integrable (fun y => ∫ z, ‖F (y,z)‖ ∂ν) μ := by
      apply hmajor.mono' hm.norm.integral_prod_right'
      filter_upwards with y
      have hnn : 0 ≤ ∫ z, ‖F (y,z)‖ ∂ν := integral_nonneg (fun z => norm_nonneg _)
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnn] using hbound y
    have hjoint : Integrable F (μ.prod ν) := (integrable_prod_iff hm).mpr
      ⟨Filter.Eventually.of_forall hsections, houter⟩
    refine ⟨hjoint, ?_⟩
    change (∫ z, ‖F z‖ ∂μ.prod ν) ≤ _
    rw [integral_prod _ hjoint.norm]
    calc
      _ ≤ ∫ y, C * G y ∂μ := integral_mono houter hmajor hbound
      _ = C * ((n.factorial : ℝ) * ∏ j, andreiefNormEnvelope W (s :: L) (x j)) := by
        rw [integral_const_mul]
        exact congrArg (C * ·) he
      _ = _ := by simp only [C, List.length_cons, pow_succ]; ring

                                                                         
                                                                     
theorem andreiefChainIntegrable_of_normEnvelope {n : ℕ} {W : ℝ → ℝ} (hW : ∀ x, 0 ≤ W x)
    (q : Fin n → ℝ → ℂ) (hqm : ∀ i, Measurable (q i)) (hqb : ∀ i x, ‖q i x‖ ≤ W x)
    (L : List AndreiefChainStep) (hK : ∀ s ∈ L, Measurable (Function.uncurry s.kernel))
    (hI : AndreiefNormEnvelopeIntegrable W L) : AndreiefChainIntegrable q L := by
  induction L with
  | nil => trivial
  | cons s L ih =>
    have ht (t : AndreiefChainStep) (h : t ∈ L) := hK t (List.mem_cons_of_mem s h)
    refine ⟨ih ht hI.1, fun x => (finiteAndreiefChain_integrable_normEnvelope hW q hqm hqb (s :: L) hK hI x).1, ?_⟩
    intro x i
    obtain ⟨hm, hb⟩ := scalarAndreiefChain_le_normEnvelope (hqm i) (hqb i) L ht hI.1
    exact integrable_mul_of_envelope (hK s List.mem_cons_self) hm hb x (hI.2 x)

end
end ExactSolIPS

#print axioms ExactSolIPS.kernelNormPermanent_integral_eq_factorial
#print axioms ExactSolIPS.scalarAndreiefChain_le_normEnvelope
#print axioms ExactSolIPS.finiteAndreiefChain_integrable_normEnvelope
#print axioms ExactSolIPS.andreiefChainIntegrable_of_normEnvelope
