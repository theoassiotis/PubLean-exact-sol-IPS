module

public import InfiniteDyson.FiniteGaussianAndreiefChain

/-! Absolute integrability of determinant chains from scalar weighted heat
bounds. The estimates expand the actual determinants and retain their full
product measures; no probabilistic identification is assumed. -/

@[expose] public section

open MeasureTheory Finset Matrix Set Filter
open scoped BigOperators NNReal

namespace InfiniteDyson
noncomputable section

/-- The positive Leibniz majorant of the actual transition determinant. -/
def kernelNormPermanent {n : ℕ} (K : ℝ → ℝ → ℂ) (x y : Fin n → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ j, ‖K (x (σ j)) (y j)‖

theorem kernelNormPermanent_nonneg {n : ℕ} (K : ℝ → ℝ → ℂ) (x y : Fin n → ℝ) :
    0 ≤ kernelNormPermanent K x y :=
  sum_nonneg (fun _σ _hσ => prod_nonneg (fun _j _hj => norm_nonneg _))

theorem norm_det_le_kernelNormPermanent {n : ℕ} (K : ℝ → ℝ → ℂ) (x y : Fin n → ℝ) :
    ‖(Matrix.of (fun i j => K (x i) (y j))).det‖ ≤ kernelNormPermanent K x y := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro σ hσ
  have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [norm_mul, hs, one_mul, norm_prod, Matrix.of_apply]
  exact le_rfl

/-- Weighted scalar L¹ controls on one genuine kernel. -/
structure WeightedAndreiefStep (W : ℝ → ℝ) (s : AndreiefChainStep) where
  measurable : Measurable (Function.uncurry s.kernel)
  constant : ℝ≥0
  integrable : ∀ x, Integrable (fun y => ‖s.kernel x y‖ * W y) s.measure
  integral_le : ∀ x, (∫ y, ‖s.kernel x y‖ * W y ∂s.measure) ≤ (constant : ℝ) * W x

/-- The full positive determinant majorant is integrable as soon as its
actual scalar weighted entries are. -/
theorem integrable_kernelNormPermanent_weight {n : ℕ} {W : ℝ → ℝ}
    {s : AndreiefChainStep} (h : WeightedAndreiefStep W s) (x : Fin n → ℝ) :
    Integrable (fun y : Fin n → ℝ => kernelNormPermanent s.kernel x y * ∏ j, W (y j))
      (Measure.pi (fun _ : Fin n => s.measure)) := by
  have he : (fun y : Fin n → ℝ => kernelNormPermanent s.kernel x y * ∏ j, W (y j)) =
      fun y => ∑ σ : Equiv.Perm (Fin n), ∏ j, ‖s.kernel (x (σ j)) (y j)‖ * W (y j) := by
    funext y
    simp only [kernelNormPermanent, sum_mul, ← prod_mul_distrib]
  rw [he]
  exact integrable_finsetSum _ (fun σ hσ => Integrable.fintype_prod (fun j => h.integrable (x (σ j))))

/-- Integrating the majorant gives an explicit factorial and the scalar
weighted-operator bound in every row coordinate. -/
theorem integral_kernelNormPermanent_weight_le {n : ℕ} {W : ℝ → ℝ}
    (hW : ∀ x, 0 ≤ W x) {s : AndreiefChainStep} (h : WeightedAndreiefStep W s)
    (x : Fin n → ℝ) :
    (∫ y : Fin n → ℝ, kernelNormPermanent s.kernel x y * ∏ j, W (y j)
      ∂Measure.pi (fun _ : Fin n => s.measure)) ≤
        (n.factorial : ℝ) * (h.constant : ℝ) ^ n * ∏ j, W (x j) := by
  have he : (fun y : Fin n → ℝ => kernelNormPermanent s.kernel x y * ∏ j, W (y j)) =
      fun y => ∑ σ : Equiv.Perm (Fin n), ∏ j, ‖s.kernel (x (σ j)) (y j)‖ * W (y j) := by
    funext y
    simp only [kernelNormPermanent, sum_mul, ← prod_mul_distrib]
  rw [he, integral_finsetSum]
  · calc
      _ = ∑ σ : Equiv.Perm (Fin n), ∏ j,
          ∫ y, ‖s.kernel (x (σ j)) y‖ * W y ∂s.measure := by
        apply sum_congr rfl
        intro σ hσ
        exact integral_fintype_prod_eq_prod (fun j y => ‖s.kernel (x (σ j)) y‖ * W y)
      _ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ j, (h.constant : ℝ) * W (x (σ j)) := by
        apply sum_le_sum
        intro σ hσ
        apply Finset.prod_le_prod₀
        · intro j hj
          exact integral_nonneg (fun y => mul_nonneg (norm_nonneg _) (hW y))
        · intro j hj
          exact h.integral_le (x (σ j))
      _ = ∑ _σ : Equiv.Perm (Fin n), (h.constant : ℝ) ^ n * ∏ j, W (x j) := by
        apply sum_congr rfl
        intro σ hσ
        rw [prod_mul_distrib, prod_const, card_fin]
        congr 1
        exact Equiv.prod_comp σ (fun j => W (x j))
      _ = _ := by simp [Fintype.card_perm, mul_assoc]

  · intro σ hσ
    exact Integrable.fintype_prod (fun j => h.integrable (x (σ j)))

/-- Joint measurability of the actual determinant chain in its initial row
and every integrated row. -/
theorem measurable_finiteAndreiefChainIntegrand {n : ℕ}
    (q : Fin n → ℝ → ℂ) (hq : ∀ i, Measurable (q i)) (L : List AndreiefChainStep)
    (hL : ∀ s ∈ L, Measurable (Function.uncurry s.kernel)) :
    Measurable (fun p : (Fin n → ℝ) × FiniteRowChain n L.length =>
      finiteAndreiefChainIntegrand L q p.1 p.2) := by
  induction L with
  | nil =>
      have hd : Continuous (fun M : Fin n → Fin n → ℂ => Matrix.det M) := by fun_prop
      apply hd.measurable.comp
      apply measurable_pi_iff.mpr
      intro i
      apply measurable_pi_iff.mpr
      intro j
      exact (hq i).comp ((measurable_pi_apply j).comp measurable_fst)
  | cons s L ih =>
      change Measurable (fun p : (Fin n → ℝ) × ((Fin n → ℝ) × FiniteRowChain n L.length) =>
        (Matrix.of (fun i j => s.kernel (p.1 i) (p.2.1 j))).det *
          finiteAndreiefChainIntegrand L q p.2.1 p.2.2)
      apply Measurable.mul
      · have hd : Continuous (fun M : Fin n → Fin n → ℂ => Matrix.det M) := by fun_prop
        apply hd.measurable.comp
        apply measurable_pi_iff.mpr
        intro i
        apply measurable_pi_iff.mpr
        intro j
        have hp : Measurable (fun p : (Fin n → ℝ) × ((Fin n → ℝ) × FiniteRowChain n L.length) =>
            (p.1 i, p.2.1 j)) := by fun_prop
        convert! (hL s (List.mem_cons_self)).comp hp using 1
      · exact (ih (fun t ht => hL t (List.mem_cons_of_mem s ht))).comp
          ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))

/-- A common nonnegative scalar envelope gives the correct factorial bound
for the terminal determinant, including repeated row coordinates. -/
theorem norm_terminalDet_le_weight {n : ℕ} {W : ℝ → ℝ}
    (_hW : ∀ x, 0 ≤ W x) (q : Fin n → ℝ → ℂ) (hq : ∀ i x, ‖q i x‖ ≤ W x)
    (x : Fin n → ℝ) :
    ‖(Matrix.of (fun i j => q i (x j))).det‖ ≤ (n.factorial : ℝ) * ∏ j, W (x j) := by
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j, q (σ j) (x j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ j, W (x j) := by
      apply sum_le_sum
      intro σ hσ
      have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      simp only [norm_mul, hs, one_mul, norm_prod]
      exact Finset.prod_le_prod₀ (fun j hj => norm_nonneg _) (fun j hj => hq (σ j) (x j))
    _ = _ := by simp [Fintype.card_perm]

/-- Absolute determinant-chain integrability follows from scalar weighted L¹
bounds; the proof uses only positive Leibniz majorants and ordinary Fubini. -/
theorem exists_finiteAndreiefChain_integrable_bound {n : ℕ} {W : ℝ → ℝ}
    (hW : ∀ x, 0 ≤ W x) (q : Fin n → ℝ → ℂ)
    (hqm : ∀ i, Measurable (q i)) (hqb : ∀ i x, ‖q i x‖ ≤ W x)
    (L : List AndreiefChainStep) (hL : ∀ s ∈ L, WeightedAndreiefStep W s) :
    ∃ C : ℝ≥0, ∀ x : Fin n → ℝ,
      Integrable (finiteAndreiefChainIntegrand L q x) (finiteRowChainMeasure n L) ∧
      (∫ y, ‖finiteAndreiefChainIntegrand L q x y‖ ∂finiteRowChainMeasure n L) ≤
        (C : ℝ) * ∏ j, W (x j) := by
  induction L with
  | nil =>
      refine ⟨(n.factorial : ℝ≥0), fun x => ⟨?_, ?_⟩⟩
      · change Integrable (fun _ : PUnit => (Matrix.of (fun i j => q i (x j))).det)
          (Measure.dirac PUnit.unit)
        exact integrable_const _
      · change (∫ _ : PUnit, ‖(Matrix.of (fun i j => q i (x j))).det‖
          ∂Measure.dirac PUnit.unit) ≤ _
        rw [integral_dirac' _ _ stronglyMeasurable_const]
        exact norm_terminalDet_le_weight hW q hqb x
  | cons s L ih =>
      let hs := hL s (List.mem_cons_self)
      have htL (t : AndreiefChainStep) (ht : t ∈ L) := hL t (List.mem_cons_of_mem s ht)
      obtain ⟨C, hC⟩ := ih htL
      refine ⟨C * n.factorial * hs.constant ^ n, fun x => ?_⟩
      let μ := Measure.pi (fun _ : Fin n => s.measure)
      let ν := finiteRowChainMeasure n L
      let F (p : (Fin n → ℝ) × FiniteRowChain n L.length) :=
        (Matrix.of (fun i j => s.kernel (x i) (p.1 j))).det *
          finiteAndreiefChainIntegrand L q p.1 p.2
      have hFm : AEStronglyMeasurable F (μ.prod ν) := by
        have hm := measurable_finiteAndreiefChainIntegrand q hqm (s :: L)
          (fun t ht => (hL t ht).measurable)
        exact (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      have hsec (y : Fin n → ℝ) : Integrable (fun z => F (y, z)) ν := by
        change Integrable (fun z => (Matrix.of (fun i j => s.kernel (x i) (y j))).det *
          finiteAndreiefChainIntegrand L q y z) (finiteRowChainMeasure n L)
        exact (hC y).1.const_mul _
      have hsec_bound (y : Fin n → ℝ) :
          (∫ z, ‖F (y, z)‖ ∂ν) ≤ (C : ℝ) *
            (kernelNormPermanent s.kernel x y * ∏ j, W (y j)) := by
        change (∫ z, ‖(Matrix.of (fun i j => s.kernel (x i) (y j))).det *
          finiteAndreiefChainIntegrand L q y z‖ ∂ν) ≤ _
        simp_rw [norm_mul, integral_const_mul]
        calc
          _ ≤ ‖(Matrix.of (fun i j => s.kernel (x i) (y j))).det‖ *
              ((C : ℝ) * ∏ j, W (y j)) :=
            mul_le_mul_of_nonneg_left (hC y).2 (norm_nonneg _)
          _ ≤ kernelNormPermanent s.kernel x y * ((C : ℝ) * ∏ j, W (y j)) :=
            mul_le_mul_of_nonneg_right (norm_det_le_kernelNormPermanent _ _ _)
              (mul_nonneg C.coe_nonneg (prod_nonneg (fun j hj => hW _)))
          _ = _ := by ring
      have hmajor := (integrable_kernelNormPermanent_weight hs x).const_mul (C : ℝ)
      have hnormint : Integrable (fun y => ∫ z, ‖F (y, z)‖ ∂ν) μ := by
        apply hmajor.mono' hFm.norm.integral_prod_right'
        exact Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun z => norm_nonneg _))]
          exact hsec_bound y
      have hi : Integrable F (μ.prod ν) := (integrable_prod_iff hFm).mpr
        ⟨Filter.Eventually.of_forall hsec, hnormint⟩
      refine ⟨hi, ?_⟩
      change (∫ p, ‖F p‖ ∂μ.prod ν) ≤ _
      rw [integral_prod _ hi.norm]
      calc
        _ ≤ ∫ y, (C : ℝ) * (kernelNormPermanent s.kernel x y * ∏ j, W (y j)) ∂μ :=
          integral_mono hnormint hmajor hsec_bound
        _ = (C : ℝ) * ∫ y, kernelNormPermanent s.kernel x y * ∏ j, W (y j) ∂μ :=
          integral_const_mul _ _
        _ ≤ (C : ℝ) * ((n.factorial : ℝ) * (hs.constant : ℝ) ^ n * ∏ j, W (x j)) :=
          mul_le_mul_of_nonneg_left (integral_kernelNormPermanent_weight_le hW hs x) C.coe_nonneg
        _ = _ := by push_cast; ring

/-- Scalar pairings are integrable for every measurable test controlled by
the common envelope. -/
theorem WeightedAndreiefStep.integrable_mul_of_bound {W : ℝ → ℝ}
    {s : AndreiefChainStep} (h : WeightedAndreiefStep W s)
    {g : ℝ → ℂ} (hg : Measurable g) (C : ℝ≥0) (hb : ∀ y, ‖g y‖ ≤ (C : ℝ) * W y)
    (x : ℝ) : Integrable (fun y => s.kernel x y * g y) s.measure := by
  apply ((h.integrable x).const_mul (C : ℝ)).mono'
    (((h.measurable.comp (measurable_const.prodMk measurable_id)).mul hg).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun y => by
    change ‖s.kernel x y * g y‖ ≤ (C : ℝ) * (‖s.kernel x y‖ * W y)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)).trans_eq (by ring)

/-- Every scalar contraction is measurable and remains controlled by the
same envelope; only its finite constant changes along the chain. -/
theorem measurable_scalarAndreiefChain_and_bound {W : ℝ → ℝ}
    (_hW : ∀ x, 0 ≤ W x) (g : ℝ → ℂ) (hg : Measurable g)
    (C : ℝ≥0) (hb : ∀ x, ‖g x‖ ≤ (C : ℝ) * W x)
    (L : List AndreiefChainStep) (hL : ∀ s ∈ L, WeightedAndreiefStep W s) :
    Measurable (scalarAndreiefChain L g) ∧
      ∃ D : ℝ≥0, ∀ x, ‖scalarAndreiefChain L g x‖ ≤ (D : ℝ) * W x := by
  induction L with
  | nil => exact ⟨hg, C, hb⟩
  | cons s L ih =>
      let hs := hL s (List.mem_cons_self)
      obtain ⟨hm, D, hD⟩ := ih (fun t ht => hL t (List.mem_cons_of_mem s ht))
      have hprod : Measurable (fun p : ℝ × ℝ => s.kernel p.1 p.2 *
          scalarAndreiefChain L g p.2) := hs.measurable.mul (hm.comp measurable_snd)
      refine ⟨?_, D * hs.constant, fun x => ?_⟩
      · exact hprod.stronglyMeasurable.integral_prod_right.measurable
      · change ‖∫ y, s.kernel x y * scalarAndreiefChain L g y ∂s.measure‖ ≤ _
        calc
          _ ≤ ∫ y, ‖s.kernel x y * scalarAndreiefChain L g y‖ ∂s.measure :=
            norm_integral_le_integral_norm _
          _ ≤ ∫ y, (D : ℝ) * (‖s.kernel x y‖ * W y) ∂s.measure := by
            apply integral_mono
              (hs.integrable_mul_of_bound hm D hD x).norm ((hs.integrable x).const_mul (D : ℝ))
            intro y
            change ‖s.kernel x y * scalarAndreiefChain L g y‖ ≤
              (D : ℝ) * (‖s.kernel x y‖ * W y)
            rw [norm_mul]
            exact (mul_le_mul_of_nonneg_left (hD y) (norm_nonneg _)).trans_eq (by ring)
          _ = (D : ℝ) * ∫ y, ‖s.kernel x y‖ * W y ∂s.measure := integral_const_mul _ _
          _ ≤ (D : ℝ) * ((hs.constant : ℝ) * W x) :=
            mul_le_mul_of_nonneg_left (hs.integral_le x) D.coe_nonneg
          _ = _ := by push_cast; ring

/-- Scalar weighted bounds discharge every L¹ premise of the continuous
Andréief chain, including the full determinant product on each tail. -/
theorem andreiefChainIntegrable_of_weighted {n : ℕ} {W : ℝ → ℝ}
    (hW : ∀ x, 0 ≤ W x) (q : Fin n → ℝ → ℂ)
    (hqm : ∀ i, Measurable (q i)) (hqb : ∀ i x, ‖q i x‖ ≤ W x)
    (L : List AndreiefChainStep) (hL : ∀ s ∈ L, WeightedAndreiefStep W s) :
    AndreiefChainIntegrable q L := by
  induction L with
  | nil => trivial
  | cons s L ih =>
      have htL (t : AndreiefChainStep) (ht : t ∈ L) := hL t (List.mem_cons_of_mem s ht)
      obtain ⟨D, hD⟩ := exists_finiteAndreiefChain_integrable_bound hW q hqm hqb (s :: L) hL
      refine ⟨ih htL, fun x => (hD x).1, fun x i => ?_⟩
      obtain ⟨hm, C, hC⟩ := measurable_scalarAndreiefChain_and_bound hW (q i) (hqm i) 1
        (by simpa only [NNReal.coe_one, one_mul] using hqb i) L htL
      exact (hL s (List.mem_cons_self)).integrable_mul_of_bound hm C hC x

end
end InfiniteDyson
