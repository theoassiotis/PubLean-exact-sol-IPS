module

public import InterlacingDiffusions.Analysis.BlockAbsoluteEnvelope
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! A tested determinant vanishes as two rows coalesce uniformly on the
terminal carrier. All other rows need only an absolute bound. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Matrix
open scoped Topology BigOperators

namespace InterlacingDiffusions.Analysis

/-- A uniform bound on the other rows gives an estimate linear in the
absolute bound on one selected row. -/
theorem abs_det_le_of_small_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i : ι) {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ)
    (hA : ∀ k, k ≠ i → ∀ l, |A k l| ≤ R) (hsmall : ∀ l, |A i l| ≤ δ) :
    |A.det| ≤ δ * determinantEnvelope (Fintype.card ι) R := by
  let u (l : ι) := A i l/δ
  have hRow : A i = δ • u := by
    ext l
    simp only [Pi.smul_apply,smul_eq_mul,u]
    field_simp
  have hD := congrArg Matrix.det (Matrix.updateRow_eq_self A i)
  rw [hRow,Matrix.det_updateRow_smul] at hD
  have hN (k l : ι) : |A.updateRow i u k l| ≤ R := by
    by_cases hk : k = i
    · subst k
      rw [Matrix.updateRow_self]
      change |A i l/δ| ≤ R
      rw [abs_div,abs_of_pos hδ]
      exact ((div_le_one hδ).mpr (hsmall l)).trans hR
    · rw [Matrix.updateRow_ne hk]
      exact hA k hk l
  rw [← hD,abs_mul,abs_of_pos hδ]
  exact mul_le_mul_of_nonneg_left
    (abs_det_le_determinantEnvelope (A.updateRow i u) (zero_le_one.trans hR) hN) hδ.le

/-- Subtract one row from the other. The estimate is linear in their
uniform difference across the columns. -/
theorem abs_det_le_of_close_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ)
    (hA : ∀ k l, |A k l| ≤ R) (hclose : ∀ l, |A i l-A j l| ≤ δ) :
    |A.det| ≤ δ * determinantEnvelope (Fintype.card ι) R := by
  let N := A.updateRow i (A i-A j)
  have hRow : A i + (-1 : ℝ) • A j = A i-A j := by
    ext l
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,neg_mul,one_mul,sub_eq_add_neg]
  have hD : N.det = A.det := by
    simpa only [hRow,N] using Matrix.det_updateRow_add_smul_self A hij (-1 : ℝ)
  have hN (k : ι) (hk : k ≠ i) (l : ι) : |N k l| ≤ R := by
    simpa only [N,Matrix.updateRow_ne hk] using hA k l
  have hSmall (l : ι) : |N i l| ≤ δ := by
    simpa only [N,Matrix.updateRow_self,Pi.sub_apply] using hclose l
  rw [← hD]
  exact abs_det_le_of_small_row N i hR hδ hN hSmall

/-- Finite-dimensional row continuity on a compact time/start/terminal
carrier makes the entire coalescing row uniformly close across terminals. -/
theorem eventually_uniform_row_close_of_compact_collision_gap
    {ι A : Type*} [Fintype ι] [MetricSpace A] [CompactSpace A]
    {K J : Set ℝ} (hK : IsCompact K) (hJ : IsCompact J)
    (U : ℝ → ℝ → A → ι → ℝ)
    (hU : ∀ k, ContinuousOn (fun v : (ℝ × ℝ) × A => U v.1.1 v.1.2 v.2 k)
      ((K ×ˢ J) ×ˢ univ))
    (t x y : ℕ → ℝ)
    (hTrace : ∀ᶠ n in atTop, t n ∈ K ∧ x n ∈ J ∧ y n ∈ J)
    (hGap : Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ z k, |U (t n) (x n) z k-U (t n) (y n) z k| ≤ δ := by
  let W (v : (ℝ × ℝ) × A) (k : ι) := U v.1.1 v.1.2 v.2 k
  have hW : ContinuousOn W ((K ×ˢ J) ×ˢ univ) := continuousOn_pi.mpr hU
  have hK' := (hK.prod hJ).prod (isCompact_univ (X := A))
  have hUC := Metric.uniformContinuousOn_iff.mp (hK'.uniformContinuousOn_of_continuous hW)
  obtain ⟨η,hη,hMod⟩ := hUC δ hδ
  filter_upwards [hTrace,hGap.eventually (Iio_mem_nhds hη)] with n hn hgap
  intro z k
  have hx' : ((t n,x n),z) ∈ (K ×ˢ J) ×ˢ (univ : Set A) :=
    ⟨⟨hn.1,hn.2.1⟩,mem_univ _⟩
  have hy' : ((t n,y n),z) ∈ (K ×ˢ J) ×ˢ (univ : Set A) :=
    ⟨⟨hn.1,hn.2.2⟩,mem_univ _⟩
  have hd : dist ((t n,x n),z) ((t n,y n),z) < η := by
    simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg (x := x n) (y := y n)),
      max_eq_left (dist_nonneg (x := x n) (y := y n))] using hgap
  have hW' := hMod _ hx' _ hy' hd
  have hk := (dist_pi_le_iff hδ.le).mp hW'.le k
  simpa only [W,Real.dist_eq] using hk

private theorem tendsto_weighted_det_zero_of_eventually_linear_bound
    {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A]
    (μ : Measure A) (f : A → ℝ) (hf : Integrable f μ)
    (M : ℕ → A → Matrix ι ι ℝ) {R : ℝ} (hR : 1 ≤ R)
    (hDet : ∀ δ > 0, ∀ᶠ n in atTop, ∀ z,
      |(M n z).det| ≤ δ * determinantEnvelope (Fintype.card ι) R) :
    Tendsto (fun n => ∫ z, f z * (M n z).det ∂μ) atTop (𝓝 0) := by
  let N := determinantEnvelope (Fintype.card ι) R
  let C := N * ∫ z, |f z| ∂μ
  have hN : 0 ≤ N := determinantEnvelope_nonneg (zero_le_one.trans hR)
  have hC : 0 ≤ C := mul_nonneg hN (integral_nonneg (fun _ => abs_nonneg _))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(C+1)
  have hden : 0 < C+1 := by linarith
  have hδ : 0 < δ := div_pos hε hden
  filter_upwards [hDet δ hδ] with n hdet
  have hB : |∫ z, f z * (M n z).det ∂μ| ≤ δ*C := by
    have hi : Integrable (fun z => (δ*N)*|f z|) μ := hf.norm.const_mul _
    have hb : ∀ᵐ z ∂μ, ‖f z * (M n z).det‖ ≤ (δ*N)*|f z| :=
      ae_of_all _ fun z => by
        rw [Real.norm_eq_abs,abs_mul,mul_comm]
        exact mul_le_mul_of_nonneg_right (hdet z) (abs_nonneg _)
    simpa only [Real.norm_eq_abs,integral_const_mul,mul_assoc,C] using norm_integral_le_of_norm_le hi hb
  have hStrict : δ*C < ε := calc
    δ*C < δ*(C+1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
    _ = ε := div_mul_cancel₀ _ hden.ne'
  simpa only [Real.dist_eq,sub_zero] using hB.trans_lt hStrict

/-- A bounded signed determinant integral tends to zero when one selected
row vanishes uniformly across the whole terminal carrier. -/
theorem tendsto_weighted_det_zero_of_uniform_small_row
    {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A]
    (μ : Measure A) (f : A → ℝ) (hf : Integrable f μ)
    (M : ℕ → A → Matrix ι ι ℝ) (i : ι) {R : ℝ} (hR : 1 ≤ R)
    (hM : ∀ᶠ n in atTop, ∀ z k, k ≠ i → ∀ l, |M n z k l| ≤ R)
    (hSmall : ∀ δ > 0, ∀ᶠ n in atTop, ∀ z l, |M n z i l| ≤ δ) :
    Tendsto (fun n => ∫ z, f z * (M n z).det ∂μ) atTop (𝓝 0) := by
  apply tendsto_weighted_det_zero_of_eventually_linear_bound μ f hf M hR
  intro δ hδ
  filter_upwards [hM,hSmall δ hδ] with n hm hs z
  exact abs_det_le_of_small_row (M n z) i hR hδ (hm z) (hs z)

/-- A bounded signed determinant integral tends to zero when one pair of
rows coalesces uniformly across the whole terminal carrier. -/
theorem tendsto_weighted_det_zero_of_uniform_close_rows
    {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A]
    (μ : Measure A) (f : A → ℝ) (hf : Integrable f μ)
    (M : ℕ → A → Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j)
    {R : ℝ} (hR : 1 ≤ R)
    (hM : ∀ᶠ n in atTop, ∀ z k l, |M n z k l| ≤ R)
    (hClose : ∀ δ > 0, ∀ᶠ n in atTop, ∀ z l, |M n z i l-M n z j l| ≤ δ) :
    Tendsto (fun n => ∫ z, f z * (M n z).det ∂μ) atTop (𝓝 0) := by
  apply tendsto_weighted_det_zero_of_eventually_linear_bound μ f hf M hR
  intro δ hδ
  filter_upwards [hM,hClose δ hδ] with n hm hc z
  exact abs_det_le_of_close_rows (M n z) hij hR hδ (hm z) (hc z)

end InterlacingDiffusions.Analysis
