module

public import ExactSolIPS.CorrelationSlices
public import ExactSolIPS.ReflectedGapReduction

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Signed factorial densities of the full triangular array on each fixed
selection of row labels. Tests can be any measurable weight bounded by one. -/
def HasReflectedFactorialSlices {N : ℕ} (I : Interval)
    (μ : Measure (ReflectedArray N)) (ρ : ReflectedArray N → ℝ)
    (K : (Fin N × ℝ) → (Fin N × ℝ) → ℝ) : Prop :=
  ∀ (k : ℕ) (ℓ : Fin k → Fin N) (f : (Fin k → ℝ) → ℝ), Measurable f →
    (∀ u, ‖f u‖ ≤ 1) →
    let ν := Measure.pi fun _ : Fin k => volume.restrict I.carrier
    let G := fun u : Fin k → ℝ => f u * fredholmMinor K k (fun i => (ℓ i,u i))
    Integrable G ν ∧ (∫ u, G u ∂ν) =
      ∫ A, ρ A * ∑ e : {e : Fin k ↪ ReflectedArraySite N // ∀ i, (e i).1 = ℓ i},
        f (A ∘ e.val) ∂μ

private def selectedSiteEmbedding {N M : ℕ} (n : Fin M ↪o Fin N) :
    ReflectedSelectedSite n ↪ ReflectedArraySite N where
  toFun a := ⟨n a.1,a.2⟩
  inj' := by
    intro a b h
    rcases a with ⟨j,i⟩
    rcases b with ⟨l,k⟩
    have hj : j = l := n.injective (congrArg Sigma.fst h)
    subst l
    exact Sigma.ext rfl (by simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using h)

private def selectedSiteOf {N M : ℕ} (n : Fin M ↪o Fin N) (j : Fin M)
    (a : ReflectedArraySite N) (ha : a.1 = n j) : ReflectedSelectedSite n :=
  ⟨j, Fin.cast (congrArg (fun l : Fin N => l.val + 1) ha) a.2⟩

private theorem selectedSiteEmbedding_of {N M : ℕ} (n : Fin M ↪o Fin N) (j : Fin M)
    (a : ReflectedArraySite N) (ha : a.1 = n j) :
    selectedSiteEmbedding n (selectedSiteOf n j a ha) = a := by
  apply Sigma.ext ha.symm
  exact (Fin.heq_ext_iff (congrArg (fun l : Fin N => l.val+1) ha.symm)).mpr rfl

private def selectedTupleEquiv {N M k : ℕ} (n : Fin M ↪o Fin N) :
    (Σ ℓ : Fin k → Fin M,
      {e : Fin k ↪ ReflectedArraySite N // ∀ i, (e i).1 = n (ℓ i)}) ≃
      (Fin k ↪ ReflectedSelectedSite n) where
  toFun a :=
    let lift (i : Fin k) : ReflectedSelectedSite n :=
      selectedSiteOf n (a.1 i) (a.2.val i) (a.2.property i)
    have hl (i : Fin k) : selectedSiteEmbedding n (lift i) = a.2.val i := by
      exact selectedSiteEmbedding_of n (a.1 i) (a.2.val i) (a.2.property i)
    ⟨lift, fun i j h => a.2.val.injective (by rw [← hl i, ← hl j, h])⟩
  invFun e := ⟨fun i => (e i).1, ⟨e.trans (selectedSiteEmbedding n), fun _ => rfl⟩⟩
  left_inv a := by
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact selectedSiteEmbedding_of n (a.1 i) (a.2.val i) (a.2.property i)
  right_inv e := by
    apply Function.Embedding.ext
    intro i
    apply Sigma.ext rfl
    exact heq_of_eq (Fin.ext rfl)

private theorem meas_cutoff {M : ℕ} (d : Direction) (z : Fin M → ℝ) :
    Measurable (cutoff d z) := by
  have hz : Measurable (fun u : Fin M × ℝ => z u.1) :=
    (measurable_of_finite z).comp measurable_fst
  cases d
  · exact measurable_const.ite (measurableSet_lt hz measurable_snd) measurable_const
  · exact measurable_const.ite (measurableSet_lt measurable_snd hz) measurable_const

private theorem fredholmMinor_cutoff {N M : ℕ} (d : Direction) (n : Fin M ↪o Fin N)
    (z : Fin M → ℝ) (K : (Fin N × ℝ) → (Fin N × ℝ) → ℝ)
    (k : ℕ) (u : Fin k → Fin M × ℝ) :
    fredholmMinor (cutoffKernel d n z K) k u =
      (∏ i, cutoff d z (u i)) * fredholmMinor K k (fun i => (n (u i).1,(u i).2)) := by
  classical
  let c (i : Fin k) := cutoff d z (u i)
  have hC (i : Fin k) : c i ^ 2 = c i := by
    dsimp only [c]
    cases d <;> simp only [cutoff] <;> split_ifs <;> simp
  have hmat : (fun i j => cutoffKernel d n z K (u i) (u j) : Matrix (Fin k) (Fin k) ℝ) =
      Matrix.diagonal c * (Matrix.of fun i j => K (n (u i).1,(u i).2) (n (u j).1,(u j).2)) *
        Matrix.diagonal c := by
    ext i j
    simp [cutoffKernel,c,Matrix.diagonal_mul,Matrix.mul_diagonal]
  rw [fredholmMinor,hmat,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
  have hprod : (∏ i, c i)^2 = ∏ i, c i := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => hC i
  change ((∏ i, c i) * fredholmMinor K k (fun i => (n (u i).1,(u i).2))) * (∏ i, c i) = _
  rw [mul_right_comm, ← pow_two, hprod]

/-- Signed factorial slices give the exact selected cutoff minors of the
source Fredholm series, including tails of unbounded spatial extent. -/
theorem HasReflectedFactorialSlices.cutoffFactorialIdentities
    {N M : ℕ} {I : Interval} {μ : Measure (ReflectedArray N)} {ρ : ReflectedArray N → ℝ}
    {K : (Fin N × ℝ) → (Fin N × ℝ) → ℝ}
    (h : HasReflectedFactorialSlices I μ ρ K) (hρ : Integrable ρ μ)
    (d : Direction) (n : Fin M ↪o Fin N) (z : Fin M → ℝ) :
    HasReflectedCutoffFactorialIdentities I d n z μ ρ K := by
  classical
  intro k
  let F (u : Fin k → Fin M × ℝ) := fredholmMinor (cutoffKernel d n z K) k u
  let f (ℓ : Fin k → Fin M) (y : Fin k → ℝ) :=
    ∏ i, cutoff d z (ℓ i,y i)
  have hf (ℓ : Fin k → Fin M) : Measurable (f ℓ) := by
    apply Finset.measurable_prod
    intro i _
    exact (meas_cutoff d z).comp (measurable_const.prodMk (measurable_pi_apply i))
  have hB (ℓ : Fin k → Fin M) (y : Fin k → ℝ) : ‖f ℓ y‖ ≤ 1 := by
    unfold f
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => 1) (fun _ _ => norm_nonneg _) ?_).trans_eq (by simp)
    intro i _
    cases d <;> simp only [cutoff] <;> split_ifs <;> simp
  have hSlot (ℓ : Fin k → Fin M) :
      let C := {e : Fin k ↪ ReflectedArraySite N // ∀ i, (e i).1 = n (ℓ i)}
      Integrable (fun (u : Fin k → ℝ) => F (fun i => (ℓ i,u i)))
        (Measure.pi fun _ : Fin k => volume.restrict I.carrier) ∧
      (∫ u : Fin k → ℝ, F (fun i => (ℓ i,u i)) ∂Measure.pi (fun _ : Fin k => volume.restrict I.carrier)) =
        ∫ A, ρ A * ∑ e : C, f ℓ (A ∘ e.val) ∂μ := by
    simpa only [F, fredholmMinor_cutoff, f, Function.comp_apply] using
      h k (n ∘ ℓ) (f ℓ) (hf ℓ) (hB ℓ)
  have hFull := integral_correlationReference_eq_sum_integrable_slices F (fun ℓ => (hSlot ℓ).1)
  refine ⟨hFull.1,?_⟩
  change (∫ u, F u ∂Measure.pi (fun _ : Fin k => spaceMeasure I M)) = _
  rw [hFull.2]
  simp_rw [(hSlot _).2]
  let C (ℓ : Fin k → Fin M) := {e : Fin k ↪ ReflectedArraySite N // ∀ i, (e i).1 = n (ℓ i)}
  have htest (ℓ : Fin k → Fin M) (e : C ℓ) :
      Integrable (fun A => ρ A * f ℓ (A ∘ e.val)) μ :=
    hρ.mul_bdd ((hf ℓ).comp (Measurable.of_eval fun i => measurable_pi_apply (e.val i))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun A => hB ℓ (A ∘ e.val))
  have hint (ℓ : Fin k → Fin M) :
      Integrable (fun A => ρ A * ∑ e : C ℓ, f ℓ (A ∘ e.val)) μ := by
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun e _ => htest ℓ e
  rw [← integral_finsetSum _ (fun ℓ _ => hint ℓ)]
  apply integral_congr_ae
  filter_upwards [] with A
  simp_rw [← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ e : (Σ ℓ : Fin k → Fin M, C ℓ), f e.1 (A ∘ e.2.val) := by
      simp only [Fintype.sum_sigma]
    _ = _ := by
      unfold distinctTupleWeight
      apply Fintype.sum_equiv (selectedTupleEquiv n)
      intro e
      unfold f reflectedArrayWeight
      apply Finset.prod_congr rfl
      intro i _
      apply congrArg (cutoff d z)
      apply Prod.ext
      · rfl
      · exact congrArg A (selectedSiteEmbedding_of n (e.1 i) (e.2.val i) (e.2.property i)).symm

end
end ExactSolIPS
