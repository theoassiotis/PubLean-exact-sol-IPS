module

public import InfiniteDyson.GaussianMixedChain
public import InfiniteDyson.FiniteGaussianReality
public import InfiniteDyson.FiniteMarkedTransfer

/-! The scalar marked Gaussian transfer used to evaluate the finite Dyson
generating determinant at finitely many prescribed space-time points. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Polynomial

namespace InfiniteDyson

/-- The dual Lagrange polynomial at Gaussian time `t`. -/
def gaussianDualPolynomial {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (t : ℝ≥0) : ℂ[X] :=
  imaginaryGaussianPolynomialTransform t (Lagrange.basis Finset.univ (fun j => (a j : ℂ)) i)

/-- Finite inverse heat transform of one Lagrange interpolation function. -/
def gaussianDualValue {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (t : ℝ≥0) (x : ℝ) : ℂ :=
  (gaussianDualPolynomial a i t).eval (x : ℂ)

theorem integral_gaussianDual_backward {n : ℕ} (a : Fin n → ℝ) (i : Fin n)
    {s t : ℝ≥0} (hst : s < t) (x : ℝ) :
    (∫ y : ℝ, (gaussianPDFReal x (t-s) y : ℂ) * gaussianDualValue a i t y) =
      gaussianDualValue a i s x := by
  unfold gaussianDualValue gaussianDualPolynomial
  have h := integral_gaussianPDFReal_imaginary_transform_backward
    (tsub_pos_of_lt hst).ne' s (Lagrange.basis Finset.univ (fun j => (a j : ℂ)) i) x
  rwa [tsub_add_cancel_of_le hst.le] at h

theorem integral_gaussianPDFReal_comp_times {s t u : ℝ≥0}
    (hst : s < t) (htu : t < u) (x z : ℝ) :
    (∫ y : ℝ, (gaussianPDFReal x (t-s) y : ℂ) * (gaussianPDFReal y (u-t) z : ℂ)) =
      (gaussianPDFReal x (u-s) z : ℂ) := by
  have h := integral_gaussianPDFReal_forward (tsub_pos_of_lt hst).ne'
    (tsub_pos_of_lt htu).ne' x z
  have he : (t-s)+(u-t)=u-s := by
    apply NNReal.eq
    simp only [NNReal.coe_add, NNReal.coe_sub hst.le, NNReal.coe_sub htu.le,
      NNReal.coe_sub (hst.trans htu).le]
    ring
  rwa [he] at h

theorem integrable_gaussianPDFReal_comp_pair (s t : ℝ≥0) (x z : ℝ) :
    Integrable (fun y : ℝ => (gaussianPDFReal x s y : ℂ) * (gaussianPDFReal y t z : ℂ)) := by
  let height := (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹
  have hI : Integrable (fun y => height * gaussianPDFReal x s y) :=
    (integrable_gaussianPDFReal x s).const_mul height
  apply hI.mono'
  · have hm : Measurable (fun y : ℝ => gaussianPDFReal y t z) := by
      exact measurable_uncurry_gaussianPDFReal.comp
        (measurable_id.prodMk (measurable_const.prodMk measurable_const))
    exact ((measurable_gaussianPDFReal x s).complex_ofReal.mul hm.complex_ofReal).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => by
      simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      rw [mul_comm height]
      exact mul_le_mul_of_nonneg_left (gaussianPDFReal_le_height _ _ _) (gaussianPDFReal_nonneg _ _ _)

variable {ι : Type*}

/-- At time `t` a marked scalar reference is Lebesgue measure with one extra
Dirac mass for each selected mark at that time. -/
def observationMarkedMeasure (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ) (t : ℝ≥0) : Measure ℝ :=
  volume + ∑ i ∈ S.filter (fun i => τ i = t), Measure.dirac (z i)

/-- The scalar continuation from `s`. `r i` is the continuation evaluated
at the candidate mark `i`, so the displayed sum uses strictly later marks. -/
def markedGaussianContinuation {n : ℕ} (a : Fin n → ℝ) (j : Fin n)
    (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ) (r : ι → ℂ) (s : ℝ≥0) (x : ℝ) : ℂ :=
  gaussianDualValue a j s x +
    ∑ i ∈ S.filter (fun i => s < τ i), (gaussianPDFReal x (τ i-s) (z i) : ℂ) * r i

theorem measurable_markedGaussianContinuation {n : ℕ} (a : Fin n → ℝ) (j : Fin n)
    (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ) (r : ι → ℂ) (s : ℝ≥0) :
    Measurable (markedGaussianContinuation a j S τ z r s) := by
  unfold markedGaussianContinuation
  have hbase : Measurable (gaussianDualValue a j s) :=
    ((gaussianDualPolynomial a j s).continuous.comp Complex.continuous_ofReal).measurable
  apply hbase.add
  apply Finset.measurable_sum
  intro i _
  have hm : Measurable (fun x : ℝ => gaussianPDFReal x (τ i-s) (z i)) :=
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  exact hm.complex_ofReal.mul measurable_const

/-- The exact Gaussian marked backward step. The chronological condition
says that every mark strictly after `s` occurs at time `t` or later. -/
theorem integral_markedGaussianContinuation_step {n : ℕ} (a : Fin n → ℝ) (j : Fin n)
    (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ) (r : ι → ℂ)
    (hrec : ∀ i ∈ S, r i = markedGaussianContinuation a j S τ z r (τ i) (z i))
    {s t : ℝ≥0} (hst : s < t) (hchron : ∀ i ∈ S, s < τ i → t ≤ τ i) (x : ℝ) :
    (∫ y : ℝ, (gaussianPDFReal x (t-s) y : ℂ) * markedGaussianContinuation a j S τ z r t y
      ∂observationMarkedMeasure S τ z t) = markedGaussianContinuation a j S τ z r s x := by
  classical
  let E := S.filter (fun i => τ i=t)
  let L := S.filter (fun i => t<τ i)
  let p (y : ℝ) : ℂ := gaussianPDFReal x (t-s) y
  let G := markedGaussianContinuation a j S τ z r t
  let f (y : ℝ) (i : ι) : ℂ := (gaussianPDFReal y (τ i-t) (z i) : ℂ) * r i
  let f₀ (y : ℝ) : ℂ := p y * gaussianDualValue a j t y
  have h₀ : Integrable f₀ volume :=
    integrable_gaussianPDFReal_mul_polynomial (gaussianDualPolynomial a j t) x (tsub_pos_of_lt hst).ne'
  have hI (i : ι) : Integrable (fun y => p y * f y i) volume := by
    have h := (integrable_gaussianPDFReal_comp_pair (t-s) (τ i-t) x (z i)).mul_const (r i)
    simpa only [p, f, mul_assoc] using h
  have he (y : ℝ) : p y * G y = f₀ y + ∑ i ∈ L, p y * f y i := by
    simp only [p, G, f₀, L, f, markedGaussianContinuation, mul_add, Finset.mul_sum]
  have hL : Integrable (fun y => ∑ i ∈ L, p y * f y i) volume :=
    integrable_finsetSum L (fun i _ => hI i)
  have hvol : Integrable (fun y => p y * G y) volume :=
    (h₀.add hL).congr (Filter.Eventually.of_forall fun y => (he y).symm)
  have hdirac (i : ι) : Integrable (fun y => p y * G y) (Measure.dirac (z i)) :=
    integrable_dirac enorm_lt_top
  change (∫ y, p y * G y ∂(volume + ∑ i ∈ E, Measure.dirac (z i))) = _
  rw [integral_add_measure hvol (integrable_finsetSum_measure.2 (fun i _ => hdirac i)),
    integral_finsetSum_measure (fun i _ => hdirac i)]
  have hdirac_eval (i : ι) (hi : i ∈ E) :
      (∫ y, p y * G y ∂Measure.dirac (z i)) = (gaussianPDFReal x (τ i-s) (z i) : ℂ) * r i := by
    have hs := Finset.mem_filter.mp hi
    have hR := hrec i hs.1
    rw [hs.2] at hR
    rw [integral_dirac', hs.2]
    · change p (z i) * markedGaussianContinuation a j S τ z r t (z i) = p (z i) * r i
      rw [← hR]
    · exact ((measurable_gaussianPDFReal x (t-s)).complex_ofReal.mul
        (measurable_markedGaussianContinuation a j S τ z r t)).stronglyMeasurable
  have hforward (i : ι) (hi : i ∈ L) :
      (∫ y, p y * f y i) = (gaussianPDFReal x (τ i-s) (z i) : ℂ) * r i := by
    simp only [p, f, ← mul_assoc, integral_mul_const]
    rw [integral_gaussianPDFReal_comp_times hst (Finset.mem_filter.mp hi).2]
  have hbase : (∫ y, f₀ y) = gaussianDualValue a j s x := integral_gaussianDual_backward a j hst x
  have hLeb : (∫ y, p y * G y) = gaussianDualValue a j s x +
      ∑ i ∈ L, (gaussianPDFReal x (τ i-s) (z i) : ℂ) * r i := by
    simp_rw [he, integral_add h₀ hL, integral_finsetSum L (fun i _ => hI i), hbase]
    rw [Finset.sum_congr rfl hforward]
  rw [hLeb, Finset.sum_congr rfl hdirac_eval, add_assoc]
  have hdisj : Disjoint L E := by
    apply Finset.disjoint_left.mpr
    intro i hiL hiE
    exact (ne_of_gt (Finset.mem_filter.mp hiL).2) (Finset.mem_filter.mp hiE).2
  have hunion : L ∪ E = S.filter (fun i => s<τ i) := by
    ext i
    simp only [Finset.mem_union, L, E, Finset.mem_filter, ← and_or_left]
    refine and_congr_right fun hi => ?_
    constructor
    · rintro (hi' | hi')
      · exact hst.trans hi'
      · exact hi' ▸ hst
    · intro hi'
      exact lt_or_eq_of_le' (hchron i hi hi')
  rw [← Finset.sum_union hdisj, hunion]
  rfl

instance observationMarkedMeasure_sigmaFinite (S : Finset ι) (τ : ι → ℝ≥0)
    (z : ι → ℝ) (t : ℝ≥0) : SigmaFinite (observationMarkedMeasure S τ z t) := by
  unfold observationMarkedMeasure
  infer_instance

/-- One member of the actual chronological Gaussian chain with marks. -/
def observationMarkedStep (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ) (s t : ℝ≥0) :
    AndreiefChainStep where
  measure := observationMarkedMeasure S τ z t
  sigmaFinite := inferInstance
  kernel x y := (gaussianPDFReal x (t-s) y : ℂ)

theorem observationMarkedStep_eq_gaussianMarkedStep (S : Finset ι) (τ : ι → ℝ≥0)
    (z : ι → ℝ) (s t : ℝ≥0) :
    ∃ r : ℕ, ∃ points : Fin r → ℝ,
      observationMarkedStep S τ z s t = gaussianMarkedStep (t-s) points := by
  classical
  let E := S.filter (fun i => τ i=t)
  let e := E.equivFin.symm
  refine ⟨E.card, fun i => z (e i).val, ?_⟩
  have hm : observationMarkedMeasure S τ z t = gaussianMarkedMeasure (fun i => z (e i).val) := by
    unfold observationMarkedMeasure gaussianMarkedMeasure
    congr 1
    calc
      (∑ i ∈ E, Measure.dirac (z i)) = ∑ i : E, Measure.dirac (z i) := (Finset.sum_coe_sort E _).symm
      _ = _ := (Equiv.sum_comp e (fun i : E => Measure.dirac (z i))).symm
  unfold observationMarkedStep gaussianMarkedStep
  simp only [hm]

/-- Chronological Gaussian steps beginning at a deterministic source time. -/
def observationMarkedChain (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ) :
    (m : ℕ) → (Fin m → ℝ≥0) → ℝ≥0 → List AndreiefChainStep
  | 0, _, _ => []
  | m+1, t, s => observationMarkedStep S τ z s (t 0) ::
      observationMarkedChain S τ z m (Fin.tail t) (t 0)

/-- Terminal time of the part of the grid still to be integrated. -/
def observationChainTerminal : (m : ℕ) → (Fin m → ℝ≥0) → ℝ≥0 → ℝ≥0
  | 0, _, s => s
  | m+1, t, _ => observationChainTerminal m (Fin.tail t) (t 0)

theorem observationMarkedChain_length (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ)
    {m : ℕ} (t : Fin m → ℝ≥0) (s : ℝ≥0) :
    (observationMarkedChain S τ z m t s).length = m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simp [observationMarkedChain, ih]

theorem observationMarkedChain_isGaussianMarked (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ)
    {m : ℕ} (t : Fin m → ℝ≥0) (ht : StrictMono t) {s : ℝ≥0} (hs : ∀ k, s<t k) :
    IsGaussianMarkedChain (observationMarkedChain S τ z m t s) := by
  induction m generalizing s with
  | zero => intro step hstep; contradiction
  | succ m ih =>
    intro step hstep
    rw [observationMarkedChain, List.mem_cons] at hstep
    rcases hstep with rfl | hrest
    · obtain ⟨r, p, hp⟩ := observationMarkedStep_eq_gaussianMarkedStep S τ z s (t 0)
      exact ⟨r,t 0-s,p,(tsub_pos_of_lt (hs 0)).ne',hp⟩
    · exact ih (Fin.tail t) (ht.comp Fin.strictMono_succ) (s:=t 0)
        (fun k => ht (Fin.succ_pos k)) step hrest

/-- Evaluating the actual mixed-reference scalar chain is the continuation
associated to the finite set of future observation marks. -/
theorem scalarAndreiefChain_eq_markedGaussianContinuation {n : ℕ} (a : Fin n → ℝ) (j : Fin n)
    (S : Finset ι) (τ : ι → ℝ≥0) (z : ι → ℝ) (r : ι → ℂ)
    (hrec : ∀ i ∈ S, r i = markedGaussianContinuation a j S τ z r (τ i) (z i))
    {m : ℕ} (t : Fin m → ℝ≥0) (ht : StrictMono t) {s : ℝ≥0} (hs : ∀ k, s<t k)
    (hmarks : ∀ i ∈ S, s<τ i → ∃ k, τ i=t k) (x : ℝ) :
    scalarAndreiefChain (observationMarkedChain S τ z m t s)
        (gaussianDualValue a j (observationChainTerminal m t s)) x =
      markedGaussianContinuation a j S τ z r s x := by
  induction m generalizing s x with
  | zero =>
    have hnone : S.filter (fun i => s<τ i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨k,_⟩ := hmarks i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
      exact k.elim0
    simp [observationMarkedChain, observationChainTerminal, scalarAndreiefChain,
      markedGaussianContinuation, hnone]
  | succ m ih =>
    have hfst : s<t 0 := hs 0
    have hstep (i : ι) (hi : i ∈ S) (hit : s<τ i) : t 0 ≤ τ i := by
      obtain ⟨k,hk⟩ := hmarks i hi hit
      exact hk ▸ ht.monotone (Fin.zero_le k)
    have hrest (i : ι) (hi : i ∈ S) (hit : t 0<τ i) : ∃ k, τ i=Fin.tail t k := by
      obtain ⟨k,hk⟩ := hmarks i hi (hfst.trans hit)
      revert hk
      refine Fin.cases ?_ (fun k hk => ⟨k,hk⟩) k
      exact fun hk => (ne_of_gt hit hk).elim
    have hsub (y : ℝ) := ih (Fin.tail t) (ht.comp Fin.strictMono_succ) (s:=t 0)
      (fun k => ht (Fin.succ_pos k)) hrest y
    rw [observationMarkedChain, observationChainTerminal, scalarAndreiefChain]
    change (∫ y, (gaussianPDFReal x (t 0-s) y : ℂ) *
      scalarAndreiefChain (observationMarkedChain S τ z m (Fin.tail t) (t 0))
        (gaussianDualValue a j (observationChainTerminal m (Fin.tail t) (t 0))) y
      ∂observationMarkedMeasure S τ z (t 0)) = _
    simp_rw [hsub]
    exact integral_markedGaussianContinuation_step a j S τ z r hrec hfst hstep x

end InfiniteDyson
