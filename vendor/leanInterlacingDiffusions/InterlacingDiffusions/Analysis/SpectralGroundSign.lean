module

public import InterlacingDiffusions.Analysis.SpectralGroundStateOrthonormality
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! The sign of the first spectral determinant in Corollary 3.37 of
arXiv:1607.07182v3 follows from the scalar spectral expansion and positivity
of the killed kernel. Rescaling the rows after a fixed change of basis
avoids a termwise integration of the chamber survival expansion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace InterlacingDiffusions

private theorem summable_abs_spectral_cross
    (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (x y : ℝ)
    (hx : Summable (fun k => Real.exp (-lam k) * φ k x * φ k x))
    (hy : Summable (fun k => Real.exp (-lam k) * φ k y * φ k y)) :
    Summable (fun k => |Real.exp (-lam k) * φ k x * φ k y|) := by
  refine (hx.add hy).of_nonneg_of_le (fun _ => abs_nonneg _) fun k => ?_
  simp only [abs_mul,abs_of_pos (Real.exp_pos _)]
  have h : |φ k x| * |φ k y| ≤ (φ k x)^2 + (φ k y)^2 := by
    nlinarith only [sq_nonneg (|φ k x|-|φ k y|),sq_abs (φ k x),sq_abs (φ k y),
      sq_nonneg (φ k x),sq_nonneg (φ k y)]
  calc
    Real.exp (-lam k) * |φ k x| * |φ k y|
        ≤ Real.exp (-lam k) * ((φ k x)^2 + (φ k y)^2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by ring

/-- A scalar series whose lower modes vanish converges after the rescaling
which fixes its first possible mode. Absolute summability is used only at
unit time. -/
private theorem tendsto_rescaled_spectral_row (lam c : ℕ → ℝ) (hlam : StrictMono lam)
    (i : ℕ) (hBefore : ∀ k < i, c k = 0)
    (hAbs : Summable (fun k => |Real.exp (-lam k) * c k|)) :
    Tendsto (fun t : ℝ => ∑' k, Real.exp ((lam i-lam k)*t) * c k) atTop (𝓝 (c i)) := by
  let g (k : ℕ) := if k = i then c i else 0
  have he : (∑' k, g k) = c i := by
    rw [tsum_eq_single i]
    · simp [g]
    · exact fun k h => ite_eq_right h
  rw [← he]
  apply tendsto_tsum_of_dominated_convergence (bound := fun k => Real.exp (lam i) * |Real.exp (-lam k) * c k|)
    (hAbs.mul_left _)
  · intro k
    rcases lt_trichotomy k i with h | rfl | h
    · simp only [hBefore k h, mul_zero, g, ite_eq_right h.ne]
      exact tendsto_const_nhds
    · simp [g]
    · have hp : 0 < lam k - lam i := sub_pos.mpr (hlam h)
      have hExp :
          Tendsto (fun t : ℝ => Real.exp ((lam i-lam k)*t)) atTop (𝓝 0) := by
        convert Real.tendsto_exp_neg_atTop_nhds_zero.comp
          ((tendsto_const_mul_atTop_of_pos hp).mpr (tendsto_id (α := ℝ))) using 1
        funext t
        dsimp only [Function.comp_apply,id_eq]
        congr 1
        ring
      simpa only [g,ite_eq_right h.ne',zero_mul] using hExp.mul_const (c k)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht k
    by_cases hk : k < i
    · simp only [hBefore k hk,mul_zero,norm_zero,abs_zero,le_refl]
    · have h : lam i-lam k ≤ 0 := sub_nonpos.mpr (hlam.monotone (Nat.le_of_not_gt hk))
      have hExp : Real.exp ((lam i-lam k)*t) ≤ Real.exp (lam i) * Real.exp (-lam k) := by
        rw [← Real.exp_add,Real.exp_le_exp]
        have hh := mul_le_mul_of_nonpos_left ht h
        linarith only [hh]
      simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),← mul_assoc]
      exact mul_le_mul_of_nonneg_right hExp (abs_nonneg _)

/-- Leading determinant term at an anchor where the first scalar
eigenfunction matrix is nonsingular. The pointwise scalar expansion is
supplied as actual infinite sums. The diagonal instances provide all
absolute summability used in this proof. -/
theorem tendsto_rescaled_spectralDeterminant_kernel
    {n : ℕ} (lam : ℕ → ℝ) (hlam : StrictMono lam)
    (φ : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ)
    (x y : Fin n → ℝ)
    (hxy : ∀ t > 0, ∀ i j, HasSum (fun k => Real.exp (-lam k*t)*φ k (x i)*φ k (y j))
      (q t (x i) (y j)))
    (hxx : ∀ i, Summable (fun k => Real.exp (-lam k)*φ k (x i)*φ k (x i)))
    (hyy : ∀ j, Summable (fun k => Real.exp (-lam k)*φ k (y j)*φ k (y j)))
    (hx : spectralDeterminant (fun i : Fin n => φ i.val) x ≠ 0) :
    Tendsto (fun t : ℝ => Real.exp ((∑ i : Fin n, lam i.val)*t) * determinantKernel (q t) x y)
      atTop (𝓝 (spectralDeterminant (fun i : Fin n => φ i.val) x *
        spectralDeterminant (fun i : Fin n => φ i.val) y)) := by
  classical
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => φ j.val (x i))
  let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => φ i.val (y j))
  let A (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => q t (x i) (y j))
  let C : Matrix (Fin n) (Fin n) ℝ := X⁻¹
  let M (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of (fun i j => Real.exp (lam i.val*t) * (C * A t) i j)
  let u (i : Fin n) (k : ℕ) := ∑ l : Fin n, C i l * φ k (x l)
  have hXd : X.det = spectralDeterminant (fun i : Fin n => φ i.val) x := by
    rw [← Matrix.det_transpose]
    rfl
  have hCX : C * X = 1 := Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr (hXd ▸ hx))
  have hu (i j : Fin n) : u i j.val = if i = j then 1 else 0 := by
    simpa only [u,X,Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply] using
      congrArg (fun Z : Matrix (Fin n) (Fin n) ℝ => Z i j) hCX
  have hM : Tendsto M atTop (𝓝 Y) := by
    apply tendsto_pi_nhds.2
    intro i
    apply tendsto_pi_nhds.2
    intro j
    let f (k : ℕ) := u i k * φ k (y j)
    have hBefore (k : ℕ) (hk : k < i.val) : f k = 0 := by
      let d : Fin n := ⟨k,hk.trans i.isLt⟩
      have he : i ≠ d := fun h => hk.ne (congrArg Fin.val h).symm
      change u i d.val * φ k (y j) = 0
      rw [hu,ite_eq_right he,zero_mul]
    have hAbsS (l : Fin n) : Summable (fun k =>
        |C i l| * |Real.exp (-lam k)*φ k (x l)*φ k (y j)|) :=
      (summable_abs_spectral_cross lam φ (x l) (y j) (hxx l) (hyy j)).mul_left _
    have hAbs : Summable (fun k => |Real.exp (-lam k) * f k|) := by
      refine (summable_sum (s := Finset.univ) (fun l _ => hAbsS l)).of_nonneg_of_le
        (fun _ => abs_nonneg _) fun k => ?_
      have h : Real.exp (-lam k) * f k =
          ∑ l : Fin n, C i l * (Real.exp (-lam k)*φ k (x l)*φ k (y j)) := by
        simp only [f,u,Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
      rw [h]
      simpa only [abs_mul] using
        Finset.abs_sum_le_sum_abs (fun l : Fin n => C i l *
          (Real.exp (-lam k)*φ k (x l)*φ k (y j))) Finset.univ
    have hlim := tendsto_rescaled_spectral_row lam f hlam i.val hBefore hAbs
    have hfi : f i.val = Y i j := by simp [f,hu,Y]
    rw [hfi] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsum : HasSum (fun k => ∑ l : Fin n, C i l *
        (Real.exp (-lam k*t)*φ k (x l)*φ k (y j))) ((C * A t) i j) := by
      simpa only [A,Matrix.mul_apply,Matrix.of_apply] using
        (hasSum_sum (s := Finset.univ) fun l _ => (hxy t ht l j).mul_left (C i l))
    have hS := hsum.mul_left (Real.exp (lam i.val*t))
    have hTerm (k : ℕ) :
        Real.exp (lam i.val*t) * (∑ l : Fin n, C i l *
          (Real.exp (-lam k*t)*φ k (x l)*φ k (y j))) =
        Real.exp ((lam i.val-lam k)*t) * f k := by
      simp only [f,u,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [show ((lam i.val-lam k)*t) = lam i.val*t+(-lam k*t) by ring,Real.exp_add]
      ring
    exact ((hS.congr_fun fun k => (hTerm k).symm).tsum_eq : _ = M t i j)
  have hlim := (continuous_id.matrix_det.tendsto Y).comp hM
  change Tendsto _ atTop (𝓝 (spectralDeterminant (fun i : Fin n => φ i.val) x * Y.det))
  rw [← hXd]
  apply (hlim.const_mul X.det).congr
  intro t
  have hDCX : X.det * C.det = 1 := by
    rw [mul_comm,← Matrix.det_mul,hCX,Matrix.det_one]
  calc
    X.det * (M t).det =
        X.det * ((∏ i : Fin n, Real.exp (lam i.val*t)) * (C*A t).det) := by
      change X.det * (Matrix.of (fun i j => Real.exp (lam i.val*t) * (C*A t) i j)).det = _
      rw [Matrix.det_mul_column]
    _ = _ := by
      rw [Matrix.det_mul,← Real.exp_sum,← Finset.sum_mul]
      calc
        _ = (X.det * C.det) * (Real.exp ((∑ i : Fin n, lam i.val)*t) * (A t).det) := by ring
        _ = _ := by rw [hDCX,one_mul]; rfl


/-- The paper states convergence of scalar partial sums. Nonnegative
diagonal terms imply absolute summability of the cross series, so its
ordinary limit is also its `HasSum` value. -/
theorem scalar_spectral_hasSum_on
    (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ) (I : Set ℝ)
    (hExpansion : ∀ t > 0, ∀ x ∈ I, ∀ y ∈ I,
      Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, Real.exp (-lam k*t)*φ k x*φ k y)
        atTop (𝓝 (q t x y))) :
    ∀ t > 0, ∀ x ∈ I, ∀ y ∈ I,
      HasSum (fun k => Real.exp (-lam k*t)*φ k x*φ k y) (q t x y) := by
  intro t ht x hx y hy
  have hdiag (z : ℝ) (hz : z ∈ I) :
      Summable (fun k => Real.exp (-(lam k*t))*φ k z*φ k z) := by
    apply HasSum.summable (a := q t z z)
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => ?_) (q t z z)).mpr
    · simpa only [neg_mul] using hExpansion t ht z hz z hz
    · rw [mul_assoc,← pow_two]
      exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hAbs := summable_abs_spectral_cross (fun k => lam k*t) φ x y (hdiag x hx) (hdiag y hy)
  have hS : Summable (fun k => Real.exp (-lam k*t)*φ k x*φ k y) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs,neg_mul] using hAbs)
  rw [← tendsto_nhds_unique hS.tendsto_sum_tsum_nat (hExpansion t ht x hx y hy)]
  exact hS.hasSum

/-- The scalar expansion gives an actual L² row and the actual scalar
eigenrelation. The diagonal at twice the elapsed time supplies the squared
coefficient sum. An a.e. subsequence identifies the L² limit with the
pointwise row, so no integral is exchanged with an unbounded series. -/
theorem memLp_scalar_spectralRow_and_eigen_of_expansion
    (μ : Measure ℝ) (I : Set ℝ) (hI : ∀ᵐ x ∂μ, x ∈ I)
    (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ)
    (hExpansion : ∀ t > 0, ∀ x ∈ I, ∀ y ∈ I,
      Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, Real.exp (-lam k*t)*φ k x*φ k y)
        atTop (𝓝 (q t x y)))
    (hLp : ∀ k, MemLp (φ k) 2 μ)
    (horth : ∀ k l, ∫ y, φ k y * φ l y ∂μ = if k = l then 1 else 0)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ I) :
    MemLp (q t x) 2 μ ∧ ∀ j : ℕ,
      Integrable (fun y => q t x y*φ j y) μ ∧
      (∫ y, q t x y*φ j y ∂μ) = Real.exp (-lam j*t)*φ j x := by
  let e (k : ℕ) : Lp ℝ 2 μ := (hLp k).toLp (φ k)
  let c (k : ℕ) := Real.exp (-lam k*t)*φ k x
  have hcSquare : Summable (fun k => ‖c k‖^2) := by
    apply ((scalar_spectral_hasSum_on lam φ q I hExpansion)
      (2*t) (by positivity) x hx x hx).summable.congr
    intro k
    simp only [Real.norm_eq_abs,sq_abs,c,mul_pow]
    rw [show (-lam k*(2*t)) = (-lam k*t)+(-lam k*t) by ring,Real.exp_add]
    ring
  have hE (k : ℕ) : e k =ᵐ[μ] φ k := (hLp k).coeFn_toLp
  have hOrth : Orthonormal ℝ e := by
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [← horth i j,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hE i,hE j] with y hi hj
    rw [hi,hj,RCLike.inner_apply,conj_trivial,mul_comm]
  have hs : Summable (fun k => c k • e k) := by
    simpa only [LinearIsometry.toSpanSingleton_apply] using
      (hOrth.orthogonalFamily.summable_iff_norm_sq_summable c).mpr hcSquare
  let G : Lp ℝ 2 μ := ∑' k, c k • e k
  let g (m : ℕ) : Lp ℝ 2 μ := ∑ k ∈ Finset.range m, c k • e k
  have hG : Tendsto g atTop (𝓝 G) := hs.tendsto_sum_tsum_nat
  have hPartial (m : ℕ) : g m =ᵐ[μ] (fun y => ∑ k ∈ Finset.range m, c k*φ k y) := by
    have hsmul (k : ℕ) : (c k • e k : Lp ℝ 2 μ) =ᵐ[μ] (fun y => c k*φ k y) := by
      filter_upwards [Lp.coeFn_smul (c k) (e k),hE k] with y hs he
      exact hs.trans (congrArg (fun z => c k • z) he)
    filter_upwards [Lp.coeFn_finsetSum (Finset.range m) (fun k => c k • e k),
      ae_all_iff.mpr hsmul] with y hsum he
    exact hsum.trans (by simpa only [Finset.sum_apply] using Finset.sum_congr rfl fun k _ => he k)
  obtain ⟨ns,hn,hns⟩ := (tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae'
  have hGG : G =ᵐ[μ] q t x := by
    filter_upwards [hI,hns,ae_all_iff.mpr hPartial] with y hy hg he
    have h := (hExpansion t ht x hx y hy).comp hn
    exact tendsto_nhds_unique
      (hg.congr fun m => he (ns m)) h
  have hRow : MemLp (q t x) 2 μ := (Lp.memLp G).ae_eq hGG
  refine ⟨hRow,fun j => ⟨hRow.integrable_mul (hLp j),?_⟩⟩
  have heigen : inner ℝ (e j) G = c j := by
    let L := innerSL ℝ (e j)
    change L G = c j
    rw [show G = ∑' k, c k • e k from rfl,L.map_tsum hs,tsum_eq_single j]
    · rw [show L (c j • e j) = inner ℝ (e j) (c j • e j) from rfl,
        inner_smul_right,orthonormal_iff_ite.mp hOrth j j,ite_eq_left rfl,mul_one]
    · intro k hk
      rw [show L (c k • e k) = inner ℝ (e j) (c k • e k) from rfl,
        inner_smul_right,orthonormal_iff_ite.mp hOrth j k,ite_eq_right hk.symm,mul_zero]
  calc
    _ = inner ℝ (e j) G := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hGG,hE j] with y hg he
      rw [hg,he,RCLike.inner_apply,conj_trivial]
    _ = _ := heigen

theorem ae_orderedSpectralMeasure_interior {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] {I : Set ℝ} (hI : ∀ᵐ x ∂μ, x ∈ I) :
    ∀ᵐ x ∂orderedSpectralMeasure μ n, x ∈ strictChamber n ∧ ∀ i, x i ∈ I := by
  have hp : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), ∀ i, x i ∈ I :=
    ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := i)).eventually hI
  exact (ae_restrict_mem (measurableSet_strictChamber n)).and (ae_restrict_of_ae hp)

/-- Nonnegativity of the actual killed rows forces the first spectral
determinant to have one sign a.e. on the strict chamber. The scalar
spectral expansion and the killed density's sign are explicit inputs. -/
theorem exists_sign_spectralDeterminant_nonneg_ae
    {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ] (I : Set ℝ) (hI : ∀ᵐ x ∂μ, x ∈ I)
    (lam : ℕ → ℝ) (hlam : StrictMono lam)
    (φ : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ)
    (hExpansion : ∀ t > 0, ∀ x ∈ I, ∀ y ∈ I,
      Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, Real.exp (-lam k*t)*φ k x*φ k y)
        atTop (𝓝 (q t x y)))
    (hNonzero : ¬ spectralDeterminant (fun i : Fin n => φ i.val) =ᵐ[orderedSpectralMeasure μ n] 0)
    (hNonneg : ∀ t > 0, ∀ x ∈ strictChamber n, (∀ i, x i ∈ I) →
      ∀ᵐ y ∂orderedSpectralMeasure μ n, 0 ≤ determinantKernel (q t) x y) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ᵐ x ∂orderedSpectralMeasure μ n, 0 ≤ s * spectralDeterminant (fun i : Fin n => φ i.val) x := by
  let H := spectralDeterminant (fun i : Fin n => φ i.val)
  have hc := ae_orderedSpectralMeasure_interior (n := n) μ hI
  have hAnchor : ∃ x : Fin n → ℝ, x ∈ strictChamber n ∧ (∀ i, x i ∈ I) ∧ H x ≠ 0 := by
    by_contra h
    apply hNonzero
    filter_upwards [hc] with x hx
    by_contra he
    exact h ⟨x,hx.1,hx.2,he⟩
  obtain ⟨x,hx,hxI,hx0⟩ := hAnchor
  have hExp := scalar_spectral_hasSum_on lam φ q I hExpansion
  have hNat (k : ℕ) : ∀ᵐ y ∂orderedSpectralMeasure μ n, 0 ≤ determinantKernel (q ((k:ℝ)+1)) x y :=
    hNonneg ((k:ℝ)+1) (by positivity) x hx hxI
  have hprod : ∀ᵐ y ∂orderedSpectralMeasure μ n, 0 ≤ H x * H y := by
    filter_upwards [hc,ae_all_iff.mpr hNat] with y hy hn
    have hdiag (z : ℝ) (hz : z ∈ I) :
        Summable (fun k => Real.exp (-lam k) * φ k z * φ k z) := by
      simpa only [mul_one] using (hExp 1 zero_lt_one z hz z hz).summable
    have hlim := tendsto_rescaled_spectralDeterminant_kernel lam hlam φ q x y
      (fun t ht i j => hExp t ht _ (hxI i) _ (hy.2 j))
      (fun i => hdiag _ (hxI i))
      (fun j => hdiag _ (hy.2 j)) hx0
    have htime : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    exact ge_of_tendsto (hlim.comp htime)
      (.of_forall fun k => mul_nonneg (Real.exp_pos _).le (hn k))
  by_cases hs : 0 < H x
  · exact ⟨1,Or.inl rfl,hprod.mono fun y hy => by
      rw [one_mul]
      exact nonneg_of_mul_nonneg_right hy hs⟩
  · have hn : H x < 0 := (le_of_not_gt hs).lt_of_ne hx0
    exact ⟨-1,Or.inr rfl,hprod.mono fun y hy => by
      rw [neg_one_mul]
      exact neg_nonneg.mpr (nonpos_of_mul_nonneg_right hy hn)⟩

/-- Under the scalar spectral expansion, the normalized first
determinant has a strictly positive orientation on the open strict
chamber. The actual first eigenrelations and strict killed kernel
positivity are used at one positive time. -/
theorem exists_sign_spectralDeterminant_pos_of_expansion
    {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (I : Set ℝ) (hI : ∀ᵐ x ∂μ, x ∈ I)
    (lam : ℕ → ℝ) (hlam : StrictMono lam)
    (φ : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ)
    (hExpansion : ∀ t > 0, ∀ x ∈ I, ∀ y ∈ I,
      Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, Real.exp (-lam k*t)*φ k x*φ k y)
        atTop (𝓝 (q t x y)))
    (hLp : ∀ k, MemLp (φ k) 2 μ)
    (horth : ∀ k l, ∫ y, φ k y * φ l y ∂μ = if k = l then 1 else 0)
    (hNonneg : ∀ t > 0, ∀ x ∈ strictChamber n, (∀ i, x i ∈ I) →
      ∀ᵐ y ∂orderedSpectralMeasure μ n, 0 ≤ determinantKernel (q t) x y)
    {t₀ : ℝ}
    (hInt : ∀ x ∈ strictChamber n, (∀ i, x i ∈ I) → ∀ i j : Fin n,
      Integrable (fun y => q t₀ (x i) y * φ j.val y) μ)
    (hEigen : ∀ x ∈ strictChamber n, (∀ i, x i ∈ I) → ∀ i j : Fin n,
      ∫ y, q t₀ (x i) y * φ j.val y ∂μ = Real.exp (-lam j.val*t₀) * φ j.val (x i))
    (hPos : ∀ x ∈ strictChamber n, (∀ i, x i ∈ I) →
      ∀ᵐ y ∂orderedSpectralMeasure μ n, 0 < determinantKernel (q t₀) x y) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ x ∈ strictChamber n, (∀ i, x i ∈ I) →
        0 < s * spectralDeterminant (fun i : Fin n => φ i.val) x := by
  let H := spectralDeterminant (fun i : Fin n => φ i.val)
  have hnorm : ∫ y, (H y)^2 ∂orderedSpectralMeasure μ n = 1 := by
    apply integral_selected_spectralDeterminant_sq_eq_one μ φ Fin.val Fin.val_injective
    · exact fun i j => (hLp i).integrable_mul (hLp j)
    · exact horth
  have hNonzero : ¬ H =ᵐ[orderedSpectralMeasure μ n] 0 :=
    spectralDeterminant_not_ae_zero_of_normalized μ _ hnorm
  obtain ⟨s,hs,hSign⟩ := exists_sign_spectralDeterminant_nonneg_ae
    μ I hI lam hlam φ q hExpansion hNonzero hNonneg
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hNonSignZero : ¬ (fun x => s * H x) =ᵐ[orderedSpectralMeasure μ n] 0 := by
    intro hz
    apply hNonzero
    filter_upwards [hz] with y hy
    exact (mul_eq_zero.mp hy).resolve_left hs0
  refine ⟨s,hs,fun x hx hxI => ?_⟩
  let k := determinantKernel (q t₀) x
  let ρ := Real.exp (-(∑ i : Fin n, lam i.val)*t₀)
  have hInt' := integrable_spectralDeterminant_km μ (q t₀) (fun i => φ i.val) x (hInt x hx hxI)
  have hIntSigned : Integrable (fun y => k y*(s*H y)) (orderedSpectralMeasure μ n) := by
    simpa only [k,H,mul_left_comm] using hInt'.const_mul s
  have hEigen' : ∫ y, k y*(s*H y) ∂orderedSpectralMeasure μ n = ρ * (s*H x) := by
    simp_rw [mul_left_comm (k _),integral_const_mul]
    rw [integral_spectralDeterminant_km_exp μ (q t₀) (fun i => φ i.val)
      (fun i => lam i.val) t₀ x (hInt x hx hxI) (hEigen x hx hxI)]
    exact mul_left_comm s ρ (H x)
  exact pos_of_positive_kernel_eigenrelation (orderedSpectralMeasure μ n)
    (fun y => s*H y) k ρ (s*H x) hSign hNonSignZero (hPos x hx hxI) hIntSigned hEigen' (Real.exp_pos _)

/-- In the presence of the scalar orthonormal expansion, the strict
orientation needs only the nonnegative actual killed rows and a single
time whose rows have strictly positive density. -/
theorem exists_sign_spectralDeterminant_pos_of_scalar_expansion
    {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (I : Set ℝ) (hI : ∀ᵐ x ∂μ, x ∈ I)
    (lam : ℕ → ℝ) (hlam : StrictMono lam)
    (φ : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ)
    (hExpansion : ∀ t > 0, ∀ x ∈ I, ∀ y ∈ I,
      Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, Real.exp (-lam k*t)*φ k x*φ k y)
        atTop (𝓝 (q t x y)))
    (hLp : ∀ k, MemLp (φ k) 2 μ)
    (horth : ∀ k l, ∫ y, φ k y * φ l y ∂μ = if k = l then 1 else 0)
    (hNonneg : ∀ t > 0, ∀ x ∈ strictChamber n, (∀ i, x i ∈ I) →
      ∀ᵐ y ∂orderedSpectralMeasure μ n, 0 ≤ determinantKernel (q t) x y)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hPos : ∀ x ∈ strictChamber n, (∀ i, x i ∈ I) →
      ∀ᵐ y ∂orderedSpectralMeasure μ n, 0 < determinantKernel (q t₀) x y) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ x ∈ strictChamber n, (∀ i, x i ∈ I) →
        0 < s * spectralDeterminant (fun i : Fin n => φ i.val) x := by
  have hRow {x : ℝ} (hx : x ∈ I) :=
    memLp_scalar_spectralRow_and_eigen_of_expansion μ I hI lam φ q hExpansion hLp horth ht₀ hx
  exact exists_sign_spectralDeterminant_pos_of_expansion μ I hI lam hlam φ q hExpansion hLp horth
    hNonneg (fun x _ h i j => ((hRow (h i)).2 j.val).1)
    (fun x _ h i j => ((hRow (h i)).2 j.val).2) hPos

end InterlacingDiffusions
