module

public import InterlacingDiffusions.Analysis.SpectralGroundDiagonal
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity
import Mathlib.Tactic

/-! A strictly positive diagonal and full chamber support suffice for
strict positivity of the oriented first spectral determinant. The proof
does not require an everywhere strictly positive killed kernel. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal

namespace InterlacingDiffusions

/-- The open strict chamber over an interval is convex. -/
theorem convex_interiorStrictChamber {I : Set ℝ} (hI : Convex ℝ I) (n : ℕ) :
    Convex ℝ (interiorStrictChamber I n) := by
  intro x hx y hy s t hs ht hst
  refine ⟨?_,fun i => hI (hx.2 i) (hy.2 i) hs ht hst⟩
  intro i j hij
  change s*x i+t*y i < s*x j+t*y j
  have hx' := sub_pos.mpr (hx.1 hij)
  have hy' := sub_pos.mpr (hy.1 hij)
  by_cases hp : 0 < s
  · nlinarith only [mul_pos hp hx',mul_nonneg ht hy'.le]
  · have hp' : 0 < t := by linarith only [le_of_not_gt hp,hst]
    nlinarith only [mul_nonneg hs hx'.le,mul_pos hp' hy']

/-- The product speed reference charges every nonempty open subset of the
strict interior when the scalar reference charges interior neighborhoods. -/
theorem orderedSpectralMeasure_pos_of_chamber_open {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] (I : Set ℝ)
    (hSupport : ∀ x ∈ I, ∀ V : Set ℝ, IsOpen V → x ∈ V → 0 < μ V)
    (V : Set (Fin n → ℝ)) (hV : IsOpen V) (hsub : V ⊆ interiorStrictChamber I n)
    (hne : V.Nonempty) :
    0 < orderedSpectralMeasure μ n V := by
  classical
  obtain ⟨x,hx⟩ := hne
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx)
  have hp : 0 < (Measure.pi (fun _ : Fin n => μ)) (Metric.ball x δ) := by
    rw [Measure.pi_ball (fun _ : Fin n => μ) x hδ]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    exact fun i _ =>
      (hSupport (x i) ((hsub hx).2 i) _ Metric.isOpen_ball (Metric.mem_ball_self hδ)).ne'
  rw [orderedSpectralMeasure,Measure.restrict_apply hV.measurableSet,
    inter_eq_left.mpr (fun y hy => (hsub hy).1)]
  exact hp.trans_le (measure_mono hBall)

/-- A continuous, nonnegative eigenfunction with a nonzero value has no
interior zero on a connected carrier if the nonnegative kernel has a
continuous row with positive diagonal. -/
theorem pos_of_local_diagonal_eigenrelation
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) {D : Set α} (hD : IsOpen D) (hconn : IsPreconnected D)
    (hSupport : ∀ V : Set α, IsOpen V → V ⊆ D → V.Nonempty → 0 < μ V)
    (H : α → ℝ) (k : α → α → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hH : ContinuousOn H D) (hH0 : ∀ᵐ x ∂μ, 0 ≤ H x)
    (hAnchor : ∃ x ∈ D, H x ≠ 0)
    (hk : ∀ x ∈ D, ContinuousOn (k x) D)
    (hk0 : ∀ x ∈ D, ∀ᵐ y ∂μ, 0 ≤ k x y)
    (hkDiag : ∀ x ∈ D, 0 < k x x)
    (hInt : ∀ x ∈ D, Integrable (fun y => k x y * H y) μ)
    (hEigen : ∀ x ∈ D, (∫ y, k x y * H y ∂μ) = ρ * H x) :
    ∀ x ∈ D, 0 < H x := by
  let Z := D ∩ {x | H x = 0}
  let P := D ∩ H ⁻¹' Ioi 0
  have hPosOpen : IsOpen P := hH.isOpen_inter_preimage hD isOpen_Ioi
  have hNonneg (x : α) (hx : x ∈ D) : 0 ≤ᵐ[μ] fun y => k x y * H y := by
    filter_upwards [hk0 x hx,hH0] with y hy hy'
    exact mul_nonneg hy hy'
  have hPointNonneg (x : α) (hx : x ∈ D) : 0 ≤ H x := by
    have h := integral_nonneg_of_ae (hNonneg x hx)
    rw [hEigen x hx] at h
    exact nonneg_of_mul_nonneg_right h hρ
  have hZeroOpen : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    let U := D ∩ (k x) ⁻¹' Ioi 0
    have hUOpen : IsOpen U := (hk x hx.1).isOpen_inter_preimage hD isOpen_Ioi
    have hxU : x ∈ U := ⟨hx.1,hkDiag x hx.1⟩
    apply Filter.mem_of_superset (hUOpen.mem_nhds hxU)
    intro y hy
    refine ⟨hy.1,?_⟩
    by_contra he
    change H y ≠ 0 at he
    have hyP : y ∈ P := ⟨hy.1,(hPointNonneg y hy.1).lt_of_ne he.symm⟩
    have hI : ∫ z, k x z * H z ∂μ = 0 := by rw [hEigen x hx.1,hx.2,mul_zero]
    have hAE := (integral_eq_zero_iff_of_nonneg_ae (hNonneg x hx.1) (hInt x hx.1)).mp hI
    have hMass := hSupport (U ∩ P) (hUOpen.inter hPosOpen) (fun _ h => h.1.1) ⟨y,hy,hyP⟩
    have hNo : (U ∩ P) ⊆ {z | ¬ k x z * H z = 0} := by
      intro z hz
      exact (mul_pos hz.1.2 hz.2.2).ne'
    exact hMass.ne' (measure_mono_null hNo (ae_iff.mp hAE))
  have hDisj : Disjoint Z P := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact (ne_of_gt hx'.2) hx.2
  have hCover : D ⊆ Z ∪ P := by
    intro x hx
    exact (hPointNonneg x hx).eq_or_lt.elim
      (fun h => Or.inl ⟨hx,h.symm⟩) (fun h => Or.inr ⟨hx,h⟩)
  have hSub := hconn.subset_or_subset hZeroOpen hPosOpen hDisj hCover
  obtain ⟨y,hy,hy0⟩ := hAnchor
  exact fun x hx => (hSub.resolve_left (fun h => hy0 (h hy).2) hx).2

/-- Strict positivity of an orientation of the first determinant on the
open strict chamber. The actual scalar expansion, its initial trace, and
nonnegativity of the killed chamber kernel are the analytic inputs.
Strict positivity of its rows does not enter as a hypothesis. -/
theorem exists_sign_spectralDeterminant_pos_of_scalar_initial_trace
    {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (I : Set ℝ) (hOpen : IsOpen I) (hConvex : Convex ℝ I)
    (hI : ∀ᵐ x ∂μ, x ∈ I)
    (hSupport : ∀ x ∈ I, ∀ V : Set ℝ, IsOpen V → x ∈ V → 0 < μ V)
    (lam : ℕ → ℝ) (hlam : StrictMono lam)
    (φ : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ)
    (hExpansion : ∀ t > 0, ∀ x ∈ I, ∀ y ∈ I,
      Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, Real.exp (-lam k*t)*φ k x*φ k y)
        atTop (𝓝 (q t x y)))
    (hLp : ∀ k, MemLp (φ k) 2 μ)
    (horth : ∀ k l, ∫ y, φ k y * φ l y ∂μ = if k = l then 1 else 0)
    (hPhiCont : ∀ i : Fin n, ContinuousOn (φ i.val) I)
    (hRows : ∀ t > 0, ∀ x ∈ I, Integrable (q t x) μ)
    (hTrace : ∀ x ∈ I, ∀ g : ℝ → ℝ, Continuous g → (∀ y, ‖g y‖ ≤ 1) →
      Tendsto (fun t => ∫ y, q t x y * g y ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (g x)))
    (hNonneg : ∀ t > 0, ∀ x ∈ interiorStrictChamber I n,
      ∀ᵐ y ∂orderedSpectralMeasure μ n, 0 ≤ determinantKernel (q t) x y)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hQCont : ∀ x ∈ I, ContinuousOn (q t₀ x) I) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ x ∈ interiorStrictChamber I n, 0 < s * spectralDeterminant (fun i : Fin n => φ i.val) x := by
  let D := interiorStrictChamber I n
  let ν := orderedSpectralMeasure μ n
  let H := spectralDeterminant (fun i : Fin n => φ i.val)
  let k := determinantKernel (q t₀) (n := n)
  let ρ := Real.exp (-(∑ i : Fin n, lam i.val)*t₀)
  have hNorm : ∫ y, (H y)^2 ∂ν = 1 :=
    integral_selected_spectralDeterminant_sq_eq_one μ φ Fin.val Fin.val_injective
      (fun i j => (hLp i).integrable_mul (hLp j)) horth
  have hNonzero : ¬ H =ᵐ[ν] 0 := spectralDeterminant_not_ae_zero_of_normalized μ _ hNorm
  obtain ⟨s,hs,hSign⟩ := exists_sign_spectralDeterminant_nonneg_ae μ I hI lam hlam φ q hExpansion hNonzero
    (fun t ht x hx hxI => hNonneg t ht x ⟨hx,hxI⟩)
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hAnchor : ∃ x ∈ D, s*H x ≠ 0 := by
    by_contra! he
    apply hNonzero
    filter_upwards [ae_orderedSpectralMeasure_interior (n := n) μ hI] with x hx
    exact (mul_eq_zero.mp (he x hx)).resolve_left hs0
  have hRow (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) :=
    memLp_scalar_spectralRow_and_eigen_of_expansion μ I hI lam φ q hExpansion hLp horth ht hx
  have hExp := scalar_spectral_hasSum_on lam φ q I hExpansion
  have hDiag (x : Fin n → ℝ) (hx : x ∈ D) : 0 < k x x := by
    apply determinantKernel_diag_pos_of_spectral_evaluations I lam φ q x hx.2 hExp _ ht₀
    apply exists_spectralEvaluation_nonzero_of_scalar_initial_trace μ I hI lam φ q x
      hx.1.injective hx.2 hExp
    · exact fun t ht i => hRows t ht _ (hx.2 i)
    · exact fun i => hTrace _ (hx.2 i)
  have hHCont : ContinuousOn H D := by
    apply continuous_id.matrix_det.comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (hPhiCont i).comp (continuous_apply j).continuousOn (fun _ h => h.2 j)
  have hkCont (x : Fin n → ℝ) (hx : x ∈ D) : ContinuousOn (k x) D := by
    apply continuous_id.matrix_det.comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (hQCont _ (hx.2 i)).comp (continuous_apply j).continuousOn (fun _ h => h.2 j)
  have hInt (x : Fin n → ℝ) (hx : x ∈ D) :
      Integrable (fun y => k x y*(s*H y)) ν := by
    simpa only [k,H,mul_left_comm] using
      (integrable_spectralDeterminant_km μ (q t₀) (fun i => φ i.val) x
        (fun i j => ((hRow t₀ ht₀ _ (hx.2 i)).2 j.val).1)).const_mul s
  have hEigen (x : Fin n → ℝ) (hx : x ∈ D) : ∫ y, k x y*(s*H y) ∂ν = ρ*(s*H x) := by
    have he : (∫ y, k x y*(s*H y) ∂ν) = s*(∫ y, k x y*H y ∂ν) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun y => mul_left_comm (k x y) s (H y))
    rw [he]
    rw [integral_spectralDeterminant_km_exp μ (q t₀) (fun i => φ i.val) (fun i => lam i.val) t₀ x
      (fun i j => ((hRow t₀ ht₀ _ (hx.2 i)).2 j.val).1)
      (fun i j => ((hRow t₀ ht₀ _ (hx.2 i)).2 j.val).2)]
    exact mul_left_comm s ρ (H x)
  exact ⟨s,hs,pos_of_local_diagonal_eigenrelation ν (isOpen_interiorStrictChamber hOpen n)
    (convex_interiorStrictChamber hConvex n).isPreconnected
    (orderedSpectralMeasure_pos_of_chamber_open μ I hSupport)
    (fun y => s*H y) k ρ (Real.exp_pos _) (continuousOn_const.mul hHCont)
    hSign hAnchor hkCont (hNonneg t₀ ht₀) hDiag hInt hEigen⟩

end InterlacingDiffusions
