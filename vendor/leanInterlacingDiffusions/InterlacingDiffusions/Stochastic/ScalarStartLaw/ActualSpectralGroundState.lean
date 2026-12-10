module

public import InterlacingDiffusions.Analysis.SpectralGroundStateOperator
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerKMKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpectralSurvivalLifetime
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic

/-! Corollary 3.37 for the original interior-lifetime diffusion.
The scalar L² eigensystem is supplied for its actual semigroup. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem spectralRadius_eq_of_norm_eigenvector {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (A : V →L[ℝ] V) {ρ : ℝ} (hρ : 0 ≤ ρ) (hNorm : ‖A‖ = ρ)
    {u : V} (hu : u ≠ 0) (hEig : A u = ρ • u) :
    spectralRadius ℝ A = ENNReal.ofReal ρ := by
  have hMem : ρ ∈ spectrum ℝ A := by
    rw [ContinuousLinearMap.spectrum_eq]
    have hV : Module.End.HasEigenvector (A : Module.End ℝ V) ρ u :=
      Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hEig,hu⟩
    exact (Module.End.hasEigenvalue_of_hasEigenvector hV).mem_spectrum
  apply le_antisymm
  · have h := spectralRadius_le_nnnorm (𝕜 := ℝ) A
    rw [← ENNReal.ofReal_coe_nnreal,coe_nnnorm,hNorm] at h
    exact h
  · rw [spectralRadius_eq_of_unital]
    have h : (‖ρ‖₊ : ℝ≥0∞) ≤ ⨆ z ∈ spectrum ℝ A, (‖z‖₊ : ℝ≥0∞) :=
      le_iSup₂ (f := fun z (_ : z ∈ spectrum ℝ A) => (‖z‖₊ : ℝ≥0∞)) ρ hMem
    rw [← ENNReal.ofReal_coe_nnreal,coe_nnnorm,Real.norm_of_nonneg hρ] at h
    exact h

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "μ" => scalarSpeedMeasure a b I c k
local notation "q" => actualLifetimeRegularSpeedDensity F R hNull hc hk
local notation "K" => actualLifetimeRegularKMMeasure F R hNull hc hk
local notation "L" => actualFellerKMKernel F R hNull hc hk

set_option maxHeartbeats 1200000 in
/-- The oriented first determinant is a normalized, strictly positive
ground eigenfunction. Its eigenvalue is the spectral radius of the
actual chamber L² operator at every positive time. -/
theorem actualLifetimeSpectralDeterminant_is_ground_state {n : ℕ}
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hlam : StrictMono lam) (hφ : ∀ j, ContinuousOn (φ j) I)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[μ] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t →
      actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk t (e j) =
        (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      let H (x : Fin n → ℝ) := s*spectralDeterminant (fun i : Fin n => φ i.val) x
      let ν := orderedSpectralMeasure μ n
      let ρ (t : ℝ≥0) := Real.exp (-(∑ i : Fin n, lam i.val)*(t : ℝ))
      ∃ hL2 : MemLp H 2 ν,
        (∀ x ∈ interiorStrictChamber I n, 0 < H x) ∧
        (∫ y, (H y)^2 ∂ν) = 1 ∧
        (∀ (t : ℝ≥0) (x : interiorStrictChamber I n),
          Integrable (fun y : interiorStrictChamber I n => H y.val) (L t x) ∧
          (∫ y : interiorStrictChamber I n, H y.val ∂L t x) = ρ t*H x.val) ∧
        ∀ (t : ℝ≥0), 0 < t →
          ∃ A : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν,
            (∀ f : Lp ℝ 2 ν, A f =ᵐ[ν] fun x => ∫ y, f y ∂K t x) ∧
            A (hL2.toLp H) = ρ t • hL2.toLp H ∧
            ‖A‖ = ρ t ∧ spectralRadius ℝ A = ENNReal.ofReal (ρ t) := by
  let ν := orderedSpectralMeasure μ n
  let D := interiorStrictChamber I n
  let H₀ := spectralDeterminant (fun i : Fin n => φ i.val)
  let ρ (t : ℝ≥0) := Real.exp (-(∑ i : Fin n, lam i.val)*(t : ℝ))
  let : NullSingletonClass μ := by
    unfold scalarSpeedMeasure
    infer_instance
  have hI : ∀ᵐ y ∂μ, y ∈ I := ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R)
  have hD : ∀ᵐ y ∂ν, y ∈ D := ae_orderedSpectralMeasure_interior μ hI
  obtain ⟨s,hs,hPos⟩ := F.exists_sign_spectralDeterminant_pos_of_lifetime_eigenbasis R
    hc hk hNull lam hlam φ e hφ hRep hEigen (n := n)
  let H (x : Fin n → ℝ) := s*H₀ x
  obtain ⟨hLp,hOrth⟩ := memLp_orthonormal_real_spectral_representatives μ e φ hRep
  let ψ (j : ℕ) := I.indicator (φ j)
  obtain ⟨hψM,_,hψR⟩ := scalarSpectralRepresentatives_indicator_contract R e φ hφ hRep
  obtain ⟨hψLp,_⟩ := memLp_orthonormal_real_spectral_representatives μ e ψ hψR
  have hL2 : MemLp H 2 ν := by
    apply ((memLp_spectralDeterminant μ (fun i : Fin n => ψ i.val)
      (fun i => hψM i.val) (fun i => hψLp i.val)).const_mul s).ae_eq
    filter_upwards [hD] with y hy
    change s*spectralDeterminant (fun i : Fin n => ψ i.val) y = s*H₀ y
    congr 1
    unfold H₀ spectralDeterminant
    congr 1
    ext i j
    exact indicator_of_mem (hy.2 j) _
  have hNorm₀ : (∫ y, (H₀ y)^2 ∂ν) = 1 :=
    integral_selected_spectralDeterminant_sq_eq_one μ φ Fin.val Fin.val_injective
      (fun i j => (hLp i).integrable_mul (hLp j)) hOrth
  have hNorm : (∫ y, (H y)^2 ∂ν) = 1 := by
    simp_rw [H,mul_pow,integral_const_mul,hNorm₀]
    rcases hs with rfl | rfl <;> norm_num
  have hNe : ¬ H =ᵐ[ν] 0 := by
    intro hz
    have hZero : (∫ y, (H y)^2 ∂ν) = 0 := by
      rw [← integral_zero]
      apply integral_congr_ae
      filter_upwards [hz] with y hy
      change H y = 0 at hy
      rw [hy,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact one_ne_zero (hNorm.symm.trans hZero)
  have hL20 : hL2.toLp H ≠ 0 := by
    intro he
    apply hNe
    have hAE := hL2.coeFn_toLp
    rw [he] at hAE
    exact hAE.symm.trans (Lp.coeFn_zero ℝ 2 ν)
  let Q (t : ℝ) := q t.toNNReal
  have hQ (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) :
      Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, Real.exp (-lam j*t)*φ j x*φ j y)
        atTop (𝓝 (Q t x y)) := by
    simpa only [Real.coe_toNNReal t ht.le,Q] using
      actualLifetimeRegularSpeedDensity_spectral_tendsto F R hNull hc hk e φ lam hφ hRep
        hEigen (Real.toNNReal_pos.mpr ht) ⟨x,hx⟩ ⟨y,hy⟩
  have hK (t : ℝ≥0) (ht : 0 < t) (x : Fin n → ℝ) :
      spectralKMKernel μ (q t) x = K t x := by
    rw [spectralKMKernel_apply μ (actualLifetimeRegularSpeedDensity_measurable_uncurry
      F R hNull hc hk t ht),
      actualLifetimeRegularKMMeasure_eq_orderedSpectralMeasure_withDensity F R hNull hc hk t ht x]
  have hAmbient (t : ℝ≥0) (ht : 0 < t) (x : Fin n → ℝ) (hx : x ∈ D) :
      Integrable H (K t x) ∧ (∫ y, H y ∂K t x) = ρ t*H x := by
    have hT : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
    have he (i j : Fin n) := ((memLp_scalar_spectralRow_and_eigen_of_expansion μ I hI lam φ Q
      hQ hLp hOrth hT (hx.2 i)).2 j.val)
    have hSign := actualLifetimeRegularSpeedDensity_km_nonneg F R hNull hc hk t ht x hx
    have hMeas := actualLifetimeRegularSpeedDensity_measurable_uncurry F R hNull hc hk t ht
    have heInt (i j : Fin n) : Integrable (fun y => q t (x i) y*φ j.val y) μ := by
      simpa only [Q,Real.toNNReal_coe] using (he i j).1
    have heRel (i j : Fin n) :
        (∫ y, q t (x i) y*φ j.val y ∂μ) = Real.exp (-lam j.val*(t : ℝ))*φ j.val (x i) := by
      simpa only [Q,Real.toNNReal_coe] using (he i j).2
    rw [← hK t ht x]
    refine ⟨(integrable_spectralDeterminant_kernel μ hMeas _ x heInt hSign).const_mul s,?_⟩
    simp only [H,integral_const_mul,H₀]
    rw [integral_spectralDeterminant_kernel_eigen μ hMeas _ _ x heInt heRel hSign,
      ← Real.exp_sum,← Finset.sum_mul,Finset.sum_neg_distrib]
    exact mul_left_comm s (ρ t) (H₀ x)
  have hTyped (t : ℝ≥0) (x : D) :
      Integrable (fun y : D => H y.val) (L t x) ∧
      (∫ y : D, H y.val ∂L t x) = ρ t*H x.val := by
    by_cases ht : 0 < t
    · have ha := hAmbient t ht x.val x.property
      rw [← actualFellerKMKernel_map F R hNull hc hk ht x] at ha
      exact ⟨(integrable_map_measure ha.1.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp ha.1,
        (integral_map measurable_subtype_coe.aemeasurable ha.1.aestronglyMeasurable).symm.trans ha.2⟩
    · have h0 : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
      subst t
      simp only [actualFellerKMKernel_zero,Kernel.id_apply,ρ,NNReal.coe_zero,mul_zero,
        Real.exp_zero,one_mul]
      exact ⟨integrable_dirac (by simp),integral_dirac _ _⟩
  refine ⟨s,hs,hL2,hPos,hNorm,hTyped,?_⟩
  intro t ht
  have hSym : ∀ x ∈ I, ∀ y ∈ I, q t x y = q t y x :=
    fun x _ y _ => halfTimeRieszDensity_symm μ _ x y
  have hMeas := actualLifetimeRegularSpeedDensity_measurable_uncurry F R hNull hc hk t ht
  have hR : 0 ≤ ρ t := (Real.exp_pos _).le
  have hPosAE : ∀ᵐ y ∂ν, 0 < H y := hD.mono hPos
  have hEigAE : ∀ᵐ x ∂ν, Integrable H (spectralKMKernel μ (q t) x) ∧
      (∫ y, H y ∂spectralKMKernel μ (q t) x) = ρ t*H x := by
    filter_upwards [hD] with x hx
    rw [hK t ht x]
    exact hAmbient t ht x hx
  obtain ⟨A,hA,_,hNA⟩ := exists_spectralKMKernelL2Operator μ hMeas
    (ae_determinantKernel_symm_of_speed_symm μ hI hSym) hL2.aestronglyMeasurable hPosAE hR hEigAE
  obtain ⟨hAEig,hANorm⟩ := hNA hL2 hNe
  refine ⟨A,fun f => ?_,hAEig,hANorm,spectralRadius_eq_of_norm_eigenvector A hR hANorm hL20 hAEig⟩
  filter_upwards [hA f] with x hx
  rwa [hK t ht x] at hx

end InterlacingDiffusions.Stochastic.ScalarStartLaw
