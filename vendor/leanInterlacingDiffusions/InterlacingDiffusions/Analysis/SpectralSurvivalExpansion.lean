module

public import InterlacingDiffusions.Analysis.SpectralDeterminantExpansion
public import InterlacingDiffusions.Analysis.SpectralGroundSign
import Mathlib.Tactic

/-! The ordered expansion integrates against chamber L² tests. The
finite-speed survival series (40) is the pairing with the constant one. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal InnerProductSpace

namespace InterlacingDiffusions

/-- The selected determinant as a vector in the actual ordered chamber
L² space. -/
def spectralChamberModeL2 {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (φ : ℕ → ℝ → ℝ) (hφ : ∀ k, Measurable (φ k)) (hLp : ∀ k, MemLp (φ k) 2 μ)
    (s : powersetCard ℕ n) : Lp ℝ 2 (orderedSpectralMeasure μ n) :=
  spectralDeterminantL2 μ φ hφ hLp (powersetCard.ofFinEmbEquiv.symm s)

theorem spectralChamberModeL2_ae_eq {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (φ : ℕ → ℝ → ℝ) (hφ : ∀ k, Measurable (φ k)) (hLp : ∀ k, MemLp (φ k) 2 μ)
    (s : powersetCard ℕ n) :
    spectralChamberModeL2 μ φ hφ hLp s =ᵐ[orderedSpectralMeasure μ n]
      spectralFeatureMinor φ s :=
  spectralDeterminantL2_ae_eq μ φ hφ hLp _

theorem orthonormal_spectralChamberModeL2 {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    [NullSingletonClass μ] (φ : ℕ → ℝ → ℝ)
    (hφ : ∀ k, Measurable (φ k)) (hLp : ∀ k, MemLp (φ k) 2 μ)
    (hOrth : ∀ i j, ∫ y, φ i y*φ j y ∂μ = if i = j then 1 else 0) :
    Orthonormal ℝ (spectralChamberModeL2 (n := n) μ φ hφ hLp) := by
  let a (s : powersetCard ℕ n) : {a : Fin n → ℕ // StrictMono a} :=
    ⟨powersetCard.ofFinEmbEquiv.symm s,(powersetCard.ofFinEmbEquiv.symm s).strictMono⟩
  have ha : Function.Injective a := by
    intro s t h
    apply powersetCard.ofFinEmbEquiv.symm.injective
    ext i
    exact congrFun (congrArg Subtype.val h) i
  exact (orthonormal_spectralDeterminantL2 μ φ hφ hLp hOrth).comp a ha

/-- Coefficient of the selected determinant in the chamber row. -/
def spectralChamberExpansionCoefficient {n : ℕ}
    (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (t : ℝ)
    (x : Fin n → ℝ) (s : powersetCard ℕ n) : ℝ :=
  Real.exp (-(∑ i : Fin n, lam (powersetCard.ofFinEmbEquiv.symm s i))*t) *
    spectralFeatureMinor φ s x

theorem spectralChamberExpansionCoefficient_sq {n : ℕ}
    (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (t : ℝ)
    (x : Fin n → ℝ) (s : powersetCard ℕ n) :
    (spectralChamberExpansionCoefficient lam φ t x s)^2 =
      spectralChamberExpansionTerm lam φ (2*t) s x x := by
  let A : ℝ := -(∑ i : Fin n, lam (powersetCard.ofFinEmbEquiv.symm s i))
  change (Real.exp (A*t)*spectralFeatureMinor φ s x)^2 =
    Real.exp (A*(2*t))*spectralFeatureMinor φ s x*spectralFeatureMinor φ s x
  rw [show A*(2*t) = A*t+A*t by ring,Real.exp_add]
  ring

theorem hasSum_spectralChamberExpansionCoefficient_sq {n : ℕ}
    (I : Set ℝ) (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ)
    (t : ℝ)
    (hQ : ∀ a ∈ I, ∀ b ∈ I,
      HasSum (fun k => Real.exp (-lam k*(2*t))*φ k a*φ k b) (q a b))
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ I) :
    HasSum (fun s : powersetCard ℕ n => (spectralChamberExpansionCoefficient lam φ t x s)^2)
      (determinantKernel q x x) := by
  simp_rw [spectralChamberExpansionCoefficient_sq]
  exact (determinantKernel_spectral_hasSum lam φ (2*t) q I hQ x x hx hx).1

private theorem spectralChamberModeL2_inner_eq {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] (φ : ℕ → ℝ → ℝ)
    (hφ : ∀ k, Measurable (φ k)) (hLp : ∀ k, MemLp (φ k) 2 μ)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (orderedSpectralMeasure μ n))
    (s : powersetCard ℕ n) :
    inner ℝ (spectralChamberModeL2 μ φ hφ hLp s) (hf.toLp f) =
      ∫ y, spectralFeatureMinor φ s y * f y ∂orderedSpectralMeasure μ n := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spectralChamberModeL2_ae_eq μ φ hφ hLp s,hf.coeFn_toLp] with y hy hz
  rw [hy,hz,RCLike.inner_apply,conj_trivial,mul_comm]

/-- Bessel's inequality for the actual chamber modes gives square
summability of Fourier coefficients of any chamber L² test. -/
theorem summable_sq_integral_spectralFeatureMinor_mul_of_memLp {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (φ : ℕ → ℝ → ℝ) (hφ : ∀ k, Measurable (φ k)) (hLp : ∀ k, MemLp (φ k) 2 μ)
    (hOrth : ∀ i j, ∫ y, φ i y*φ j y ∂μ = if i = j then 1 else 0)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (orderedSpectralMeasure μ n)) :
    Summable (fun s : powersetCard ℕ n =>
      (∫ y, spectralFeatureMinor φ s y * f y ∂orderedSpectralMeasure μ n)^2) := by
  simpa only [spectralChamberModeL2_inner_eq,Real.norm_eq_abs,sq_abs] using
    (orthonormal_spectralChamberModeL2 μ φ hφ hLp hOrth).inner_products_summable (hf.toLp f)

theorem summable_sq_integral_spectralFeatureMinor {n : ℕ}
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (φ : ℕ → ℝ → ℝ) (hφ : ∀ k, Measurable (φ k)) (hLp : ∀ k, MemLp (φ k) 2 μ)
    (hOrth : ∀ i j, ∫ y, φ i y*φ j y ∂μ = if i = j then 1 else 0) :
    Summable (fun s : powersetCard ℕ n => (∫ y, spectralFeatureMinor φ s y ∂
      orderedSpectralMeasure μ n)^2) := by
  let : IsFiniteMeasure (orderedSpectralMeasure μ n) := by
    unfold orderedSpectralMeasure
    infer_instance
  simpa only [mul_one] using summable_sq_integral_spectralFeatureMinor_mul_of_memLp
    μ φ hφ hLp hOrth (fun _ => 1) (memLp_const 1)

/-- The series of actual L² chamber modes converges to the actual
determinant row. The squared coefficient sum is the determinant
diagonal at twice the elapsed time. -/
theorem determinantKernel_spectral_L2_row {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    [NullSingletonClass μ] (I : Set ℝ) (hI : ∀ᵐ y ∂μ, y ∈ I)
    (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ)
    (hQ : ∀ t > 0, ∀ a ∈ I, ∀ b ∈ I,
      HasSum (fun k => Real.exp (-lam k*t)*φ k a*φ k b) (q t a b))
    (hφ : ∀ k, Measurable (φ k)) (hLp : ∀ k, MemLp (φ k) 2 μ)
    (hOrth : ∀ i j, ∫ y, φ i y*φ j y ∂μ = if i = j then 1 else 0)
    {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ I) :
    ∃ G : Lp ℝ 2 (orderedSpectralMeasure μ n),
      G =ᵐ[orderedSpectralMeasure μ n] determinantKernel (q t) x ∧
      HasSum (fun s : powersetCard ℕ n =>
        spectralChamberExpansionCoefficient lam φ t x s • spectralChamberModeL2 μ φ hφ hLp s) G := by
  let ν := orderedSpectralMeasure μ n
  let e (s : powersetCard ℕ n) := spectralChamberModeL2 μ φ hφ hLp s
  let c (s : powersetCard ℕ n) := spectralChamberExpansionCoefficient lam φ t x s
  have hSquare : Summable (fun s => ‖c s‖^2) := by
    simpa only [c,Real.norm_eq_abs,sq_abs] using
      (hasSum_spectralChamberExpansionCoefficient_sq I lam φ (q (2*t)) t
        (hQ (2*t) (by positivity)) x hx).summable
  have hOrthE : Orthonormal ℝ e := orthonormal_spectralChamberModeL2 μ φ hφ hLp hOrth
  have hS : Summable (fun s : powersetCard ℕ n => c s • e s) := by
    simpa only [LinearIsometry.toSpanSingleton_apply] using
      (hOrthE.orthogonalFamily.summable_iff_norm_sq_summable c).mpr hSquare
  let G : Lp ℝ 2 ν := ∑' s, c s • e s
  let g (N : ℕ) : Lp ℝ 2 ν := ∑ s ∈ spectralSelectionsBelow n N, c s • e s
  have hG : Tendsto g atTop (𝓝 G) := hS.hasSum.comp (tendsto_spectralSelectionsBelow_atTop n)
  have hPartial (N : ℕ) : g N =ᵐ[ν] (fun y => ∑ s ∈ spectralSelectionsBelow n N,
      c s*spectralFeatureMinor φ s y) := by
    have hsmul (s : powersetCard ℕ n) : (c s • e s : Lp ℝ 2 ν) =ᵐ[ν]
        (fun y => c s*spectralFeatureMinor φ s y) := by
      filter_upwards [Lp.coeFn_smul (c s) (e s),spectralChamberModeL2_ae_eq μ φ hφ hLp s]
        with y hy hz
      exact hy.trans (congrArg (fun a => c s*a) hz)
    filter_upwards [Lp.coeFn_finsetSum (spectralSelectionsBelow n N) (fun s => c s • e s),
      ae_all_iff.mpr hsmul] with y hy hs
    exact hy.trans (by
      simpa only [Finset.sum_apply] using Finset.sum_congr rfl fun s _ => hs s)
  obtain ⟨ns,hn,hns⟩ := (tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae'
  refine ⟨G,?_,hS.hasSum⟩
  filter_upwards [ae_orderedSpectralMeasure_interior (n := n) μ hI,hns,
    ae_all_iff.mpr hPartial] with y hy hg he
  have hPoint := (determinantKernel_spectral_hasSum lam φ t (q t) I (hQ t ht) x y hx hy.2).1
  have hLimit := (hPoint.comp (tendsto_spectralSelectionsBelow_atTop n)).comp hn
  exact tendsto_nhds_unique (hg.congr fun m => he (ns m)) hLimit

/-- It is valid to pair the pointwise determinant expansion with any
actual chamber L² test. -/
theorem determinantKernel_spectral_integral_hasSum {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    [NullSingletonClass μ] (I : Set ℝ) (hI : ∀ᵐ y ∂μ, y ∈ I)
    (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ)
    (hQ : ∀ t > 0, ∀ a ∈ I, ∀ b ∈ I,
      HasSum (fun k => Real.exp (-lam k*t)*φ k a*φ k b) (q t a b))
    (hφ : ∀ k, Measurable (φ k)) (hLp : ∀ k, MemLp (φ k) 2 μ)
    (hOrth : ∀ i j, ∫ y, φ i y*φ j y ∂μ = if i = j then 1 else 0)
    {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ I)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (orderedSpectralMeasure μ n)) :
    Integrable (fun y => determinantKernel (q t) x y*f y) (orderedSpectralMeasure μ n) ∧
    HasSum (fun s : powersetCard ℕ n => spectralChamberExpansionCoefficient lam φ t x s *
      ∫ y, spectralFeatureMinor φ s y*f y ∂orderedSpectralMeasure μ n)
      (∫ y, determinantKernel (q t) x y*f y ∂orderedSpectralMeasure μ n) := by
  let ν := orderedSpectralMeasure μ n
  let T : Lp ℝ 2 ν := hf.toLp f
  obtain ⟨G,hG,hSum⟩ := determinantKernel_spectral_L2_row μ I hI lam φ q hQ hφ hLp hOrth ht x hx
  have hRow : MemLp (determinantKernel (q t) x) 2 ν := (Lp.memLp G).ae_eq hG
  refine ⟨hRow.integrable_mul hf,?_⟩
  have hInner (U : Lp ℝ 2 ν) (u : (Fin n → ℝ) → ℝ) (hU : U =ᵐ[ν] u) :
      inner ℝ T U = ∫ y, u y*f y ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hU,hf.coeFn_toLp] with y hy hz
    rw [hy,hz,RCLike.inner_apply,conj_trivial]
  rw [← hInner G _ hG]
  apply (hSum.mapL (innerSL ℝ T)).congr_fun
  intro s
  change spectralChamberExpansionCoefficient lam φ t x s * _ =
    inner ℝ T (spectralChamberExpansionCoefficient lam φ t x s • spectralChamberModeL2 μ φ hφ hLp s)
  rw [inner_smul_right,hInner _ _ (spectralChamberModeL2_ae_eq μ φ hφ hLp s)]

/-- The survival series (40) at finite scalar speed mass. -/
theorem determinantKernel_spectral_survival_hasSum {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (I : Set ℝ) (hI : ∀ᵐ y ∂μ, y ∈ I)
    (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ)
    (hQ : ∀ t > 0, ∀ a ∈ I, ∀ b ∈ I,
      HasSum (fun k => Real.exp (-lam k*t)*φ k a*φ k b) (q t a b))
    (hφ : ∀ k, Measurable (φ k)) (hLp : ∀ k, MemLp (φ k) 2 μ)
    (hOrth : ∀ i j, ∫ y, φ i y*φ j y ∂μ = if i = j then 1 else 0)
    {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ I) :
    Integrable (determinantKernel (q t) x) (orderedSpectralMeasure μ n) ∧
    HasSum (fun s : powersetCard ℕ n => spectralChamberExpansionCoefficient lam φ t x s *
      ∫ y, spectralFeatureMinor φ s y ∂orderedSpectralMeasure μ n)
      (∫ y, determinantKernel (q t) x y ∂orderedSpectralMeasure μ n) := by
  let : IsFiniteMeasure (orderedSpectralMeasure μ n) := by
    unfold orderedSpectralMeasure
    infer_instance
  simpa only [mul_one] using determinantKernel_spectral_integral_hasSum μ I hI lam φ q hQ
    hφ hLp hOrth ht x hx (fun _ => 1) (memLp_const 1)

private theorem norm_spectral_pairing_tail_le {ι : Type*}
    (a b : ι → ℝ) {A C : ℝ}
    (hA : HasSum (fun i => (a i)^2) A) (hB : Summable (fun i => (b i)^2))
    (hC : HasSum (fun i => a i*b i) C) (S : Finset ι) :
    ‖C - ∑ i ∈ S, a i*b i‖ ≤
      Real.sqrt (A - ∑ i ∈ S, (a i)^2) * Real.sqrt (∑' i, (b i)^2) := by
  classical
  have hPa : Tendsto (fun T : Finset ι => ∑ i ∈ T, (a i)^2) atTop (𝓝 A) := hA
  have hPc : Tendsto (fun T : Finset ι => ∑ i ∈ T, a i*b i) atTop (𝓝 C) := hC
  apply le_of_tendsto_of_tendsto (hPc.sub_const _).norm
    ((Real.continuous_sqrt.continuousAt.tendsto.comp (hPa.sub_const _)).mul_const _)
  filter_upwards [eventually_ge_atTop S] with T hST
  have hDiff (f : ι → ℝ) :
      (∑ i ∈ T, f i) - ∑ i ∈ S, f i = ∑ i ∈ T \ S, f i :=
    sub_eq_of_eq_add (Finset.sum_sdiff hST).symm
  dsimp only [Function.comp_apply]
  rw [hDiff,hDiff]
  calc
    ‖∑ i ∈ T \ S, a i*b i‖ ≤ ∑ i ∈ T \ S, ‖a i*b i‖ := norm_sum_le _ _
    _ ≤ Real.sqrt (∑ i ∈ T \ S, (a i)^2) * Real.sqrt (∑ i ∈ T \ S, (b i)^2) := by
      simp only [norm_mul,Real.norm_eq_abs]
      simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt (T \ S)
        (fun i => |a i|) (fun i => |b i|)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (hB.sum_le_tsum (T \ S) (fun i _ => sq_nonneg (b i)))) (Real.sqrt_nonneg _)

/-- The spectral expansion integrated against a fixed chamber L²
test converges uniformly on compact sets of interior starts. -/
theorem tendstoUniformlyOn_integral_determinantKernel_spectral {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (I : Set ℝ) (hI : ∀ᵐ y ∂μ, y ∈ I)
    (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ)
    (hQ : ∀ t > 0, ∀ a ∈ I, ∀ b ∈ I,
      HasSum (fun k => Real.exp (-lam k*t)*φ k a*φ k b) (q t a b))
    (hφ : ∀ k, Measurable (φ k)) (hLp : ∀ k, MemLp (φ k) 2 μ)
    (hOrth : ∀ i j, ∫ y, φ i y*φ j y ∂μ = if i = j then 1 else 0)
    (hφCont : ∀ k, ContinuousOn (φ k) I) {t : ℝ} (ht : 0 < t)
    (hQCont : ContinuousOn (fun p : ℝ × ℝ => q (2*t) p.1 p.2) (I ×ˢ I))
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (orderedSpectralMeasure μ n))
    (C : Set (Fin n → ℝ)) (hC : IsCompact C) (hCI : ∀ x ∈ C, ∀ i, x i ∈ I) :
    TendstoUniformlyOn (fun N x => ∑ s ∈ spectralSelectionsBelow n N,
      spectralChamberExpansionCoefficient lam φ t x s *
        ∫ y, spectralFeatureMinor φ s y*f y ∂orderedSpectralMeasure μ n)
      (fun x => ∫ y, determinantKernel (q t) x y * f y ∂orderedSpectralMeasure μ n)
      atTop C := by
  let b (s : powersetCard ℕ n) := ∫ y, spectralFeatureMinor φ s y*f y ∂orderedSpectralMeasure μ n
  let M := Real.sqrt (∑' s, (b s)^2)
  have hB : Summable (fun s => (b s)^2) :=
    summable_sq_integral_spectralFeatureMinor_mul_of_memLp μ φ hφ hLp hOrth f hf
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hCont := tendstoUniformlyOn_determinantKernel_spectral lam φ (2*t) (q (2*t))
    I hφCont hQCont (hQ (2*t) (by positivity)) (C ×ˢ C) (hC.prod hC)
    (fun p hp => ⟨hCI p.1 hp.1,hCI p.2 hp.2⟩)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ := ε/(M+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hCont (δ^2) (sq_pos_of_pos hδ)] with N hN
  intro x hx
  let a := spectralChamberExpansionCoefficient lam φ t x
  let Δ := determinantKernel (q (2*t)) x x - ∑ s ∈ spectralSelectionsBelow n N, (a s)^2
  have hN' : |Δ| < δ^2 := by
    simpa only [dist_eq_norm,Real.norm_eq_abs,Δ,a,spectralChamberExpansionCoefficient_sq] using
      hN (x,x) ⟨hx,hx⟩
  have hSmall : Real.sqrt Δ < δ :=
    (Real.sqrt_lt' hδ).mpr ((le_abs_self _).trans_lt hN')
  have hA := hasSum_spectralChamberExpansionCoefficient_sq I lam φ (q (2*t)) t
    (hQ (2*t) (by positivity)) x (hCI x hx)
  have hSum := (determinantKernel_spectral_integral_hasSum μ I hI lam φ q hQ
    hφ hLp hOrth ht x (hCI x hx) f hf).2
  rw [dist_eq_norm]
  refine (norm_spectral_pairing_tail_le a b hA hB hSum (spectralSelectionsBelow n N)).trans_lt ?_
  calc
    Real.sqrt Δ * M ≤ Real.sqrt Δ * (M+1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)
    _ < δ*(M+1) := mul_lt_mul_of_pos_right hSmall (by positivity)
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-- Compact-uniform convergence of the survival expansion (40) at
finite scalar speed mass. -/
theorem tendstoUniformlyOn_determinantKernel_spectral_survival {n : ℕ}
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (I : Set ℝ) (hI : ∀ᵐ y ∂μ, y ∈ I)
    (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ)
    (hQ : ∀ t > 0, ∀ a ∈ I, ∀ b ∈ I,
      HasSum (fun k => Real.exp (-lam k*t)*φ k a*φ k b) (q t a b))
    (hφ : ∀ k, Measurable (φ k)) (hLp : ∀ k, MemLp (φ k) 2 μ)
    (hOrth : ∀ i j, ∫ y, φ i y*φ j y ∂μ = if i = j then 1 else 0)
    (hφCont : ∀ k, ContinuousOn (φ k) I) {t : ℝ} (ht : 0 < t)
    (hQCont : ContinuousOn (fun p : ℝ × ℝ => q (2*t) p.1 p.2) (I ×ˢ I))
    (C : Set (Fin n → ℝ)) (hC : IsCompact C) (hCI : ∀ x ∈ C, ∀ i, x i ∈ I) :
    TendstoUniformlyOn (fun N x => ∑ s ∈ spectralSelectionsBelow n N,
      spectralChamberExpansionCoefficient lam φ t x s *
        ∫ y, spectralFeatureMinor φ s y ∂orderedSpectralMeasure μ n)
      (fun x => ∫ y, determinantKernel (q t) x y ∂orderedSpectralMeasure μ n)
      atTop C := by
  let : IsFiniteMeasure (orderedSpectralMeasure μ n) := by
    unfold orderedSpectralMeasure
    infer_instance
  simpa only [mul_one] using tendstoUniformlyOn_integral_determinantKernel_spectral μ I hI
    lam φ q hQ hφ hLp hOrth hφCont ht hQCont (fun _ => 1) (memLp_const 1) C hC hCI

end InterlacingDiffusions
