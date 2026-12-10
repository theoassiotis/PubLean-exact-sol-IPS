module

public import InfiniteDyson.CompactC12Kernel
public import InfiniteDyson.DysonVandermondeCalculus
public import InterlacingDiffusions.Analysis.BrownianEntranceConsistency
public import InterlacingDiffusions.Kernel.GaussianSemigroup
public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorMarkovLaw
public import InterlacingDiffusions.Analysis.BrownianBlockHeat
public import InterlacingDiffusions.Analysis.C12LocalJets
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

                                                                               
                                                               
                                                                      
                                            

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff CompactlySupported

set_option maxSynthPendingDepth 32
set_option maxRecDepth 1000

namespace InfiniteDyson

noncomputable section

open InterlacingDiffusions

/-- The actual elapsed-time Gaussian determinant before the h-transform. -/
def finiteGaussianDeterminant {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) : ℝ :=
  determinantKernel (fun a b => gaussianHeatPDF t a b) x y

/-- The numerator of the Gaussian Vandermonde semigroup against a compact test. -/
def finiteGaussianNumerator {n : ℕ} (f : C_c((Fin n → ℝ), ℝ))
    (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ y in strictChamber n, finiteGaussianDeterminant t x y * vandermonde y * f y

/-- A total ambient representative of the genuine chamber semigroup. -/
def finiteGaussianBackward {n : ℕ} (f : C_c((Fin n → ℝ), ℝ))
    (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  finiteGaussianNumerator f t x / vandermonde x

/-- The genuine positive-time determinant satisfies the backward heat equation. -/
theorem hasDerivAt_finiteGaussianDeterminant_heat {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : Fin n → ℝ) :
    HasDerivAt (fun s => finiteGaussianDeterminant s x y)
      ((1 / 2 : ℝ) * ∑ i : Fin n,
        deriv (deriv (fun r => finiteGaussianDeterminant t (Function.update x i r) y)) (x i)) t := by
  apply hasDerivAt_rowKernelDet_heat (K := fun _ t a j => gaussianHeatPDF t a (y j)) t x
  · intro i r j
    exact (hasDerivAt_gaussianHeatPDF_mean ht r (y j)).differentiableAt
  · intro i r j
    exact (hasDerivAt_gaussianHeatPDF_mean_deriv ht r (y j)).differentiableAt
  · intro i j
    rw [← gaussianHeatPDF_heat ht]
    exact (hasDerivAt_gaussianHeatPDF_time ht (x i) (y j)).differentiableAt.hasDerivAt

/-- The positive elapsed-time ambient chart. -/
def finiteGaussianPositiveDomain (n : ℕ) : Set (ℝ × (Fin n → ℝ)) :=
  Ioi 0 ×ˢ univ

/-- The chart on which the Vandermonde transform is smooth. -/
def finiteDysonPositiveDomain (n : ℕ) : Set (ℝ × (Fin n → ℝ)) :=
  Ioi 0 ×ˢ strictChamber n

theorem isOpen_finiteGaussianPositiveDomain (n : ℕ) :
    IsOpen (finiteGaussianPositiveDomain n) := isOpen_Ioi.prod isOpen_univ

theorem isOpen_finiteDysonPositiveDomain (n : ℕ) :
    IsOpen (finiteDysonPositiveDomain n) := isOpen_Ioi.prod (isOpen_strictChamber n)

/-- Joint smoothness of the actual determinant, including its terminal variable. -/
theorem contDiffOn_finiteGaussianDeterminant (n : ℕ) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
      finiteGaussianDeterminant q.1.1 q.1.2 q.2)
      (finiteGaussianPositiveDomain n ×ˢ univ) := by
  have hrows : ContDiffOn ℝ ∞
      (fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
        fun i j : Fin n => gaussianHeatPDF q.1.1 (q.1.2 i) (q.2 j))
      (finiteGaussianPositiveDomain n ×ˢ univ) := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    exact contDiffOn_gaussianHeatPDF.comp
      (f := fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
        (q.1.1, q.1.2 i, q.2 j)) (by fun_prop) (fun q hq => hq.1.1)
  have hd : ContDiff ℝ ∞ (fun A : Fin n → Fin n → ℝ => Matrix.det A) := by
    have he : (fun M : Fin n → Fin n → ℝ => Matrix.det M) =
        (fun M => ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, M (σ i) i) := by
      ext M
      exact Matrix.det_apply M
    rw [he]
    fun_prop
  exact hd.comp_contDiffOn hrows

/-- The genuine compact-target determinant jets. -/
def finiteGaussianWeightedKernelJets {n : ℕ} (f : C_c((Fin n → ℝ), ℝ)) :
    CompactC12KernelOn (finiteGaussianPositiveDomain n) (tsupport f)
      (fun t x y => (vandermonde y * f y) * finiteGaussianDeterminant t x y) :=
  compactC12KernelOn_of_smooth (isOpen_finiteGaussianPositiveDomain n)
    (contDiffOn_finiteGaussianDeterminant n) (fun y => vandermonde y * f y)
    (continuous_vandermonde.mul f.continuous)
    (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, mul_zero])

/-- The actual numerator has jointly continuous genuine time, gradient and
Hessian derivatives, obtained by compact-target differentiation. -/
def finiteGaussianNumeratorJets {n : ℕ} (f : C_c((Fin n → ℝ), ℝ)) :
    InterlacingDiffusions.Analysis.C12JetsOn (finiteGaussianPositiveDomain n)
      (finiteGaussianNumerator f) :=
  ((finiteGaussianWeightedKernelJets f).integrate
    (μ := volume.restrict (strictChamber n))
    (isOpen_finiteGaussianPositiveDomain n) f.hasCompactSupport).congr
      (isOpen_finiteGaussianPositiveDomain n) (by
        intro q hq
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by dsimp; ring)

/-- Actual separate source jets of one unweighted determinant section. -/
def finiteGaussianDeterminantJets {n : ℕ} (y : Fin n → ℝ) :
    InterlacingDiffusions.Analysis.C12JetsOn (finiteGaussianPositiveDomain n)
      (fun t x => finiteGaussianDeterminant t x y) :=
  (((compactC12KernelOn_of_smooth (K := univ)
    (isOpen_finiteGaussianPositiveDomain n) (contDiffOn_finiteGaussianDeterminant n)
    (fun _ => 1) continuous_const (fun z hz => (hz (mem_univ z)).elim)).sectionJets y).congr
      (isOpen_finiteGaussianPositiveDomain n) (by intro q hq; simp))

/-- The determinant heat equation expressed by the genuine local jets. -/
theorem finiteGaussianDeterminantJets_heat {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : Fin n → ℝ) :
    (finiteGaussianDeterminantJets y).time t x = (1 / 2 : ℝ) *
      ∑ i, (finiteGaussianDeterminantJets y).secondPartial i i t x := by
  have hx : (t, x) ∈ finiteGaussianPositiveDomain n := ⟨ht, mem_univ x⟩
  have h := (finiteGaussianDeterminantJets y).hasDerivAt_time t x hx
  have he := h.unique (hasDerivAt_finiteGaussianDeterminant_heat ht x y)
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact (C12JetsOn_secondPartial_eq_deriv_update (finiteGaussianDeterminantJets y)
    (isOpen_finiteGaussianPositiveDomain n) hx i).symm

/-- The actual integrated numerator satisfies the heat equation. -/
theorem finiteGaussianNumeratorJets_heat {n : ℕ} (f : C_c((Fin n → ℝ), ℝ))
    {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    (finiteGaussianNumeratorJets f).time t x = (1 / 2 : ℝ) *
      ∑ i, (finiteGaussianNumeratorJets f).secondPartial i i t x := by
  apply (finiteGaussianWeightedKernelJets f).integrate_heat
    (μ := volume.restrict (strictChamber n)) (isOpen_finiteGaussianPositiveDomain n)
    f.hasCompactSupport ⟨ht, mem_univ x⟩
  intro y
  have he := finiteGaussianDeterminantJets_heat ht x y
  dsimp only [finiteGaussianWeightedKernelJets, finiteGaussianDeterminantJets,
    compactC12KernelOn_of_smooth, CompactC12KernelOn.sectionJets,
    InterlacingDiffusions.Analysis.C12JetsOn.congr,
    InterlacingDiffusions.Analysis.C12JetsOn.secondPartial] at he ⊢
  simp only [one_mul, one_smul, smul_apply, smul_eq_mul] at he ⊢
  rw [he, ← Finset.mul_sum]
  ring

/-- The actual h-transformed determinant is jointly smooth before integration. -/
theorem contDiffOn_finiteGaussianDeterminant_div_vandermonde (n : ℕ) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
      finiteGaussianDeterminant q.1.1 q.1.2 q.2 / vandermonde q.1.2)
      (finiteDysonPositiveDomain n ×ˢ univ) := by
  apply ((contDiffOn_finiteGaussianDeterminant n).mono (by
    intro q hq; exact ⟨⟨hq.1.1, mem_univ _⟩, mem_univ _⟩)).div
  · exact (dysonVandermonde_contDiff n).contDiffOn.comp
      (f := fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) => q.1.2)
      (by fun_prop) (fun q hq => mem_univ _)
  · intro q hq
    exact (vandermonde_pos hq.1.2).ne'

/-- Genuine positive-time backward jets for the actual Gaussian Vandermonde
semigroup representative, on precisely the open strict chamber. -/
def finiteGaussianBackwardJets {n : ℕ} (f : C_c((Fin n → ℝ), ℝ)) :
    InterlacingDiffusions.Analysis.C12JetsOn (finiteDysonPositiveDomain n)
      (finiteGaussianBackward f) :=
  ((compactC12KernelOn_of_smooth (isOpen_finiteDysonPositiveDomain n)
    (contDiffOn_finiteGaussianDeterminant_div_vandermonde n)
    (fun y => vandermonde y * f y) (continuous_vandermonde.mul f.continuous)
    (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, mul_zero])).integrate
      (μ := volume.restrict (strictChamber n))
      (isOpen_finiteDysonPositiveDomain n) f.hasCompactSupport).congr
    (isOpen_finiteDysonPositiveDomain n) (by
      intro q hq
      change (∫ y in strictChamber n, (vandermonde y * f y) *
        (finiteGaussianDeterminant q.1 q.2 y / vandermonde q.2)) =
        (∫ y in strictChamber n, finiteGaussianDeterminant q.1 q.2 y * vandermonde y * f y) / vandermonde q.2
      rw [← integral_div]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by ring)

/-- The actual Gaussian Vandermonde action satisfies the Dyson backward
operator with unit Brownian variance and the full repulsive drift. -/
theorem finiteGaussianBackwardJets_generator {n : ℕ} (f : C_c((Fin n → ℝ), ℝ))
    {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x) :
    (finiteGaussianBackwardJets f).time t x =
      (∑ i, (∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) *
        (finiteGaussianBackwardJets f).partial i t x) +
      (1 / 2 : ℝ) * ∑ i, (finiteGaussianBackwardJets f).secondPartial i i t x := by
  let U := finiteDysonPositiveDomain n
  let J := (dysonVandermondeJetsOn n U).mul (finiteGaussianBackwardJets f)
  have hU : IsOpen U := isOpen_finiteDysonPositiveDomain n
  have htx : (t, x) ∈ U := ⟨ht, hx⟩
  have hJN : EqOn (Function.uncurry (fun s z => vandermonde z * finiteGaussianBackward f s z))
      (Function.uncurry (finiteGaussianNumerator f)) U := by
    intro q hq
    change vandermonde q.2 * (finiteGaussianNumerator f q.1 q.2 / vandermonde q.2) = _
    exact mul_div_cancel₀ _ (vandermonde_pos hq.2).ne'
  let J' := J.congr hU hJN
  have htime : J.time t x = (finiteGaussianNumeratorJets f).time t x :=
    (J'.time_eq_deriv htx).trans
      ((finiteGaussianNumeratorJets f).time_eq_deriv ⟨ht, mem_univ x⟩).symm
  have hhess : J.hessian t x = (finiteGaussianNumeratorJets f).hessian t x :=
    (J'.hessian_eq_fderiv hU htx).trans
      ((finiteGaussianNumeratorJets f).hessian_eq_fderiv
        (isOpen_finiteGaussianPositiveDomain n) ⟨ht, mem_univ x⟩).symm
  apply dysonVandermondeJetsOn_heat_to_dyson (finiteGaussianBackwardJets f) t hx
  change J.time t x = (1 / 2 : ℝ) * ∑ i, J.hessian t x (Pi.single i 1) (Pi.single i 1)
  rw [htime, hhess]
  exact finiteGaussianNumeratorJets_heat f ht x

/-- The displayed backward representative is exactly the actual analytic
Gaussian Dyson kernel action at positive elapsed time. -/
theorem finiteGaussianBackward_eq_integral_gaussianDyson {n : ℕ}
    (f : C_c((Fin n → ℝ), ℝ)) {t : ℝ≥0} (ht : t ≠ 0) (x : StrictY n) :
    finiteGaussianBackward f (t : ℝ) x.val =
      ∫ y : StrictY n, f y.val ∂gaussianDyson n t x := by
  let d : StrictY n → StrictY n → ℝ≥0∞ := fun z y =>
    ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a t b) z.val y.val) *
      (chamberVandermonde n y / chamberVandermonde n z)
  have hd : Measurable (Function.uncurry d) := by
    exact ((measurable_gaussian_determinant n t).comp
      (measurable_subtype_coe.prodMap measurable_subtype_coe)).ennreal_ofReal.mul
      (((measurable_chamberVandermonde n).comp measurable_snd).div
        ((measurable_chamberVandermonde n).comp measurable_fst))
  rw [gaussianDyson_eq_densityKernel n ht, densityKernel_apply _ hd]
  have hdx : Measurable (d x) := by
    convert! hd.comp (measurable_const.prodMk measurable_id) using 1
  rw [integral_withDensity_eq_integral_toReal_smul hdx]
  · have hreal (y : StrictY n) : (d x y).toReal • f y.val =
        (determinantKernel (fun a b => gaussianPDFReal a t b) x.val y.val *
          vandermonde y.val * f y.val) / vandermonde x.val := by
      simp only [d, chamberVandermonde, ENNReal.toReal_mul, ENNReal.toReal_div,
        ENNReal.toReal_ofReal (vandermonde_pos y.property).le,
        ENNReal.toReal_ofReal (vandermonde_pos x.property).le,
        ENNReal.toReal_ofReal (gaussian_determinant_nonneg x.val y.val t
          x.property.monotone y.property.monotone), smul_eq_mul]
      ring
    simp_rw [hreal]
    rw [integral_chamberVolume n (fun y =>
      (determinantKernel (fun a b => gaussianPDFReal a t b) x.val y *
        vandermonde y * f y) / vandermonde x.val), integral_div]
    simp only [finiteGaussianBackward, finiteGaussianNumerator,
      finiteGaussianDeterminant, gaussianHeatPDF, Real.toNNReal_coe]
  · exact Filter.Eventually.of_forall fun y => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.div_lt_top ENNReal.ofReal_ne_top
        (ne_of_gt (chamberVandermonde_pos_finite n x).1))

/-- The actual positive-time backward action has the Markov sup-norm bound. -/
theorem finiteGaussianBackward_abs_le {n : ℕ} (f : C_c((Fin n → ℝ), ℝ))
    {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x) :
    |finiteGaussianBackward f t x| ≤ ‖f.toBoundedContinuousFunction‖ := by
  have ht0 : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  have he := finiteGaussianBackward_eq_integral_gaussianDyson f ht0 (⟨x, hx⟩ : StrictY n)
  rw [Real.coe_toNNReal t ht.le] at he
  rw [he, ← Real.norm_eq_abs]
  simpa [Measure.real] using
    norm_integral_le_of_norm_le_const (μ := gaussianDyson n t.toNNReal ⟨x, hx⟩)
      (Filter.Eventually.of_forall fun y : StrictY n =>
        f.toBoundedContinuousFunction.norm_coe_le_norm y.val)

end
end InfiniteDyson
