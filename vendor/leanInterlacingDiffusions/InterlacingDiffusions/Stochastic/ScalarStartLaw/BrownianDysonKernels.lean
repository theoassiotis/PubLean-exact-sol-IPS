module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonScalar
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceLinks
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob

/-! The actual Brownian determinant kernels, Vandermonde transforms and
normalized strict-start initial fibre for Proposition 3.2. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

theorem fullLineBrownian_chamber (n : ℕ) :
    interiorStrictChamber (univ : Set ℝ) n = strictChamber n := by
  ext z
  simp [interiorStrictChamber,scalarInteriorProduct]

/-- The full-line physical and analytic strict carriers have identical
coordinate readouts. -/
def fullLineBrownianChamberEquiv (n : ℕ) :
    (interiorStrictChamber (univ : Set ℝ) n) ≃ᵐ StrictY n where
  toFun z := ⟨z.val,z.property.1⟩
  invFun z := ⟨z.val,z.property,fun _ => mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_subtype_coe.subtype_mk
  measurable_invFun := measurable_subtype_coe.subtype_mk

@[simp] theorem fullLineBrownianChamberEquiv_val (n : ℕ)
    (z : interiorStrictChamber (univ : Set ℝ) n) :
    (fullLineBrownianChamberEquiv n z).val = z.val := rfl

/-- Vandermonde weight on the physical full-line interior chamber. -/
def fullLineBrownianWeight (n : ℕ) (z : interiorStrictChamber (univ : Set ℝ) n) :
    ℝ≥0∞ :=
  chamberVandermonde n (fullLineBrownianChamberEquiv n z)

theorem measurable_fullLineBrownianWeight (n : ℕ) :
    Measurable (fullLineBrownianWeight n) :=
  (measurable_chamberVandermonde n).comp (fullLineBrownianChamberEquiv n).measurable

theorem fullLineBrownianWeight_pos_fin (n : ℕ) (z : interiorStrictChamber (univ : Set ℝ) n) :
    0 < fullLineBrownianWeight n z ∧ fullLineBrownianWeight n z < ∞ :=
  chamberVandermonde_pos_finite n (fullLineBrownianChamberEquiv n z)

section ActualRows

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {E : ScalarInteriorExhaustion univ 0} {b : ℝ → ℝ}
  (F : LifetimeScalarKernelFamily fullLineBrownianA b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn fullLineBrownianA b univ)
  (hb : b = fullLineBrownianB)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  {k : ℝ} (hk : 0 < k)

include hb in
set_option maxHeartbeats 1200000 in
/-- The actual killed-row kernel agrees with the Gaussian determinant
kernel on the strict chamber, at every elapsed time including zero. -/
theorem fullLineBrownian_actualKM_map {n : ℕ} (t : ℝ≥0)
    (x : interiorStrictChamber (univ : Set ℝ) n) :
    (actualFellerKMKernel F R hNull (mem_univ 0) hk t x).map (fullLineBrownianChamberEquiv n) =
      gaussianKM n t (fullLineBrownianChamberEquiv n x) := by
  let e := fullLineBrownianChamberEquiv n
  by_cases ht : t = 0
  · subst t
    rw [actualFellerKMKernel_zero,gaussianKM_zero,Kernel.id_apply,Kernel.id_apply,
      Measure.map_dirac' e.measurable]
  apply (strictYEmbedding n).map_injective
  rw [Measure.map_map measurable_subtype_coe e.measurable]
  change (actualFellerKMKernel F R hNull (mem_univ 0) hk t x).map Subtype.val =
    (gaussianKM n t (e x)).map Subtype.val
  obtain ⟨hm,hK⟩ := actualFellerKMKernel_map_physicalDensity F R hNull (mem_univ 0) hk
    (pos_iff_ne_zero.mpr ht) x
  have hp : actualLifetimeRegularDensity F R hNull (mem_univ 0) hk t =
      fun u v => gaussianPDFReal u t v :=
    funext (fullLineBrownian_scalarDensity F R hb hNull k hk (pos_iff_ne_zero.mpr ht))
  rw [hp] at hm hK
  let d (y : Fin n → ℝ) :=
    ENNReal.ofReal (determinantKernel (fun u v => gaussianPDFReal u t v) x.val y)
  have hd : Measurable d := hm
  rw [hK,gaussianKM_of_ne_zero n ht,gaussianKMPositive_apply]
  change (volume.restrict (interiorStrictChamber (univ : Set ℝ) n)).withDensity d =
    ((chamberVolume n).withDensity (d ∘ Subtype.val)).map Subtype.val
  rw [map_withDensity_observable _ _ _ measurable_subtype_coe hd,chamberVolume_map,
    fullLineBrownian_chamber]

include hb in
/-- The actual killed Brownian row has the Vandermonde eigenfunction
with eigenvalue one for all times. -/
theorem fullLineBrownian_actualKM_eigen {n : ℕ} (t : ℝ≥0)
    (x : interiorStrictChamber (univ : Set ℝ) n) :
    ∫⁻ y, fullLineBrownianWeight n y
      ∂actualFellerKMKernel F R hNull (mem_univ 0) hk t x =
      fellerDoobEigenvalue 0 t * fullLineBrownianWeight n x := by
  let e := fullLineBrownianChamberEquiv n
  change (∫⁻ y, chamberVandermonde n (e y)
    ∂actualFellerKMKernel F R hNull (mem_univ 0) hk t x) = _
  rw [← lintegral_map (measurable_chamberVandermonde n) e.measurable,
    fullLineBrownian_actualKM_map F R hb hNull hk,gaussianKM_vandermonde_eigen]
  simp [fellerDoobEigenvalue,fullLineBrownianWeight]

include hb in
/-- Conjugate an actual Brownian transform whose weight ratios are the
Vandermonde ratios to the analytic Dyson transition. -/
theorem fullLineBrownian_actualDoob_map {n : ℕ} (t : ℝ≥0)
    (w : interiorStrictChamber (univ : Set ℝ) n → ℝ≥0∞) (hw : Measurable w)
    (hRatio : ∀ x y, w y / w x =
      fullLineBrownianWeight n y / fullLineBrownianWeight n x)
    (x : interiorStrictChamber (univ : Set ℝ) n) :
    (actualFellerKMDoobKernel F R hNull (mem_univ 0) hk t (fellerDoobEigenvalue 0 t) w x).map
        (fullLineBrownianChamberEquiv n) =
      gaussianDyson n t (fullLineBrownianChamberEquiv n x) := by
  let e := fullLineBrownianChamberEquiv n
  let d (y : StrictY n) := chamberVandermonde n y / chamberVandermonde n (e x)
  have hd : Measurable d := (measurable_chamberVandermonde n).div_const _
  have hf : (fun y => w y / w x) = d ∘ e :=
    funext fun y => hRatio x y
  rw [actualFellerKMDoobKernel_apply F R hNull (mem_univ 0) hk t 0 w hw]
  simp only [neg_zero,zero_mul,Real.exp_zero,ENNReal.ofReal_one,one_mul]
  rw [hf,map_withDensity_observable _ _ _ e.measurable hd,
    fullLineBrownian_actualKM_map F R hb hNull hk]
  unfold gaussianDyson hTransform weightedKernel
  rw [Kernel.withDensity_apply _ (measurable_weight (measurable_chamberVandermonde n)
    (measurable_chamberVandermonde n) _)]
  simp [d,e]

end ActualRows

section InitialFibre

local notation "h" => fullLineBrownianWeight
local notation "H" => gtFibreNormalizer fullLineBrownianR 0 1
local notation "Λ" => gtLowerLink fullLineBrownianR 0 1

set_option maxHeartbeats 1100000 in
/-- The actual fibre integral and its normalized lower projection are
the printed Brownian normalizer and Brownian live kernel. -/
theorem fullLineBrownian_fibre {n : ℕ} (x : interiorStrictChamber (univ : Set ℝ) (n+1)) :
    H (h n) x = ENNReal.ofReal (vandermonde x.val / (n.factorial : ℝ)) ∧
    (Λ (h n) x).map (fullLineBrownianChamberEquiv n) =
      brownianLiveKernel n (fullLineBrownianChamberEquiv (n+1) x) := by
  obtain ⟨gbar,_,hg,hN,hLink⟩ :=
    gtFibreNormalizer_and_lowerLink_eq_density fullLineBrownianR 0 1 (mem_univ 0)
      (by norm_num) (h n) (measurable_fullLineBrownianWeight n)
  have hS : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)).restrict (fibre x.val), StrictMono y := by
    rw [← Measure.restrict_congr_set (strictFibre_ae_eq_fibre x.val)]
    exact (ae_restrict_mem (measurableSet_strictFibre x.val)).mono fun _ hy =>
      strictMono_of_mem_strictFibre x.property.1.monotone hy
  have hG : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)).restrict (fibre x.val),
      gbar y = ENNReal.ofReal (vandermonde y) := by
    filter_upwards [hS] with y hy
    exact hg ⟨y,hy,fun _ => mem_univ _⟩
  have hNorm : H (h n) x = ENNReal.ofReal (vandermonde x.val / (n.factorial : ℝ)) := by
    rw [hN]
    simp only [fullLineBrownian_scaleDensity,Finset.prod_const_one,ENNReal.ofReal_one,one_mul]
    rw [lintegral_congr_ae hG, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_vandermonde_fibre x.val),
      integral_vandermonde_fibre x.val x.property.1]
    filter_upwards [ae_restrict_mem (measurableSet_fibre x.val)] with y hy
    exact vandermonde_nonneg (monotone_of_mem_fibre x.property.1.monotone hy)
  refine ⟨hNorm,?_⟩
  let xx : StrictX n := ⟨x.val,x.property.1⟩
  apply (strictYEmbedding n).map_injective
  rw [Measure.map_map measurable_subtype_coe (fullLineBrownianChamberEquiv n).measurable]
  change (Λ (h n) x).map Subtype.val =
    (brownianLiveKernel n xx).map Subtype.val
  rw [← Kernel.map_apply (brownianLiveKernel n) measurable_subtype_coe,brownianLiveKernel_map,
    brownianKernel_apply,hLink,brownianMeasure]
  apply withDensity_congr_ae
  filter_upwards [hG] with y hy
  have hV := vandermonde_pos x.property.1
  have hFac : 0 < (n.factorial : ℝ) := by positivity
  have hdiv : 0 < vandermonde x.val / (n.factorial : ℝ) := div_pos hV hFac
  simp only [fullLineBrownian_scaleDensity,Finset.prod_const_one,ENNReal.ofReal_one,one_mul,
    hy,hNorm,← ENNReal.ofReal_div_of_pos hdiv,brownianDensity,xx]
  congr 1
  field_simp [hV.ne',hFac.ne']

theorem fullLineBrownian_fibre_pos_fin {n : ℕ} (x : interiorStrictChamber (univ : Set ℝ) (n+1)) :
    0 < H (h n) x ∧ H (h n) x < ∞ := by
  rw [(fullLineBrownian_fibre x).1]
  exact ⟨ENNReal.ofReal_pos.mpr (div_pos (vandermonde_pos x.property.1) (by positivity)),
    ENNReal.ofReal_lt_top⟩

theorem fullLineBrownian_fibre_ratio {n : ℕ}
    (x y : interiorStrictChamber (univ : Set ℝ) (n+1)) :
    H (h n) y / H (h n) x = h (n+1) y / h (n+1) x := by
  have hx := vandermonde_pos x.property.1
  have hf : 0 < (n.factorial : ℝ) := by positivity
  rw [(fullLineBrownian_fibre y).1,(fullLineBrownian_fibre x).1,
    ← ENNReal.ofReal_div_of_pos (div_pos hx hf)]
  change ENNReal.ofReal _ = ENNReal.ofReal (vandermonde y.val) / ENNReal.ofReal (vandermonde x.val)
  rw [← ENNReal.ofReal_div_of_pos hx]
  congr 1
  field_simp

end InitialFibre

end InterlacingDiffusions.Stochastic.ScalarStartLaw
