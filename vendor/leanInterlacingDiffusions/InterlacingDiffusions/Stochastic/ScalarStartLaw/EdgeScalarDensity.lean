module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarLifetimeKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedDensityRows

/-! Identification of the pointwise actual scalar densities in §4. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BoundedContinuousFunction CompactlySupported

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem exists_boundedContinuous_eqOn_Icc {v : ℝ → ℝ} {l u : ℝ}
    (hlu : l ≤ u) (hv : ContinuousOn v (Icc l u)) :
    ∃ f : ℝ →ᵇ ℝ, EqOn f v (Icc l u) := by
  let w (x : ℝ) := v (projIcc l u hlu x).val
  have hw : Continuous w :=
    (continuousOn_iff_continuous_domRestrict.mp hv).comp continuous_projIcc
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hW (x : ℝ) : ‖w x‖ ≤ C := hC _ (projIcc l u hlu x).property
  let f := BoundedContinuousFunction.mkOfBound ⟨w,hw⟩ (C+C) fun x y => by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hW x) (hW y))
  refine ⟨f,fun x hx => ?_⟩
  change v (projIcc l u hlu x).val = v x
  rw [projIcc_of_mem _ hx]

private theorem eq_of_integral_mul_eq_of_compact_tests {I : Set ℝ} (hI : IsOpen I)
    {p q : ℝ → ℝ} (hp : ContinuousOn p I) (hq : ContinuousOn q I)
    (hEq : ∀ l u, l < u → Icc l u ⊆ I →
      ∀ f : ℝ →ᵇ ℝ, HasCompactSupport f → (∀ z ∉ Icc l u, f z = 0) →
        (∫ z, p z * f z) = ∫ z, q z * f z) :
    EqOn p q I := by
  have hle (v w : ℝ → ℝ) (hv : ContinuousOn v I) (hw : ContinuousOn w I)
      (hTests : ∀ l u, l < u → Icc l u ⊆ I →
        ∀ f : ℝ →ᵇ ℝ, HasCompactSupport f → (∀ z ∉ Icc l u, f z = 0) →
          (∫ z, v z * f z) = ∫ z, w z * f z)
      {x : ℝ} (hx : x ∈ I) : v x ≤ w x := by
    by_contra! hgt
    have hpos : IsOpen ({z | w z < v z} ∩ I) := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      exact inter_mem ((hw.continuousAt (hI.mem_nhds hz.2)).eventually_lt
        (hv.continuousAt (hI.mem_nhds hz.2)) hz.1) (hI.mem_nhds hz.2)
    obtain ⟨l,u,hlx,hxu,hsub⟩ := scalar_open_interval_margin hpos ⟨hgt,hx⟩
    have hlu := hlx.trans hxu
    have hUI : Icc l u ⊆ I := hsub.trans inter_subset_right
    have hxU : x ∈ Icc l u := ⟨hlx.le,hxu.le⟩
    obtain ⟨ϕ,hϕx,hϕzero,hϕsupp,hϕrange⟩ :=
      exists_continuous_one_zero_of_isCompact (s := {x}) (t := (Ioo l u)ᶜ)
        isCompact_singleton isOpen_Ioo.isClosed_compl
        (disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr ⟨hlx,hxu⟩))
    let f : ℝ →ᵇ ℝ := (⟨ϕ,hϕsupp⟩ : C_c(ℝ, ℝ)).toBoundedContinuousFunction
    have hf0 (z : ℝ) (hz : z ∉ Icc l u) : f z = 0 := hϕzero (fun h => hz (Ioo_subset_Icc_self h))
    have hfx : f x = 1 := hϕx (mem_singleton x)
    have hfC : HasCompactSupport f := hϕsupp
    obtain ⟨v',hv'⟩ := exists_boundedContinuous_eqOn_Icc hlu.le (hv.mono hUI)
    obtain ⟨w',hw'⟩ := exists_boundedContinuous_eqOn_Icc hlu.le (hw.mono hUI)
    have hprod {r : ℝ → ℝ} {s : ℝ →ᵇ ℝ} (hs : EqOn s r (Icc l u)) :
        (fun z => s z * f z) = fun z => r z * f z := by
      funext z
      by_cases hz : z ∈ Icc l u
      · rw [hs hz]
      · rw [hf0 z hz,mul_zero,mul_zero]
    have hT := hTests l u hlu hUI f hfC hf0
    rw [← hprod hv',← hprod hw'] at hT
    let d (z : ℝ) := (v' z - w' z) * f z
    have hd : Continuous d := (v'.continuous.sub w'.continuous).mul f.continuous
    have hdC : HasCompactSupport d := hfC.mul_left
    have hd0 : 0 ≤ d := by
      intro z
      change 0 ≤ (v' z-w' z) * f z
      by_cases hz : z ∈ Icc l u
      · exact mul_nonneg (sub_nonneg.mpr (by rw [hv' hz,hw' hz]; exact (hsub hz).1.le))
          (hϕrange z).1
      · rw [hf0 z hz,mul_zero]
    have hdx : d x ≠ 0 := by
      change (v' x - w' x) * f x ≠ 0
      rw [hv' hxU,hw' hxU,hfx,mul_one]
      exact (sub_pos.mpr hgt).ne'
    have hdpos := hd.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) hdC hd0 hdx
    have hvi : Integrable (fun z => v' z * f z) volume :=
      (v'.continuous.mul f.continuous).integrable_of_hasCompactSupport
      (μ := volume) hfC.mul_left
    have hwi : Integrable (fun z => w' z * f z) volume :=
      (w'.continuous.mul f.continuous).integrable_of_hasCompactSupport
      (μ := volume) hfC.mul_left
    have hZero : (∫ z, d z) = 0 := by
      simp only [d,sub_mul]
      rw [integral_sub hvi hwi,hT,sub_self]
    exact (ne_of_gt hdpos) hZero
  intro x hx
  exact le_antisymm (hle p q hp hq hEq hx)
    (hle q p hq hp (fun l u hlu hsub f hf hf0 => (hEq l u hlu hsub f hf hf0).symm) hx)

namespace LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  (F : LifetimeScalarKernelFamily a (fun z => deriv a z + b z) E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- At every positive time and both interior points the actual drift-shifted
Lebesgue density equals the transposed actual Siegmund dual density with
the discount factor in the corrected equation (54). -/
theorem actualLifetimeRegularDensity_edge_conjugacy
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hanchor : anchor ∈ I) (hb : ContDiffOn ℝ 1 b I) {scale c : ℝ}
    (hscale : 0 < scale) (hc : ∀ z ∈ I, deriv b z = c)
    (x y : I) {t : ℝ≥0} (ht : 0 < t) :
    actualLifetimeRegularDensity F R.edgeShift hNull hanchor hscale t x.val y.val =
      Real.exp (-c * (t : ℝ)) *
        actualLifetimeRegularDensity G R.dual hNull hanchor
          (one_div_pos.mpr (mul_pos (R.positive _ hanchor) hscale)) t y.val x.val := by
  let kd := 1 / (a anchor * scale)
  have hkd : 0 < kd := one_div_pos.mpr (mul_pos (R.positive _ hanchor) hscale)
  let p := actualLifetimeRegularDensity F R.edgeShift hNull hanchor hscale t x.val
  let q := actualLifetimeRegularDensity G R.dual hNull hanchor hkd t x.val
  let h := edgeInverseScale a b anchor scale
  let A := Real.exp (c * (t : ℝ)) * h x.val
  have hh := (R.edgeInverseScale_contDiffOn hb hanchor hscale).continuousOn
  have hp := actualLifetimeRegularDensity_continuousOn_terminal F R.edgeShift hNull hanchor hscale ht x
  have hq := actualLifetimeRegularDensity_continuousOn_terminal G R.dual hNull hanchor hkd ht x
  have hFp := actualLifetimeRegularDensity_properties F R.edgeShift hNull hanchor hscale ht
  have hGq := actualLifetimeRegularDensity_properties G R.dual hNull hanchor hkd ht
  have hX : EqOn (h * q) (fun z => A * p z) I := by
    apply eq_of_integral_mul_eq_of_compact_tests R.isOpen (hh.mul hq) (continuousOn_const.mul hp)
    intro l u hlu hsub f hfs hf0
    obtain ⟨w,hw⟩ := exists_boundedContinuous_eqOn_Icc hlu.le (hh.mono hsub)
    let g := w * f
    have hg (z : ℝ) : g z = h z * f z := by
      change w z * f z = h z * f z
      by_cases hz : z ∈ Icc l u
      · rw [hw hz]
      · rw [hf0 z hz,mul_zero,mul_zero]
    have he := F.realStartKernel_integral_edge_conjugacy G R (fun N _ h => hNull N h)
      hanchor hb hscale hc x (NNReal.coe_pos.mpr ht) f g (fun z _ => hg z)
    rw [Real.toNNReal_coe, F.realStartKernel_apply_of_mem R.edgeShift _ x.prop,
      G.realStartKernel_apply_of_mem R.dual _ x.prop, ← F.kernel_apply R.edgeShift x t,
      ← G.kernel_apply R.dual x t, (hFp.1 x).2, (hGq.1 x).2] at he
    have hInt (d : ℝ → ℝ) (hd : Integrable d volume) (h0 : ∀ z, 0 ≤ d z)
        (f' : ℝ →ᵇ ℝ) :
        (∫ z, f' z ∂volume.withDensity (fun z => ENNReal.ofReal (d z))) =
          ∫ z, d z * f' z := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hd.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Eventually.of_forall fun z => by
        dsimp only
        rw [ENNReal.toReal_ofReal (h0 z), smul_eq_mul])
    rw [hInt _ (hGq.1 x).1 (hGq.2.1 x) g,
      hInt _ (hFp.1 x).1 (hFp.2.1 x) f, ← integral_const_mul] at he
    convert he using 1
    · apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only
        rw [Pi.mul_apply,hg]
        ring
    · apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only
        rw [Pi.mul_apply,mul_assoc]
  have he := hX y.prop
  change h y.val * q y.val = A * p y.val at he
  have hs := actual_dual_density_source_speed_symmetry G R hNull hanchor hscale ht x y
  let m := scalarScaleDensity a b anchor scale
  have hmx : 0 < m x.val := scalarScaleDensity_pos _ _ _ hscale _
  have hmy : 0 < m y.val := scalarScaleDensity_pos _ _ _ hscale _
  let qT := actualLifetimeRegularDensity G R.dual hNull hanchor hkd t y.val x.val
  change q y.val * m x.val = qT * m y.val at hs
  change (m y.val)⁻¹ * q y.val = (Real.exp (c * (t : ℝ)) * (m x.val)⁻¹) * p y.val at he
  field_simp [hmx.ne',hmy.ne'] at he
  have heq : qT = Real.exp (c * (t : ℝ)) * p y.val := by
    apply (mul_left_cancel₀ hmy.ne')
    calc
      m y.val * qT = q y.val * m x.val := by linarith only [hs]
      _ = m y.val * (Real.exp (c * (t : ℝ)) * p y.val) := by linear_combination he
  change p y.val = Real.exp (-c * (t : ℝ)) * qT
  rw [heq, ← mul_assoc, ← Real.exp_add]
  simp [neg_mul]

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
