module

public import InterlacingDiffusions.Analysis.SpectralGroundStrict
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelSpectralExpansion
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKMKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeUniformTimeLaw
import InterlacingDiffusions.Kernel.KilledKarlinMcGregorDensity

/-! The original killed scalar rows supply the initial trace and the
nonnegative Karlin–McGregor rows needed for the strict ground state. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory InnerProductSpace
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {a b : ℝ → ℝ} {I : Set ℝ} {c k : ℝ}

/-- Every neighborhood of an interior point has positive speed mass. -/
theorem scalarSpeedMeasure_pos_of_interior_open
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) (hk : 0 < k)
    {x : ℝ} (hx : x ∈ I) {V : Set ℝ} (hV : IsOpen V) (hxV : x ∈ V) :
    0 < scalarSpeedMeasure a b I c k V := by
  apply pos_iff_ne_zero.mpr
  intro h
  have hnull := volume_restrict_absolutelyContinuous_scalarSpeedMeasure R hc hk h
  rw [Measure.restrict_apply hV.measurableSet] at hnull
  exact (Measure.measure_pos_of_mem_nhds (μ := (volume : Measure ℝ))
    ((hV.inter R.isOpen).mem_nhds ⟨hxV,hx⟩)).ne' hnull

/-- Reweighting each terminal coordinate by the actual scalar speed
preserves almost-everywhere nonnegativity on the strict chamber. -/
theorem determinantKernel_nonneg_orderedSpeed_of_lebesgue
    {n : ℕ} (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) (hk : 0 < k)
    (q : ℝ → ℝ → ℝ) (x : Fin n → ℝ)
    (hNonneg : 0 ≤ᵐ[(Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict
      (strictChamber n)] determinantKernel (fun z y => scalarSpeedWeight a b I c k y * q z y) x) :
    0 ≤ᵐ[orderedSpectralMeasure (scalarSpeedMeasure a b I c k) n] determinantKernel q x := by
  let μ := scalarSpeedMeasure a b I c k
  let w := scalarSpeedWeight a b I c k
  have hpi : Measure.pi (fun _ : Fin n => μ) ≪ Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) := by
    rw [show Measure.pi (fun _ : Fin n => μ) =
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).withDensity
        (fun y => ∏ i, ENNReal.ofReal (w (y i))) from
      pi_withDensity_scalar volume (fun _ => fun y => ENNReal.ofReal (w y))
        (fun _ => (scalarSpeedWeight_measurable R hc hk).ennreal_ofReal)]
    exact withDensity_absolutelyContinuous _ _
  have hI : ∀ᵐ y ∂μ, y ∈ I := ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R)
  filter_upwards [(hpi.restrict (strictChamber n)).ae_le hNonneg,
    ae_orderedSpectralMeasure_interior (n := n) μ hI] with y hY hy
  have hProd : 0 < ∏ i, w (y i) :=
    Finset.prod_pos (fun i _ => by
      change 0 < I.indicator (scalarSpeedDensity a b c k) (y i)
      rw [indicator_of_mem (hy.2 i)]
      exact R.speedDensity_pos hk (hy.2 i))
  have hDet :
      determinantKernel (fun z y => w y * q z y) x y =
        (∏ i, w (y i)) * determinantKernel q x y := by
    exact Matrix.det_mul_row (fun i => w (y i)) (Matrix.of (fun i j => q (x i) (y j)))
  change 0 ≤ determinantKernel (fun z y => w y * q z y) x y at hY
  rw [hDet] at hY
  exact nonneg_of_mul_nonneg_right hY hProd

/-- The real representatives of a complex speed L² Hilbert basis keep
the same scalar orthonormality and L² bounds. -/
theorem memLp_orthonormal_real_spectral_representatives
    (μ : Measure ℝ) (e : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (φ : ℕ → ℝ → ℝ)
    (hRep : ∀ i, (fun y => e i y) =ᵐ[μ] fun y => (φ i y : ℂ)) :
    (∀ i, MemLp (φ i) 2 μ) ∧
    ∀ i j, (∫ y, φ i y*φ j y ∂μ) = if i = j then 1 else 0 := by
  refine ⟨fun i => ?_,fun i j => ?_⟩
  · have hm : MemLp (Complex.reCLM ∘ (e i : ℝ → ℂ)) 2 μ :=
      Complex.reCLM.comp_memLp (e i)
    exact hm.ae_eq ((hRep i).mono fun y hy => by
      change e i y = (φ i y : ℂ) at hy
      rw [Function.comp_apply,hy,Complex.reCLM_apply,Complex.ofReal_re])
  · have he := orthonormal_iff_ite.mp e.orthonormal i j
    rw [L2.inner_def] at he
    have hEq : (∫ y, inner ℂ (e i y) (e j y) ∂μ) =
        ∫ y, (↑(φ i y*φ j y) : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hRep i,hRep j] with y hi hj
      rw [hi,hj,RCLike.inner_apply,Complex.conj_ofReal,Complex.ofReal_mul,mul_comm]
    rw [hEq,integral_complex_ofReal] at he
    by_cases hij : i = j <;> simp [hij] at he ⊢ <;> exact_mod_cast he

namespace LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (q : ℝ → ℝ → ℝ → ℝ)
  (hq : ∀ t > 0, ∀ x ∈ I, Measurable (q t x))
  (hq0 : ∀ t > 0, ∀ x ∈ I, ∀ y, 0 ≤ q t x y)
  (hDensity : ∀ (t : ℝ≥0), 0 < t → ∀ x : I,
    F.kernel R (x,t) = (scalarSpeedMeasure a b I c k).withDensity
      (fun y => ENNReal.ofReal (q t x.val y)))

include hq hq0 hDensity in
/-- The actual scalar killed row gives its real speed density finite
mass and the stochastic initial trace for bounded continuous tests. -/
theorem spectralGround_row_integrable_and_trace (x : I) :
    (∀ t > 0, Integrable (q t x.val) (scalarSpeedMeasure a b I c k)) ∧
    ∀ g : ℝ → ℝ, Continuous g → (∀ y, ‖g y‖ ≤ 1) →
      Tendsto (fun t => ∫ y, q t x.val y * g y ∂scalarSpeedMeasure a b I c k)
        (𝓝[>] (0 : ℝ)) (𝓝 (g x.val)) := by
  refine ⟨?_,?_⟩
  · intro t ht
    let T : ℝ≥0 := Real.toNNReal t
    have hT : 0 < T := Real.toNNReal_pos.mpr ht
    have hEq : (T : ℝ) = t := Real.coe_toNNReal t ht.le
    let : IsFiniteMeasure ((scalarSpeedMeasure a b I c k).withDensity
        (fun y => ENNReal.ofReal (q t x.val y))) := by
      rw [← hEq,← hDensity T hT x]
      exact ⟨(F.kernel_mass_le_one R (x,T)).trans_lt ENNReal.one_lt_top⟩
    exact integrable_scalarDensity_of_finite _ _ (hq t ht _ x.property) (hq0 t ht _ x.property)
  · intro g hg hb
    have hT : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0)) := by
      simpa only [Real.toNNReal_zero,id_eq] using tendsto_real_toNNReal
        (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)))
    apply ((F.realTimeKernel_integral_tendsto_at_zero R x g hg.measurable hg.continuousAt
      1 zero_le_one hb).comp hT).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hT0 := Real.toNNReal_pos.mpr ht0
    have hEq : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht0.le
    change (∫ y, g y ∂F.realStartKernel R (x.val,t.toNNReal)) =
      ∫ y, q t x.val y * g y ∂scalarSpeedMeasure a b I c k
    rw [F.realStartKernel_apply_of_mem R (x.val,t.toNNReal) x.property]
    change (∫ y, g y ∂F.kernel R (x,t.toNNReal)) = _
    rw [hDensity _ hT0 x,hEq,
      integral_withDensity_eq_integral_toReal_smul (hq t ht0 _ x.property).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hq0 t ht0 _ x.property _),smul_eq_mul]

include hq hq0 hDensity in
/-- The positive chamber row follows from the existing actual
collision- and lifetime-killed Karlin–McGregor identification. -/
theorem spectralGround_km_nonneg {n : ℕ}
    (hc : c ∈ I) (hk : 0 < k)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) (hx : x ∈ interiorStrictChamber I n) :
    0 ≤ᵐ[orderedSpectralMeasure (scalarSpeedMeasure a b I c k) n] determinantKernel (q t) x := by
  let T : ℝ≥0 := t.toNNReal
  have hT : 0 < T := Real.toNNReal_pos.mpr ht
  let P' := constructedBrownianDriverMeasure (Fin n)
  let D := constructedBrownianDriver (Fin n)
  let 𝒢 := constructedBrownianDriverFiltration (Fin n)
  let : IsProbabilityMeasure P' := constructedBrownianDriverMeasure_probability _
  obtain ⟨hD,hDa,hindD,_,_,hNull'⟩ := constructedBrownianDrivers_contract (Fin n)
  let X (i : Fin n) : I := ⟨x i,hx.2 i⟩
  obtain ⟨G,d,hd,hDPos,_⟩ := exists_lifetime_source_karlinMcGregor
    (D := D) (𝒢 := 𝒢) (hD := hD) (hDa := hDa) (hindD := hindD)
    F R hc hNull hNull' (constructedBrownianDrivers_iIndepFun_paths (Fin n))
    (constructedBrownianDrivers_vector_increment_indep (Fin n)) X hx.1 T hT
  let w := scalarSpeedWeight a b I c k
  let p (z y : ℝ) := w y * q t z y
  have hMeas (i : Fin n) : Measurable (p (x i)) :=
    (scalarSpeedWeight_measurable R hc hk).mul (hq t ht _ (hx.2 i))
  have hPos (i : Fin n) (y : ℝ) : 0 ≤ p (x i) y :=
    mul_nonneg (scalarSpeedWeight_nonneg R hk y) (hq0 t ht _ (hx.2 i) y)
  have hRow (i : Fin n) : F.kernel R (X i,T) =
      volume.withDensity (fun y => ENNReal.ofReal (p (x i) y)) := by
    have hEq : (T : ℝ) = t := Real.coe_toNNReal t ht.le
    rw [hDensity _ hT (X i),hEq,scalarSpeedMeasure,
      ← withDensity_mul volume (scalarSpeedWeight_measurable R hc hk).ennreal_ofReal
        (hq t ht _ (hx.2 i)).ennreal_ofReal]
    congr 1
    funext y
    exact (ENNReal.ofReal_mul (scalarSpeedWeight_nonneg R hk y)).symm
  have hAE := determinantKernel_ae_eq_of_scalar_density_versions x p d hMeas
    (fun i => (hd i).1) hPos (fun i => (hd i).2.1)
    (fun i => (hRow i).symm.trans (hd i).2.2.2.1)
  apply determinantKernel_nonneg_orderedSpeed_of_lebesgue R hc hk
  filter_upwards [hDPos,ae_restrict_of_ae hAE] with y hy he
  exact he.symm ▸ hy

include hq hq0 hDensity in
/-- The first spectral determinant of the original interior-lifetime
diffusion admits a strictly positive orientation. The supplied scalar
orthonormal expansion refers to the actual transition density. -/
theorem exists_sign_spectralDeterminant_pos_of_lifetime_expansion
    {n : ℕ} (hc : c ∈ I) (hk : 0 < k)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (lam : ℕ → ℝ) (hlam : StrictMono lam) (φ : ℕ → ℝ → ℝ)
    (hExpansion : ∀ t > 0, ∀ x ∈ I, ∀ y ∈ I,
      Tendsto (fun m : ℕ => ∑ i ∈ Finset.range m, Real.exp (-lam i*t)*φ i x*φ i y)
        atTop (𝓝 (q t x y)))
    (hLp : ∀ i, MemLp (φ i) 2 (scalarSpeedMeasure a b I c k))
    (horth : ∀ i j, ∫ y, φ i y * φ j y ∂scalarSpeedMeasure a b I c k =
      if i = j then 1 else 0)
    (hPhiCont : ∀ i : Fin n, ContinuousOn (φ i.val) I)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hQCont : ∀ x ∈ I, ContinuousOn (q t₀ x) I) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ interiorStrictChamber I n,
      0 < s * spectralDeterminant (fun i : Fin n => φ i.val) x := by
  let : NullSingletonClass (scalarSpeedMeasure a b I c k) := by
    unfold scalarSpeedMeasure
    infer_instance
  apply exists_sign_spectralDeterminant_pos_of_scalar_initial_trace (scalarSpeedMeasure a b I c k)
    I R.isOpen R.ordConnected.convex (ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R))
    (fun x hx V hV hxV => scalarSpeedMeasure_pos_of_interior_open R hc hk hx hV hxV)
    lam hlam φ q hExpansion hLp horth hPhiCont _ _ _ ht₀ hQCont
  · exact fun t ht x hx => (F.spectralGround_row_integrable_and_trace R q hq hq0 hDensity ⟨x,hx⟩).1 t ht
  · exact fun x hx => (F.spectralGround_row_integrable_and_trace R q hq hq0 hDensity ⟨x,hx⟩).2
  · exact fun t ht x hx => F.spectralGround_km_nonneg R q hq hq0 hDensity hc hk hNull ht x hx

/-- A real, continuously represented spectral basis of the original
scalar L² semigroup gives a strictly positive orientation of the
first determinant. All density, initial trace, and chamber sign
inputs here come from the actual lifetime-killed diffusion. -/
theorem exists_sign_spectralDeterminant_pos_of_lifetime_eigenbasis
    {n : ℕ} (hc : c ∈ I) (hk : 0 < k)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (lam : ℕ → ℝ) (hlam : StrictMono lam) (φ : ℕ → ℝ → ℝ)
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 (scalarSpeedMeasure a b I c k)))
    (hφ : ∀ j, ContinuousOn (φ j) I)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[scalarSpeedMeasure a b I c k] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t →
      actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk t (e j) =
        (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ interiorStrictChamber I n,
      0 < s * spectralDeterminant (fun i : Fin n => φ i.val) x := by
  let μ := scalarSpeedMeasure a b I c k
  let d (t : ℝ) := actualLifetimeRegularSpeedDensity F R hNull hc hk t.toNNReal
  have hCont (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) :
      ContinuousOn (d t x) I := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (actualLifetimeRegularSpeedDensity_continuous F R hNull hc hk t.toNNReal
      (Real.toNNReal_pos.mpr ht)).comp
      (continuous_const.prodMk continuous_id : Continuous (fun y : I => ((⟨x,hx⟩ : I),y)))
  have hOff (t x y : ℝ) (hy : y ∉ I) : d t x y = 0 := by
    simp [d,actualLifetimeRegularSpeedDensity,halfTimeRieszDensity,actualLifetimeRieszRow,hy]
  have hBorel (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) : Measurable (d t x) := by
    classical
    have he : I.piecewise (d t x) (fun _ => 0) = d t x := by
      funext y
      by_cases hy : y ∈ I
      · exact piecewise_eq_of_mem I _ _ hy
      · rw [piecewise_eq_of_notMem I _ _ hy,hOff t x y hy]
    rw [← he]
    exact (hCont t ht x hx).measurable_piecewise continuousOn_const R.isOpen.measurableSet
  have hPos (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) (y : ℝ) : 0 ≤ d t x y := by
    by_cases hy : y ∈ I
    · exact ((actualLifetimeRegularSpeedDensity_properties F R hNull hc hk
        (Real.toNNReal_pos.mpr ht)).2 ⟨x,hx⟩ ⟨y,hy⟩).le
    · exact (hOff t x y hy).symm ▸ le_rfl
  have hDensity (t : ℝ≥0) (ht : 0 < t) (x : I) :
      F.kernel R (x,t) = μ.withDensity (fun y => ENNReal.ofReal (d t x.val y)) := by
    simpa only [d,Real.toNNReal_coe] using
      ((actualLifetimeRegularSpeedDensity_properties F R hNull hc hk ht).1 x).2
  have hExpansion (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) :
      Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m, Real.exp (-lam j*t)*φ j x*φ j y)
        atTop (𝓝 (d t x y)) := by
    simpa only [d,Real.coe_toNNReal t ht.le] using
      actualLifetimeRegularSpeedDensity_spectral_tendsto F R hNull hc hk e φ lam hφ hRep hEigen
        (Real.toNNReal_pos.mpr ht) ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨hLp,hOrth⟩ := memLp_orthonormal_real_spectral_representatives μ e φ hRep
  exact F.exists_sign_spectralDeterminant_pos_of_lifetime_expansion R d hBorel hPos hDensity
    hc hk (fun N _ hN => hNull N hN) lam hlam φ hExpansion hLp hOrth
    (fun i => hφ i.val) (t₀ := 1) zero_lt_one (fun x hx => hCont 1 zero_lt_one x hx)

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
