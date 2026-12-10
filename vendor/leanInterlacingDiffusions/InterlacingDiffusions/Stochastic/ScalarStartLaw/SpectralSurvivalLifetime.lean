module

public import InterlacingDiffusions.Analysis.SpectralSurvivalExpansion
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularKMMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpectralGroundLifetime
import Mathlib.Tactic

/-! The speed-normalized determinant is the actual
collision- and lifetime-killed law. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "μ" => scalarSpeedMeasure a b I c k
local notation "q" => actualLifetimeRegularSpeedDensity F R hNull hc hk
local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "K" => actualLifetimeRegularKMMeasure F R hNull hc hk

theorem actualLifetimeRegularSpeedDensity_continuousOn_uncurry (t : ℝ≥0) (ht : 0 < t) :
    ContinuousOn (uncurry (q t)) (I ×ˢ I) := by
  let f (z : (I ×ˢ I : Set (ℝ × ℝ))) : I × I :=
    (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩)
  have hf : Continuous f :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  exact continuousOn_iff_continuous_domRestrict.mpr
    ((actualLifetimeRegularSpeedDensity_continuous F R hNull hc hk t ht).comp hf)

theorem actualLifetimeRegularSpeedDensity_measurable_uncurry (t : ℝ≥0) (ht : 0 < t) :
    Measurable (uncurry (q t)) := by
  classical
  let D := (I ×ˢ I : Set (ℝ × ℝ))
  have hEq : D.piecewise (uncurry (q t)) (fun _ => 0) = uncurry (q t) := by
    funext y
    by_cases hy : y ∈ D
    · exact piecewise_eq_of_mem D _ _ hy
    · rw [piecewise_eq_of_notMem D _ _ hy]
      change 0 = q t y.1 y.2
      by_cases h1 : y.1 ∈ I
      · have h2 : y.2 ∉ I := fun h2 => hy ⟨h1,h2⟩
        simp [actualLifetimeRegularSpeedDensity,halfTimeRieszDensity,actualLifetimeRieszRow,h2]
      · simp [actualLifetimeRegularSpeedDensity,halfTimeRieszDensity,actualLifetimeRieszRow,h1]
  rw [← hEq]
  exact (actualLifetimeRegularSpeedDensity_continuousOn_uncurry F R hNull hc hk t ht).measurable_piecewise
    continuousOn_const (R.isOpen.measurableSet.prod R.isOpen.measurableSet)

/-- Exact change of reference to terminal speed in the original
Karlin–McGregor measure. -/
theorem actualLifetimeRegularKMMeasure_eq_orderedSpectralMeasure_withDensity {n : ℕ}
    (t : ℝ≥0) (ht : 0 < t) (x : Fin n → ℝ) :
    K t x = (orderedSpectralMeasure μ n).withDensity
      (fun y => ENNReal.ofReal (determinantKernel (q t) x y)) := by
  let w := scalarSpeedWeight a b I c k
  let d (y : Fin n → ℝ) := ∏ i, ENNReal.ofReal (w (y i))
  have hw := scalarSpeedWeight_measurable R hc hk
  have hd : Measurable d := Finset.measurable_prod _ (fun i _ => hw.ennreal_ofReal.comp (measurable_pi_apply i))
  have he : Measure.pi (fun _ : Fin n => μ) =
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).withDensity d :=
    pi_withDensity_scalar volume (fun _ => fun z => ENNReal.ofReal (w z))
      (fun _ => hw.ennreal_ofReal)
  have hq : Measurable (fun y => ENNReal.ofReal (determinantKernel (q t) x y)) :=
    ((measurable_uncurry_spectralKM_determinant
      (actualLifetimeRegularSpeedDensity_measurable_uncurry F R hNull hc hk t ht)).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [actualLifetimeRegularKMMeasure,orderedSpectralMeasure,he,
    restrict_withDensity (measurableSet_strictChamber n),← withDensity_mul _ hd hq]
  apply withDensity_congr_ae
  refine ae_of_all _ fun y => ?_
  have hDet : determinantKernel (p t) x y =
      (∏ i, w (y i)) * determinantKernel (q t) x y :=
    Matrix.det_mul_row (fun i => w (y i)) (Matrix.of (fun i j => q t (x i) (y j)))
  have hW (i : Fin n) : 0 ≤ w (y i) := scalarSpeedWeight_nonneg R hk (y i)
  change ENNReal.ofReal (determinantKernel (p t) x y) =
    (∏ i, ENNReal.ofReal (w (y i))) * ENNReal.ofReal (determinantKernel (q t) x y)
  rw [hDet,ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hW i),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hW i)]

/-- Nonnegativity of the actual speed determinant on its ordered
reference space. -/
theorem actualLifetimeRegularSpeedDensity_km_nonneg {n : ℕ}
    (t : ℝ≥0) (ht : 0 < t) (x : Fin n → ℝ) (hx : x ∈ interiorStrictChamber I n) :
    0 ≤ᵐ[orderedSpectralMeasure μ n] determinantKernel (q t) x := by
  let X : interiorStrictChamber I n := ⟨x,hx⟩
  let T : ScalarPositiveTime := ⟨t,ht⟩
  let D (z : I × ScalarPositiveTime) (y : ℝ) := p z.2.val z.1.val y
  have hP := actualLifetimeRegularDensity_measurable F R hNull hc hk
  have hRows (z : I × ScalarPositiveTime) := actualLifetimeRegularDensity_properties F R hNull hc hk z.2.property
  have hSignP := (lifetimeKMPositiveKernel_properties_of_regular D F R hc
    (fun N _ hN => hNull N hN) hP (fun z y => (hRows z).2.1 z.1 y)
    (fun z => ((hRows z).1 z.1).2) (X,T)).1
  apply determinantKernel_nonneg_orderedSpeed_of_lebesgue R hc hk
  filter_upwards [hSignP] with y hy
  have hEq : determinantKernel (realStartDensity D T) x y =
      determinantKernel (fun u v => scalarSpeedWeight a b I c k v * q t u v) x y := by
    unfold determinantKernel
    congr 1
    ext i j
    exact realStartDensity_of_mem D T (⟨x i,hx.2 i⟩ : I) (y j)
  change 0 ≤ determinantKernel (realStartDensity D T) x y at hy
  exact hEq ▸ hy

/-- The actual chamber's survival mass is the integral of the real
speed determinant on its ordered reference space. -/
theorem actualLifetimeRegularKMMeasure_real_univ_eq_integral {n : ℕ}
    (t : ℝ≥0) (ht : 0 < t) (x : Fin n → ℝ) (hx : x ∈ interiorStrictChamber I n) :
    (K t x).real univ = ∫ y, determinantKernel (q t) x y ∂orderedSpectralMeasure μ n := by
  have hSign := actualLifetimeRegularSpeedDensity_km_nonneg F R hNull hc hk t ht x hx
  have hMeas : Measurable (fun y => ENNReal.ofReal (determinantKernel (q t) x y)) :=
    ((measurable_uncurry_spectralKM_determinant
      (actualLifetimeRegularSpeedDensity_measurable_uncurry F R hNull hc hk t ht)).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  calc
    (K t x).real univ = ∫ _y, (1 : ℝ) ∂K t x := by simp [integral_const]
    _ = _ := by
      rw [actualLifetimeRegularKMMeasure_eq_orderedSpectralMeasure_withDensity F R hNull hc hk t ht x,
        integral_withDensity_eq_integral_toReal_smul hMeas
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [hSign] with y hy
      change (ENNReal.ofReal (determinantKernel (q t) x y)).toReal * 1 = _
      rw [ENNReal.toReal_ofReal hy,mul_one]

include R in
/-- Extension by zero outside the physical interval gives measurable
real eigenfunction representatives with unchanged speed L² classes. -/
theorem scalarSpectralRepresentatives_indicator_contract
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (φ : ℕ → ℝ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) I)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[μ] fun y => (φ j y : ℂ)) :
    (∀ j, Measurable (I.indicator (φ j))) ∧
    (∀ j, ContinuousOn (I.indicator (φ j)) I) ∧
    ∀ j, (fun y => e j y) =ᵐ[μ] fun y => ((I.indicator (φ j) y : ℝ) : ℂ) := by
  classical
  refine ⟨fun j => ?_,fun j => ?_,fun j => ?_⟩
  · rw [← Set.piecewise_eq_indicator]
    exact (hφ j).measurable_piecewise continuousOn_const R.isOpen.measurableSet
  · exact (hφ j).congr (fun y hy => indicator_of_mem hy _)
  · filter_upwards [hRep j,ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R :
      μ Iᶜ = 0)] with y hy hY
    rw [indicator_of_mem hY]
    exact hy

/-- Equation (40) for the survival probabilities of the actual
collision- and lifetime-killed diffusion under finite speed mass.
The supplied eigenbasis is for the original scalar L² semigroup. -/
theorem actualLifetimeRegularKMMeasure_spectral_survival {n : ℕ} [IsFiniteMeasure μ]
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) I)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[μ] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (r : ℝ≥0), 0 < r →
      actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk r (e j) =
        (Real.exp (-lam j*(r : ℝ)) : ℂ) • e j)
    (t : ℝ≥0) (ht : 0 < t) :
    let ν := orderedSpectralMeasure μ n
    let S (x : Fin n → ℝ) (s : powersetCard ℕ n) :=
      spectralChamberExpansionCoefficient lam φ (t : ℝ) x s *
        ∫ y, spectralFeatureMinor φ s y ∂ν
    (∀ x ∈ interiorStrictChamber I n, HasSum (S x) ((K t x).real univ)) ∧
    ∀ C : Set (Fin n → ℝ), IsCompact C → C ⊆ interiorStrictChamber I n →
      TendstoUniformlyOn (fun N x => ∑ s ∈ spectralSelectionsBelow n N, S x s)
        (fun x => (K t x).real univ) atTop C := by
  let : NullSingletonClass μ := by
    unfold scalarSpeedMeasure
    infer_instance
  let ν := orderedSpectralMeasure μ n
  let ψ (j : ℕ) := I.indicator (φ j)
  obtain ⟨hψM,hψC,hψR⟩ := scalarSpectralRepresentatives_indicator_contract R e φ hφ hRep
  obtain ⟨hLp,hOrth⟩ := memLp_orthonormal_real_spectral_representatives μ e ψ hψR
  have hI : ∀ᵐ y ∂μ, y ∈ I := ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R)
  let Q (r : ℝ) := q r.toNNReal
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hQ (r : ℝ) (hr : 0 < r) (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) :
      HasSum (fun k => Real.exp (-lam k*r)*ψ k x*ψ k y) (Q r x y) := by
    simpa only [Real.coe_toNNReal r hr.le,Q] using
      actualLifetimeRegularSpeedDensity_spectral_hasSum F R hNull hc hk e ψ lam hψC hψR
        hEigen (Real.toNNReal_pos.mpr hr) ⟨x,hx⟩ ⟨y,hy⟩
  have hMinor (x : Fin n → ℝ) (hx : ∀ i, x i ∈ I) (s : powersetCard ℕ n) :
      spectralFeatureMinor ψ s x = spectralFeatureMinor φ s x := by
    unfold spectralFeatureMinor spectralDeterminant
    congr 1
    ext i j
    exact indicator_of_mem (hx j) _
  have hTerm (x : Fin n → ℝ) (hx : ∀ i, x i ∈ I) (s : powersetCard ℕ n) :
      spectralChamberExpansionCoefficient lam ψ (t : ℝ) x s *
        (∫ y, spectralFeatureMinor ψ s y ∂ν) =
      spectralChamberExpansionCoefficient lam φ (t : ℝ) x s *
        (∫ y, spectralFeatureMinor φ s y ∂ν) := by
    unfold spectralChamberExpansionCoefficient
    rw [hMinor x hx s]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_orderedSpectralMeasure_interior (n := n) μ hI] with y hy
    exact hMinor y hy.2 s
  have hMass (x : Fin n → ℝ) (hx : x ∈ interiorStrictChamber I n) :
      (∫ y, determinantKernel (Q (t : ℝ)) x y ∂ν) = (K t x).real univ := by
    simpa only [Q,Real.toNNReal_coe] using
      (actualLifetimeRegularKMMeasure_real_univ_eq_integral F R hNull hc hk t ht x hx).symm
  refine ⟨?_,?_⟩
  · intro x hx
    rw [← hMass x hx]
    exact ((determinantKernel_spectral_survival_hasSum μ I hI lam ψ Q hQ hψM hLp hOrth
      htR x hx.2).2).congr_fun (fun s => (hTerm x hx.2 s).symm)
  · intro C hC hCI
    have hCont : ContinuousOn (fun z : ℝ × ℝ => Q (2*(t : ℝ)) z.1 z.2) (I ×ˢ I) :=
      actualLifetimeRegularSpeedDensity_continuousOn_uncurry F R hNull hc hk _ (by positivity)
    have h := tendstoUniformlyOn_determinantKernel_spectral_survival μ I hI lam ψ Q
      hQ hψM hLp hOrth hψC htR hCont C hC (fun x hx => (hCI hx).2)
    refine (h.congr (.of_forall fun N x hx => ?_)).congr_right (fun x hx => hMass x (hCI hx))
    exact Finset.sum_congr rfl (fun s _ => hTerm x (hCI hx).2 s)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
