module

public import InterlacingDiffusions.Analysis.DiffusionBlockProjectionFTC
public import InterlacingDiffusions.BrownianSupport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedDensityRows
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity

/-! The actual initial-Y weighted determinant identity on the unequal
fibre and its normalized density form in the nonregular source case.
Source arXiv:1607.07182v3, equations (24), (25) and (27). -/

@[expose] public section
noncomputable section

open Matrix MeasureTheory Set ProbabilityTheory
open scoped BigOperators NNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k

/-- Local FTC data for the actual initial-Y rows lie wholly in compact
scalar intervals inside the physical interior. -/
theorem actual_diffusionProjectionLocalData_of_nonregular {nx ny : ℕ}
    (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤ ∨ scalarFellerUpperN a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (xp : Fin nx → ℝ) (yp l u : Fin ny → ℝ)
    (hxp : ∀ i, xp i ∈ I) (hyp : ∀ j, yp j ∈ I)
    (horder : ∀ j, l j ≤ u j) (hInner : ∀ j, Icc (l j) (u j) ⊆ I) :
    DiffusionProjectionLocalData (p t) (F.absorbedRealCDF t) (phat t) mhat xp yp l u where
  ordered := horder
  speed_ne_zero _ z _ := (scalarScaleDensity_pos a b c hk z).ne'
  p_cont i j :=
    ((actualLifetimeRegularDensity_continuousOn_pair F R hNull hc hk ht).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz,hxp j⟩)).mono (hInner i)
  p_diff i j z hz := actualLifetimeRegularDensity_differentiableAt_start F R hNull hc hk ht
    (hInner i (Ioo_subset_Icc_self hz)) ⟨xp j,hxp j⟩
  p_deriv_integrable i j := by
    have h := (actualLifetimeRegularDensity_start_deriv_continuousOn_pair F R hNull hc hk ht).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun z (hz : z ∈ Icc (l i) (u i)) => ⟨hInner i hz,hxp j⟩)
    exact h.integrableOn_compact isCompact_Icc
  F_cont i j z hz := (actual_absorbedCDF_start_deriv_of_nonregular F G R hNull hc hk hv
    hLower hUpper ht ⟨z,hInner i hz⟩ ⟨yp j,hyp j⟩).continuousAt.continuousWithinAt
  F_deriv i j z hz := actual_absorbedCDF_start_deriv_of_nonregular F G R hNull hc hk hv
    hLower hUpper ht ⟨z,hInner i (Ioo_subset_Icc_self hz)⟩ ⟨yp j,hyp j⟩
  reverse_integrable _ j :=
    (((actualLifetimeRegularDensity_properties G R.dual hNull hc kd_pos ht).1 ⟨yp j,hyp j⟩).1).integrableOn
  speed_symm i j z hz := by
    simpa only [mul_comm] using
      actual_dual_density_source_speed_symmetry G R hNull hc hk ht ⟨z,hInner i hz⟩ ⟨yp j,hyp j⟩

/-- The actual unequal weighted determinant identity on the source fibre,
including the integrability of the signed density that appears in it. -/
theorem integral_actual_weighted_unequalDensity_of_nonregularBC {n : ℕ}
    (hv : v ∈ I) (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x xp : Fin (n + 1) → ℝ) (yp : Fin n → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I) (hyp : ∀ j, yp j ∈ I) (hOrder : Monotone x) :
    let d := fun y : Fin n → ℝ => (∏ i, mhat (y i)) *
      BlockFormula.unequalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x xp y yp
    IntegrableOn d (fibre x) volume ∧
      (∫ y in fibre x, d y) = (∏ j, mhat (yp j)) * determinantKernel (p t) x xp := by
  let h := actual_diffusionProjectionLocalData_of_nonregular F G R hNull hc hk hv
    (Or.inl hLower) (Or.inl hUpper) ht xp yp (lower x) (upper x) hxp hyp
    (fun i => hOrder i.castSucc_lt_succ.le) (fun i => R.ordConnected.out (hx _) (hx _))
  refine ⟨?_, BlockFormula.integral_weighted_unequalDensity (p t) (F.absorbedRealCDF t)
    (phat t) mhat x xp yp h⟩
  simpa only [fibre, BlockFormula.unequalDensity_eq_diffusionBlockDensity] using
    integrableOn_weighted_diffusionBlockDensity_rectangle
      (fun i j => if i.val ≤ j.val then 1 else 0) (p t) (F.absorbedRealCDF t)
      (phat t) mhat x xp yp (lower x) (upper x) h.integrable_lowerRows

include R in
/-- A finite initial unequal fibre is a.e. in the strict Y chamber when
all source X coordinates lie in the physical interval. -/
theorem ae_mem_actual_unequalFibre_interiorStrictChamber {n : ℕ}
    (x : Fin (n + 1) → ℝ) (hx : ∀ i, x i ∈ I) (hOrder : Monotone x) :
    ∀ᵐ y ∂((volume : Measure (Fin n → ℝ)).restrict (fibre x)), y ∈ interiorStrictChamber I n := by
  rw [Measure.restrict_congr_set (strictFibre_ae_eq_fibre x).symm]
  filter_upwards [ae_restrict_mem (measurableSet_strictFibre x)] with y hy
  refine ⟨strictMono_of_mem_strictFibre hOrder hy,fun i => ?_⟩
  have hyf : y ∈ fibre x := strictFibre_subset_fibre x hy
  exact R.ordConnected.out (hx i.castSucc) (hx i.succ) ⟨hyf.1 i,hyf.2 i⟩

/-- Literal density identity for the normalized source link and the
exponential Doob factors. The actual speed-weighted fibre integrals
are assumed finite and strictly positive at both upper configurations. -/
theorem integral_actual_normalized_weighted_unequalDensity_of_nonregularBC {n : ℕ}
    (hv : v ∈ I) (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (lambda : ℝ) (hhat : (Fin n → ℝ) → ℝ)
    (x xp : Fin (n + 1) → ℝ) (yp : Fin n → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hOrder : StrictMono x)
    (hPos : ∀ y ∈ interiorStrictChamber I n, 0 < hhat y)
    (hHx : IntegrableOn (fun y : Fin n → ℝ => (∏ i, mhat (y i)) * hhat y) (fibre x) volume ∧
      0 < diffusionProjectionNormalizer mhat hhat x)
    (hHxp : IntegrableOn (fun y : Fin n → ℝ => (∏ i, mhat (y i)) * hhat y) (fibre xp) volume ∧
      0 < diffusionProjectionNormalizer mhat hhat xp) :
    let rate := Real.exp (-lambda * (t : ℝ))
    let H := diffusionProjectionNormalizer mhat hhat
    let q := fun y => BlockFormula.unequalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x xp y yp
    let d := fun y : Fin n → ℝ => (((∏ i, mhat (y i)) * hhat y) / H x) *
      ((rate * hhat yp / hhat y) * q y)
    IntegrableOn d (fibre x) volume ∧ (∫ y in fibre x, d y) =
      ((rate * H xp / H x) * determinantKernel (p t) x xp) *
        (((∏ j, mhat (yp j)) * hhat yp) / H xp) := by
  let h := actual_diffusionProjectionLocalData_of_nonregular F G R hNull hc hk hv
    (Or.inl hLower) (Or.inl hUpper) ht xp yp (lower x) (upper x) hxp hyp
    (fun i => hOrder.monotone i.castSucc_lt_succ.le) (fun i => R.ordConnected.out (hx _) (hx _))
  have hh : ∀ᵐ y ∂((volume : Measure (Fin n → ℝ)).restrict (fibre x)), hhat y ≠ 0 :=
    (ae_mem_actual_unequalFibre_interiorStrictChamber R x hx hOrder.monotone).mono
      (fun y hy => (hPos y hy).ne')
  exact BlockFormula.integral_normalized_weighted_unequalDensity (p t) (F.absorbedRealCDF t)
    (phat t) mhat hhat (Real.exp (-lambda * (t : ℝ))) x xp yp h hh hHx hHxp

end InterlacingDiffusions.Stochastic.ScalarStartLaw
