module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelAction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedReferenceApproximation
public import InterlacingDiffusions.Analysis.HalfTimeSpectralSeries

/-! Scalar spectral expansion of the actual speed transition density in §3.9.1.
The Hilbert basis and its eigenrelations for the actual L² operator are
inputs. The pointwise expansion follows from the half-time Riesz rows. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace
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

local notation "ν" => scalarSpeedMeasure a b I c k
local notation "H" => Lp ℂ 2 ν
local notation "S" => actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk
local notation "Q" => actualKernelL2Riesz F R hNull hc hk
local notation "A" => actualKernelL2Action F R hNull hc hk

/-- The actual scalar density with respect to speed, before the terminal
weight converting it to Lebesgue density. -/
def actualLifetimeRegularSpeedDensity (t : ℝ≥0) (x y : ℝ) : ℝ :=
  halfTimeRieszDensity ν (actualLifetimeRieszRow F R hNull hc hk (t/2)) x y

local notation "q" => actualLifetimeRegularSpeedDensity F R hNull hc hk

/-- The actual scalar killed transition at positive time has the speed density
used in the spectral expansion. -/
theorem actualLifetimeRegularSpeedDensity_properties {t : ℝ≥0} (ht : 0 < t) :
    (∀ x : I, Integrable (q t x.val) ν ∧
      F.kernel R (x,t) = (ν).withDensity (fun y => ENNReal.ofReal (q t x.val y))) ∧
    ∀ x y : I, 0 < q t x.val y.val :=
  actual_lifetime_halfTimeRieszDensity F R hNull hc hk ht _
    (actualLifetimeRieszRow_indicator F R hNull hc hk (div_pos ht (by norm_num)))

theorem actualLifetimeRegularSpeedDensity_eq_inner (t : ℝ≥0) (x y : I) :
    q t x.val y.val = (inner ℂ (Q (t/2) x) (Q (t/2) y)).re := by
  rw [actualLifetimeRegularSpeedDensity, halfTimeRieszDensity,
    actualLifetimeRieszRow_apply_inside F R hNull hc hk _ x,
    actualLifetimeRieszRow_apply_inside F R hNull hc hk _ y]

theorem actualLifetimeRegularDensity_eq_speed_mul (t : ℝ≥0) (x y : I) :
    actualLifetimeRegularDensity F R hNull hc hk t x.val y.val =
      scalarSpeedDensity a b c k y.val * q t x.val y.val := by
  rw [actualLifetimeRegularDensity, lifetimeHalfTimeLebesgueDensity,
    scalarSpeedWeight, indicator_of_mem y.property]
  rfl

theorem actualLifetimeRegularSpeedDensity_continuous (t : ℝ≥0) (ht : 0 < t) :
    Continuous (fun z : I × I => q t z.1.val z.2.val) := by
  have hQ := actualKernelL2Riesz_const_time_continuous F R hNull hc hk (t/2)
    (div_pos ht (by norm_num))
  exact ((Complex.continuous_re.comp ((hQ.comp continuous_fst).inner (hQ.comp continuous_snd)))).congr
    (fun z => (actualLifetimeRegularSpeedDensity_eq_inner F R hNull hc hk t z.1 z.2).symm)

/-- Positivity of the speed density upgrades the operator eigenrelation for
an L² representative to its exact evaluation at every interior point. -/
theorem actualKernelL2Riesz_inner_of_eigen {t : ℝ≥0} (ht : 0 < t) (x : I)
    (f : H) (φ : ℝ → ℝ) (hφ : ContinuousOn φ I)
    (hRep : (fun y => f y) =ᵐ[ν] fun y => (φ y : ℂ))
    (ρ : ℝ) (hEigen : S t f = (ρ : ℂ) • f) :
    inner ℂ (Q t x) f = ((ρ * φ x.val : ℝ) : ℂ) := by
  have hAC : volume.restrict I ≪ ν := volume_restrict_absolutelyContinuous_scalarSpeedMeasure R hc hk
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hA : (fun y => A t y f) =ᵐ[ν] fun y => ((ρ * φ y : ℝ) : ℂ) := by
    have h := actualKernelL2Action_ae F R hNull hc hk htR f
    change (fun y => A t y f) =ᵐ[ν] (S (t : ℝ).toNNReal f : ℝ → ℂ) at h
    rw [Real.toNNReal_coe, hEigen] at h
    filter_upwards [h,Lp.coeFn_smul (ρ : ℂ) f,hRep] with y hy hy' hRep'
    rw [hy,hy',Pi.smul_apply,smul_eq_mul,hRep',Complex.ofReal_mul]
  have he := Measure.eqOn_open_of_ae_eq (hA.filter_mono hAC.ae_le) R.isOpen
    (actualKernelL2Action_continuousOn F R hNull hc hk htR f)
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hφ)) x.property
  have hL : A t x.val f = inner ℂ (Q t x) f := by
    rw [actualKernelL2Action, dite_eq_left x.property, Real.toNNReal_coe]
  exact hL.symm.trans he

/-- The exact pointwise spectral series of the actual speed density.
Completeness and orthonormality are carried by the Hilbert basis. Its
real continuous representatives satisfy the positive-time operator
identities supplied in `hEigen`. -/
theorem actualLifetimeRegularSpeedDensity_spectral_hasSum
    (e : HilbertBasis ℕ ℂ H) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) I)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t → S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j)
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    HasSum (fun j => Real.exp (-lam j*(t : ℝ)) * φ j x.val * φ j y.val) (q t x.val y.val) := by
  rw [actualLifetimeRegularSpeedDensity_eq_inner F R hNull hc hk t x y]
  exact hasSum_halfTimeRiesz_spectral Q e (fun j z => φ j z.val) lam
    (fun j r hr z => actualKernelL2Riesz_inner_of_eigen F R hNull hc hk hr z
      (e j) (φ j) (hφ j) (hRep j) _ (hEigen j r hr)) ht x y

/-- Partial sums in spectral order converge to the actual row at each pair. -/
theorem actualLifetimeRegularSpeedDensity_spectral_tendsto
    (e : HilbertBasis ℕ ℂ H) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) I)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t → S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j)
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, Real.exp (-lam j*(t : ℝ)) * φ j x.val * φ j y.val)
      atTop (𝓝 (q t x.val y.val)) :=
  (actualLifetimeRegularSpeedDensity_spectral_hasSum F R hNull hc hk e φ lam hφ hRep hEigen ht x y).tendsto_sum_nat

/-- The spectral series converges uniformly on each compact interior square.
Dini's theorem controls the diagonal tails, which bound the absolute error
at a pair of different points. -/
theorem actualLifetimeRegularSpeedDensity_spectral_tendstoUniformlyOn
    (e : HilbertBasis ℕ ℂ H) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) I)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t → S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j)
    {t : ℝ≥0} (ht : 0 < t) {K : Set I} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (N : ℕ) (z : I × I) => ∑ j ∈ Finset.range N, Real.exp (-lam j*(t : ℝ)) *
        φ j z.1.val * φ j z.2.val)
      (fun z : I × I => q t z.1.val z.2.val) atTop (K ×ˢ K) := by
  have hDiag : Continuous (fun x : I => q t x.val x.val) :=
    (actualLifetimeRegularSpeedDensity_continuous F R hNull hc hk t ht).comp
      (continuous_id.prodMk continuous_id)
  exact tendstoUniformlyOn_of_spectralGramSeries
    (fun j => Real.exp (-lam j*(t : ℝ))) (fun _ => (Real.exp_pos _).le)
    (fun (j : ℕ) (z : I) => φ j z.val) (fun j => (hφ j).domRestrict)
    (fun x y => q t x.val y.val) hDiag
    (actualLifetimeRegularSpeedDensity_spectral_tendsto F R hNull hc hk e φ lam hφ hRep hEigen ht) hK

end InterlacingDiffusions.Stochastic.ScalarStartLaw
