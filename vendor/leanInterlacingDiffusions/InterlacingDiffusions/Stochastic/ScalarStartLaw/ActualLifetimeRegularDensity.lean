module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRieszDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelRiesz
import Mathlib.Tactic

/-! Receiving adapter for the concrete killed scalar Riesz representatives. -/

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

/-- The concrete Riesz row on the real line, set to zero off the source
interval. -/
def actualLifetimeRieszRow (t : ℝ≥0) (x : ℝ) : Lp ℂ 2 ν := by
  classical
  exact if hx : x ∈ I then actualKernelL2Riesz F R hNull hc hk t ⟨x,hx⟩ else 0

theorem actualLifetimeRieszRow_apply_inside (t : ℝ≥0) (x : I) :
    actualLifetimeRieszRow F R hNull hc hk t x.val =
      actualKernelL2Riesz F R hNull hc hk t x := by
  rw [actualLifetimeRieszRow, dite_eq_left x.property]

theorem actualLifetimeRieszRow_indicator {t : ℝ≥0} (ht : 0 < t) (x : ℝ) (hx : x ∈ I)
    (A : Set ℝ) (hA : MeasurableSet A) (hνA : ν A ≠ ∞) :
    inner ℂ (actualLifetimeRieszRow F R hNull hc hk t x) (indicatorConstLp 2 hA hνA (1 : ℂ)) =
      ((F.realTimeKernel R t x).real A : ℂ) := by
  let X : I := ⟨x,hx⟩
  have hRow := actualLifetimeRieszRow_apply_inside F R hNull hc hk t X
  change inner ℂ (actualLifetimeRieszRow F R hNull hc hk t X.val) (indicatorConstLp 2 hA hνA (1 : ℂ)) =
    ((F.realTimeKernel R t X.val).real A : ℂ)
  rw [hRow, actualKernelL2Riesz_inner F R hNull hc hk X ht]
  rw [actualKernelL2Evaluation_apply_of_ae_eq F R hNull hc hk X ht
    (indicatorConstLp 2 hA hνA (1 : ℂ)) (A.indicator (fun _ => (1 : ℂ))) indicatorConstLp_coeFn]
  rw [integral_indicator hA, setIntegral_const, Complex.real_smul, mul_one]

theorem actualLifetimeRieszRow_jointlyContinuous :
    Continuous (fun p : {t : ℝ≥0 // 0 < t} × I =>
      actualLifetimeRieszRow F R hNull hc hk p.1.val p.2.val) := by
  let T := {t : ℝ≥0 // 0 < t}
  let e (p : T × I) : ℝ × I := ((p.1.val : ℝ), p.2)
  have he : Continuous e :=
    (NNReal.continuous_coe.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have h₀ : 0 < (e p).1 := NNReal.coe_pos.mpr p.1.property
  have h := (actualKernelL2Riesz_continuousAt F R hNull hc hk (z := e p) h₀).tendsto.comp
    (he.continuousAt (x := p)).tendsto
  change Tendsto (fun z : T × I => actualKernelL2Riesz F R hNull hc hk
    (z.1.val : ℝ).toNNReal z.2) (𝓝 p)
    (𝓝 (actualKernelL2Riesz F R hNull hc hk (p.1.val : ℝ).toNNReal p.2)) at h
  simpa only [ContinuousAt, Real.toNNReal_coe, actualLifetimeRieszRow_apply_inside] using h

/-- The canonical positive-time Lebesgue density of the actual killed
scalar diffusion. -/
def actualLifetimeRegularDensity (t : ℝ≥0) (x y : ℝ) : ℝ :=
  lifetimeHalfTimeLebesgueDensity (actualLifetimeRieszRow F R hNull hc hk (t/2)) x y

theorem actualLifetimeRegularDensity_properties {t : ℝ≥0} (ht : 0 < t) :
    let p := actualLifetimeRegularDensity F R hNull hc hk t
    (∀ x : I, Integrable (p x.val) volume ∧
      F.kernel R (x,t) = volume.withDensity (fun y => ENNReal.ofReal (p x.val y))) ∧
    (∀ (x : I) (y : ℝ), 0 ≤ p x.val y) ∧
    (∀ x y : I, 0 < p x.val y.val) ∧
    ∀ x y : I, scalarSpeedDensity a b c k x.val * p x.val y.val =
      scalarSpeedDensity a b c k y.val * p y.val x.val :=
  actual_lifetime_halfTimeLebesgueDensity F R hNull hc hk ht _
    (actualLifetimeRieszRow_indicator F R hNull hc hk (div_pos ht (by norm_num)))

theorem actualLifetimeRegularDensity_continuous :
    Continuous (fun p : (I × {t : ℝ≥0 // 0 < t}) × I =>
      actualLifetimeRegularDensity F R hNull hc hk p.1.2.val p.1.1.val p.2.val) :=
  lifetimeHalfTimeLebesgueDensity_continuous R hc hk _
    (actualLifetimeRieszRow_jointlyContinuous F R hNull hc hk)

theorem actualLifetimeRegularDensity_measurable :
    Measurable (fun p : (I × {t : ℝ≥0 // 0 < t}) × ℝ =>
      actualLifetimeRegularDensity F R hNull hc hk p.1.2.val p.1.1.val p.2) :=
  lifetimeHalfTimeLebesgueDensity_measurable R hc hk _
    (actualLifetimeRieszRow_jointlyContinuous F R hNull hc hk)

theorem actualLifetimeRegularDensity_eq_anchor {r : ℝ≥0} (hr : 0 < r)
    {t : ℝ≥0} (hrt : r ≤ t/2) (x y : I) :
    actualLifetimeRegularDensity F R hNull hc hk t x.val y.val =
      scalarSpeedDensity a b c k y.val *
        (inner ℂ (actualKernelL2Riesz F R hNull hc hk r x)
          (actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk (t-2*r)
            (actualKernelL2Riesz F R hNull hc hk r y))).re := by
  rw [actualLifetimeRegularDensity, lifetimeHalfTimeLebesgueDensity_eq_anchor
    F R (fun N _ hN => hNull N hN) hc hk _ (fun h => actualLifetimeRieszRow_indicator
      F R hNull hc hk h) hr hrt x y]
  rw [actualLifetimeRieszRow_apply_inside, actualLifetimeRieszRow_apply_inside]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
