module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularAbsorbedKilledLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.AbsorbedTailDerivative
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerFiniteScaleDensityTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedDensityRows
public import InterlacingDiffusions.Analysis.OneWallRegularC12Closure

/-! First backward spatial jets of the actual two-wall primal cumulative. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u)

/-- The physical B primitive at every start in the closed interval,
extended constantly past the two endpoints. -/
def reflectedClosedRealCDF (t : ℝ≥0) (x y : ℝ) : ℝ :=
  F.reflectedRealCDF t (projIcc l u hlu.le x) y

theorem reflectedClosedRealCDF_eq_of_mem (t : ℝ≥0) {x : ℝ} (hx : x ∈ Icc l u) (y : ℝ) :
    F.reflectedClosedRealCDF hlu t x y = F.reflectedRealCDF t ⟨x,hx⟩ y := by
  rw [reflectedClosedRealCDF,projIcc_of_mem hlu.le hx]

variable {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)

local notation "R" => (dualInteriorRegular (E := E))

/-- On the strict interior the reflected B primitive is the full, rather
than killed, dual upper tail. -/
theorem reflectedClosedRealCDF_eq_lifetimeAbsorbedTail (t : ℝ≥0) (x y : Ioo l u) :
    F.reflectedClosedRealCDF hlu t x.val y.val =
      ((G.interior y).absorbedLaw t).real (Ici (x.val : EReal)) := by
  rw [F.reflectedClosedRealCDF_eq_of_mem hlu t (Ioo_subset_Icc_self x.property)]
  change (P.map ((F.reflected _).path t)).real (Iic y.val) = _
  rw [F.cdf x y t,← F.map_absorbedPhysicalLaw_eq_lifetimeAbsorbedLaw G y t]
  let μ := F.absorbedPhysicalLaw t y
  change μ.real (Ici x.val) = (μ.map Real.toEReal).real (Ici (x.val : EReal))
  have hPre : Real.toEReal ⁻¹' Ici (x.val : EReal) = Ici x.val := by
    ext z
    exact EReal.coe_le_coe_iff
  rw [Measure.real_def,Measure.real_def,Measure.map_apply continuous_coe_real_ereal.measurable
    measurableSet_Ici,hPre]

variable (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ Ioo l u) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity G R hNull hc hk

include hNull hc hk in
/-- The actual B start derivative is minus the actual dual killed
Lebesgue density, evaluated at the original primal start. -/
theorem reflectedClosedRealCDF_start_hasDerivAt {t : ℝ≥0} (ht : 0 < t) (x y : Ioo l u) :
    HasDerivAt (fun z => F.reflectedClosedRealCDF hlu t z y.val) (-p t y.val x.val) x.val := by
  have hDensity := actualLifetimeRegularDensity_properties G R hNull hc hk ht
  exact G.hasDerivAt_of_eqOn_absorbedLaw_Ici R (fun N _ hN => hNull N hN) y ht _
    (hDensity.1 y).2 (actualLifetimeRegularDensity_continuousOn_terminal G R hNull hc hk ht y)
    (fun z _ => hDensity.2.1 y z)
    (fun z hz => F.reflectedClosedRealCDF_eq_lifetimeAbsorbedTail hlu G t ⟨z,hz⟩ y) x.property

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
