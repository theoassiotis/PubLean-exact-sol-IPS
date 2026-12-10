module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSiegmundCDFJets
public import InterlacingDiffusions.Analysis.ScalarScaleDerivativePDE
public import InterlacingDiffusions.Analysis.DiffusionBlockTerminalProjection

/-! Terminal primitives for the genuine two-wall transition rows.
The mixed derivative identifies the primal flux with the normalized
derivative of the killed dual in its starting variable. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "K" => F.ambientReflectedTimeKernel hlu hNull Lb hb
local notation "p" => F.reflectedLebesgueDensity hlu hNull Lb hb R
local notation "Q" => F.reflectedClosedRealCDF hlu

theorem reflectedLebesgueDensity_continuousOn_terminal {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    ContinuousOn (p t x) I := by
  let e (y : ℝ) : ℝ × ℝ × ℝ := (t,x,y)
  have he : Continuous e := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have h := (F.reflectedLebesgueDensity_continuousOn_positive hlu hNull Lb hb R).comp
    he.continuousOn (fun y hy => ⟨NNReal.coe_pos.mpr ht, mem_univ x, hy⟩)
  simpa only [e,Function.comp_def,Real.toNNReal_coe] using h

include R in
/-- In the interior, differences of the full terminal CDF are integrals
of the actual Lebesgue transition density. -/
theorem reflectedClosedRealCDF_sub_eq_intervalIntegral {t : ℝ≥0} (ht : 0 < t)
    (x : ℝ) {r s : ℝ} (hr : r ∈ I) (hs : s ∈ I) (hrs : r ≤ s) :
    Q t x s - Q t x r = ∫ z in r..s, p t x z := by
  have he (y : ℝ) : Q t x y = (K t x).real (Iic y) :=
    F.reflectedRealCDF_eq_timeLaw hlu t (projIcc l u hlu.le x) y
  have hI : Icc r s ⊆ I := by
    simpa only [uIcc_of_le hrs] using ordConnected_Ioo.uIcc_subset hr hs
  have hInt : IntegrableOn (p t x) (Ioc r s) :=
    (((F.reflectedLebesgueDensity_continuousOn_terminal hlu hNull Lb hb R ht x).mono hI).integrableOn_compact
      (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hDiff : Iic s \ Iic r = Ioc r s := by
    rw [sdiff_eq,compl_Iic,inter_comm,Ioi_inter_Iic]
  rw [he, he, ← measureReal_sdiff (Iic_subset_Iic.mpr hrs) measurableSet_Iic, hDiff,
    F.ambientReflectedTimeKernel_eq_reflectedLebesgueDensity hlu hNull Lb hb R ht x,
    measureReal_def, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans hI), intervalIntegral.integral_of_le hrs]
  exact (integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ hy =>
      F.reflectedLebesgueDensity_nonneg hlu hNull Lb hb R ht x (hI (Ioc_subset_Icc_self hy)))
    hInt.aestronglyMeasurable).symm

include R in
/-- The terminal derivative of the full reflected CDF is the genuine
interior density, including either physical reflecting start. -/
theorem reflectedClosedRealCDF_terminal_hasDerivAt {t : ℝ≥0} (ht : 0 < t)
    (x : ℝ) (y : I) :
    HasDerivAt (Q t x) (p t x y.val) y.val := by
  have hCont := F.reflectedLebesgueDensity_continuousOn_terminal hlu hNull Lb hb R ht x
  have hD := (intervalIntegral.integral_hasDerivAt_right
    (IntervalIntegrable.refl (f := p t x) (a := y.val))
    (hCont.stronglyMeasurableAtFilter isOpen_Ioo y.val y.property)
    (hCont.continuousAt (isOpen_Ioo.mem_nhds y.property))).const_add (Q t x y.val)
  apply hD.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds y.property] with z hz
  change Q t x z = Q t x y.val + ∫ r in y.val..z, p t x r
  rcases le_total y.val z with h | h
  · linarith only [F.reflectedClosedRealCDF_sub_eq_intervalIntegral hlu hNull Lb hb R ht x y.property hz h]
  · rw [intervalIntegral.integral_symm z y.val]
    linarith only [F.reflectedClosedRealCDF_sub_eq_intervalIntegral hlu hNull Lb hb R ht x hz y.property h]

variable {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) {k : ℝ} (hk : 0 < k)

local notation "Rd" => (dualInteriorRegular (E := E))
local notation "pd" => actualLifetimeRegularDensity G Rd hNull hc hk

include R in
/-- The genuine mixed FTC identifies the starting derivative of the
actual primal density with the opposite derivative of the killed dual. -/
theorem reflectedLebesgueDensity_start_hasDerivAt {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    HasDerivAt (fun z => p t z y.val)
      (-deriv (fun z => pd t z x.val) y.val) x.val := by
  have hStart (r : ℝ) (hr : r ∈ I) (s : ℝ) (hs : s ∈ I) :
      HasDerivAt (fun z => Q t z s) (-pd t s r) r :=
    F.reflectedClosedRealCDF_start_hasDerivAt hlu G hNull hc hk ht ⟨r,hr⟩ ⟨s,hs⟩
  have hTerminal (r : ℝ) (_ : r ∈ I) (s : ℝ) (hs : s ∈ I) :
      HasDerivAt (Q t r) (p t r s) s :=
    F.reflectedClosedRealCDF_terminal_hasDerivAt hlu hNull Lb hb R ht r ⟨s,hs⟩
  have hDer (r : ℝ) (hr : r ∈ I) (s : ℝ) (hs : s ∈ I) :
      HasDerivAt (fun z => -pd t z r) (-deriv (fun z => pd t z r) s) s :=
    (actualLifetimeRegularDensity_differentiableAt_start G Rd hNull hc hk ht hs ⟨r,hr⟩).hasDerivAt.neg
  have hCont : ContinuousOn (fun w : ℝ × ℝ => -pd t w.2 w.1) (I ×ˢ I) :=
    ((actualLifetimeRegularDensity_continuousOn_pair G Rd hNull hc hk ht).neg).comp
      continuous_swap.continuousOn (fun _ hw => ⟨hw.2,hw.1⟩)
  have hDerC : ContinuousOn (fun w : ℝ × ℝ => -deriv (fun z => pd t z w.1) w.2) (I ×ˢ I) :=
    ((actualLifetimeRegularDensity_start_deriv_continuousOn_pair G Rd hNull hc hk ht).neg).comp
      continuous_swap.continuousOn (fun _ hw => ⟨hw.2,hw.1⟩)
  exact Analysis.hasDerivAt_time_of_space_derivative isOpen_Ioo ordConnected_Ioo isOpen_Ioo
    hStart hTerminal hDer hCont hDerC x.property y.property

include R G hc hk in
theorem reflectedLebesgueDensity_start_deriv_continuousOn_pair {t : ℝ≥0} (ht : 0 < t) :
    ContinuousOn (fun w : ℝ × ℝ => deriv (fun z => p t z w.2) w.1) (I ×ˢ I) := by
  refine (((actualLifetimeRegularDensity_start_deriv_continuousOn_pair G Rd hNull hc hk ht).neg).comp
    continuous_swap.continuousOn (fun _ hw => ⟨hw.2,hw.1⟩)).congr ?_
  intro w hw
  exact (F.reflectedLebesgueDensity_start_hasDerivAt hlu hNull Lb hb R G hc hk ht
    ⟨w.1,hw.1⟩ ⟨w.2,hw.2⟩).deriv

/-- The lower-left block entry equals the normalized killed-dual start
derivative at each strict interior pair. -/
theorem twoRegular_diffusionTerminalC_eq_dual_deriv {t : ℝ≥0} (ht : 0 < t)
    (mhat : ℝ → ℝ) (x y : I) :
    diffusionTerminalC (p t) mhat x.val y.val =
      (deriv (fun z => pd t z x.val) y.val) / mhat x.val := by
  rw [diffusionTerminalC,
    (F.reflectedLebesgueDensity_start_hasDerivAt hlu hNull Lb hb R G hc hk ht x y).deriv]
  ring

theorem twoRegular_diffusionTerminalPrimitive_eq_dual_density {t : ℝ≥0} (ht : 0 < t)
    (mhat : ℝ → ℝ) (x y : I) :
    diffusionTerminalPrimitive (Q t) mhat x.val y.val = pd t y.val x.val / mhat x.val := by
  rw [diffusionTerminalPrimitive,
    (F.reflectedClosedRealCDF_start_hasDerivAt hlu G hNull hc hk ht x y).deriv]
  ring

include G hc hk in
theorem twoRegular_diffusionTerminalPrimitive_hasDerivAt {t : ℝ≥0} (ht : 0 < t)
    (mhat : ℝ → ℝ) (x y : I) :
    HasDerivAt (diffusionTerminalPrimitive (Q t) mhat x.val)
      (diffusionTerminalC (p t) mhat x.val y.val) y.val := by
  rw [F.twoRegular_diffusionTerminalC_eq_dual_deriv hlu hNull Lb hb R G hc hk ht]
  exact ((actualLifetimeRegularDensity_differentiableAt_start G Rd hNull hc hk
    ht y.property x).hasDerivAt.div_const (mhat x.val)).congr_of_eventuallyEq
    (by filter_upwards [isOpen_Ioo.mem_nhds y.property] with z hz using
      F.twoRegular_diffusionTerminalPrimitive_eq_dual_density hlu hNull G hc hk ht mhat x ⟨z,hz⟩)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
