module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualCDFDerivative
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerFiniteScaleDensityTraces
public import InterlacingDiffusions.Analysis.ScalarRegularEndpointScale
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PhysicalWallGeometry
import Mathlib.Tactic

/-! The existing one-wall physical Siegmund comparison and the actual
continued primal interior density identify its literal C row with the
normalized killed dual flux. Full endpoint atoms remain in the CDF. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem real_toEReal_image_Ioc (a b : ℝ) :
    Real.toEReal '' Ioc a b = Ioc (a : EReal) (b : EReal) := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨EReal.coe_lt_coe hy.1,EReal.coe_le_coe hy.2⟩
  · intro hz
    have hc : (z.toReal : EReal) = z := EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top b) hz.2)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot a) hz.1.le)
    refine ⟨z.toReal,⟨?_,?_⟩,hc⟩
    · apply EReal.coe_lt_coe_iff.mp
      rw [hc]
      exact hz.1
    · apply EReal.coe_le_coe_iff.mp
      rw [hc]
      exact hz.2

private theorem hasDerivAt_erealCDF_of_interior_law
    {I : Set ℝ} (hI : IsOpen I) (hOrd : OrdConnected I)
    (μ : Measure EReal) [IsFiniteMeasure μ] (ν : Measure ℝ) (p : ℝ → ℝ)
    (hLaw : ∀ A ⊆ I, MeasurableSet A → μ (Real.toEReal '' A) = ν A)
    (hDen : ν = volume.withDensity (fun z => ENNReal.ofReal (p z)))
    (hC : ContinuousOn p I) (hNonneg : ∀ z ∈ I, 0 ≤ p z) {y : ℝ} (hy : y ∈ I) :
    HasDerivAt (fun z : ℝ => μ.real (Iic (z : EReal))) (p y) y := by
  obtain ⟨l,u,hly,hyu,hJ⟩ := scalar_open_interval_margin hI hy
  have hlI := hJ (left_mem_Icc.mpr (hly.trans hyu).le)
  have hInt : IntervalIntegrable p volume l y :=
    (hC.mono (hOrd.uIcc_subset hlI hy)).intervalIntegrable
  have h := intervalIntegral.integral_hasDerivAt_right hInt
    (ContinuousOn.stronglyMeasurableAtFilter hI hC y hy)
    (hC.continuousAt (hI.mem_nhds hy))
  apply (h.const_add (μ.real (Iic (l : EReal)))).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hly hyu] with z hz
  have hzI : z ∈ I := hJ (Ioo_subset_Icc_self hz)
  have hSub : Ioc l z ⊆ I := Ioc_subset_Icc_self.trans (hOrd.out hlI hzI)
  have hMeas : MeasurableSet (Ioc l z) := measurableSet_Ioc
  have hInt' : IntegrableOn p (Ioc l z) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1.le).mp
      (hC.mono (hOrd.uIcc_subset hlI hzI)).intervalIntegrable
  have hPos : ∀ᵐ v ∂volume.restrict (Ioc l z), 0 ≤ p v := by
    filter_upwards [ae_restrict_mem hMeas] with v hv using hNonneg v (hSub hv)
  have hν : ν.real (Ioc l z) = ∫ v in l..z, p v := by
    rw [measureReal_def,hDen,withDensity_apply _ hMeas,
      ← ofReal_integral_eq_lintegral_ofReal hInt' hPos,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hPos),intervalIntegral.integral_of_le hz.1.le]
  have hS : Iic (z : EReal) \ Iic (l : EReal) = Ioc (l : EReal) (z : EReal) := by
    ext r
    change (r ≤ (z : EReal) ∧ ¬ r ≤ (l : EReal)) ↔ (l : EReal) < r ∧ r ≤ (z : EReal)
    rw [not_le,and_comm]
  have hInc := measureReal_sdiff (μ := μ) (Iic_subset_Iic.mpr (EReal.coe_le_coe hz.1.le))
    measurableSet_Iic (measure_ne_top μ _)
  rw [hS,← real_toEReal_image_Ioc,measureReal_def,hLaw _ hSub hMeas,
    ← measureReal_def,hν] at hInc
  linarith only [hInc]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall} {E : ScalarInteriorExhaustion I c}
  (X : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

namespace OneWallLifetimeKernelFamily

set_option quotPrecheck false

local notation "starts" => (insert wall I : Set ℝ)
local notation "embed" => (fun x : I => (⟨x.val,mem_insert_of_mem wall x.property⟩ : starts))

/-- A full physical one-wall law and its surviving real row agree on
every embedded interior measurable set. -/
theorem absorbedLaw_real_image_eq_law (x : starts) (t : ℝ≥0) {A : Set ℝ}
    (hAI : A ⊆ I) (hA : MeasurableSet A) :
    (X.actual x).absorbedLaw t (Real.toEReal '' A) = X.law x t A := by
  let F := X.actual x
  have hμ : Measurable (F.absorbedPath t) := F.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  have hAm : MeasurableSet (Real.toEReal '' A) := EReal.measurableEmbedding_coe.measurableSet_image.mpr hA
  rw [ScalarOneWallFamily.absorbedLaw,Measure.map_apply hμ hAm,X.law_apply x t hA]
  congr 1
  ext ω
  change F.absorbedPath t ω ∈ Real.toEReal '' A ↔ F.path t ω ∈ A ∧ (t : WithTop ℝ≥0) < F.lifetime ω
  by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
  · rw [ScalarOneWallFamily.absorbedPath,ite_eq_left ht,and_iff_left ht]
    exact EReal.coe_injective.mem_set_image
  · rw [ScalarOneWallFamily.absorbedPath,ite_eq_right ht]
    constructor
    · rintro ⟨z,hz,he⟩
      exact ((X.startingExhaustion x).coe_ne_oppositeEndpoint_of_mem
        (mem_insert_of_mem wall (hAI hz)) he).elim
    · exact fun h => (ht h.2).elim

theorem hasDerivAt_absorbedRealCDF_terminal_of_continued_density (R : ScalarDiffusionRegularOn a b I)
    (x : I) (t : ℝ≥0) (p : ℝ → ℝ)
    (hDen : X.law (embed x) t = volume.withDensity (fun z => ENNReal.ofReal (p z)))
    (hC : ContinuousOn p I) (hn : ∀ z ∈ I, 0 ≤ p z) (y : I) :
    HasDerivAt (X.absorbedRealCDF t x.val) (p y.val) y.val := by
  let μ := (X.actual (embed x)).absorbedLaw t
  have hμ : Measurable ((X.actual (embed x)).absorbedPath t) :=
    (X.actual (embed x)).absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hμ.aemeasurable).mpr inferInstance
  have h := hasDerivAt_erealCDF_of_interior_law R.isOpen R.ordConnected μ (X.law (embed x) t) p
    (fun A hAI hA => X.absorbedLaw_real_image_eq_law (embed x) t hAI hA) hDen hC hn y.property
  have hEq : X.absorbedRealCDF t x.val = fun z : ℝ => μ.real (Iic (z : EReal)) := by
    funext z
    exact X.absorbedRealCDF_apply (mem_insert_of_mem wall x.property) t z
  rw [hEq]
  exact h

local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k

include D L hb hρ hNoise in
/-- The interior literal C for the genuine continued primal density,
including a regular reflecting physical endpoint, is the derivative of
the actual speed-normalized killed dual row. -/
theorem hasDerivAt_normalizedDualDensity_C_of_regularReflecting
    (q₀ : I)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
        else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤ else scalarFellerLowerN a b I c k q₀.val = ⊤))
    {t : ℝ≥0} (ht : 0 < t) (p : ℝ → ℝ → ℝ)
    (hDen : ∀ x : I, X.law (embed x) t = volume.withDensity (fun z => ENNReal.ofReal (p x.val z)))
    (hP : ContinuousOn (Function.uncurry p) (I ×ˢ I))
    (hn : ∀ x ∈ I, ∀ z ∈ I, 0 ≤ p x z)
    (hd : ∀ x ∈ I, ∀ z ∈ I, DifferentiableAt ℝ (fun v => p v z) x)
    (hD : ContinuousOn (fun xz : ℝ × ℝ => deriv (fun v => p v xz.2) xz.1) (I ×ˢ I))
    (y z : I) :
    HasDerivAt (fun u => phat t y.val u / mhat u)
      (diffusionTerminalC p mhat y.val z.val) z.val := by
  have hTerminal (u : ℝ) (hu : u ∈ I) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (X.absorbedRealCDF t x) (p x u) u := by
    have hp : ContinuousOn (p x) I :=
      hP.comp (continuous_const.prodMk continuous_id).continuousOn (fun r hr => ⟨hx,hr⟩)
    exact X.hasDerivAt_absorbedRealCDF_terminal_of_continued_density R ⟨x,hx⟩ t (p x)
      (hDen ⟨x,hx⟩) hp (hn x hx) ⟨u,hu⟩
  have hStart (u : ℝ) (hu : u ∈ I) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (fun v => X.absorbedRealCDF t v u) (-phat t u x) x := by
    exact X.absorbedRealCDF_start_deriv G hNull R D L hb hρ hNoise hc hk
      q₀.property hEnd ht ⟨x,hx⟩ ⟨u,hu⟩
  exact hasDerivAt_normalized_dual_C_of_cumulative R.isOpen R.ordConnected R.isOpen
    (X.absorbedRealCDF t) p (phat t) (fun x z => deriv (fun v => p v z) x) mhat
    hTerminal hStart (fun u hu x hx => (hd x hx u hu).hasDerivAt)
    hP hD z.property y.property (scalarScaleDensity_pos a b c hk y.val).ne'
    (fun u _ => (scalarScaleDensity_pos a b c hk u).ne')
    (fun u hu => actual_dual_density_source_speed_symmetry G R hNull hc hk ht ⟨u,hu⟩ y)

include W R D hc hk in
/-- The active regular wall has finite N at each interior anchor,
directly from the compact scale and speed extension. -/
theorem scalarFellerN_lt_top_at_regularWall (q : I) :
    if isLower then scalarFellerLowerN a b I c k q.val < ⊤
    else scalarFellerUpperN a b I c k q.val < ⊤ := by
  obtain ⟨i,hi⟩ := W.covers c hc
  obtain ⟨j,hj⟩ := W.covers q.val q.property
  let n := max i j
  have hi' := W.ordered i n (le_max_left i j)
  have hj' := W.ordered j n (le_max_right i j)
  have hc' := W.strict_side_of_mem R.ordConnected D.endpoint_outside hc
  cases isLower
  · have hcJ : c ∈ Icc (W.cutoff n) wall := ⟨(hi'.trans_lt hi).le,hc'.le⟩
    have hdom : Icc (W.cutoff n) wall \ {wall} ⊆ I := W.chart_subset n
    let J := I ∩ Ici q.val
    have hJ : MeasurableSet J := R.isOpen.measurableSet.inter measurableSet_Ici
    have hSub : J ⊆ Icc (W.cutoff n) wall := fun y hy =>
      ⟨(hj'.trans_lt hj).le.trans hy.2,(W.strict_side_of_mem R.ordConnected D.endpoint_outside hy.1).le⟩
    have hFin := (ScalarRegularEndpointLimits.feller_integrals_finite_compact (x := q.val) R false D hdom
      (W.wall_gap n).le hcJ hk hJ hSub).1
    simpa only [Bool.false_eq_true,ite_false,scalarFellerUpperN,J,mul_comm] using hFin
  · have hcJ : c ∈ Icc wall (W.cutoff n) := ⟨hc'.le,(hi.trans_le hi').le⟩
    have hdom : Icc wall (W.cutoff n) \ {wall} ⊆ I := W.chart_subset n
    let J := I ∩ Iic q.val
    have hJ : MeasurableSet J := R.isOpen.measurableSet.inter measurableSet_Iic
    have hSub : J ⊆ Icc wall (W.cutoff n) := fun y hy =>
      ⟨(W.strict_side_of_mem R.ordConnected D.endpoint_outside hy.1).le,hy.2.trans (hj.trans_le hj').le⟩
    have hFin := (ScalarRegularEndpointLimits.feller_integrals_finite_compact (x := q.val) R true D hdom
      (W.wall_gap n).le hcJ hk hJ hSub).1
    simpa only [ite_true,scalarFellerLowerN,scalarFellerN,J] using hFin

include D L hb hρ hNoise in
/-- For the one-wall regular primal realization, both literal killed
dual rows vanish as their start approaches the reflecting primal wall.
The scalar input is the continued primal interior density and its jets. -/
theorem eventually_actualBlockCD_abs_lt_compact_at_regularReflectingWall
    (q₀ : I)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
        else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤ else scalarFellerLowerN a b I c k q₀.val = ⊤))
    (p : ℝ≥0 → ℝ → ℝ → ℝ)
    (hDen : ∀ t : ℝ≥0, 0 < t → ∀ x : I,
      X.law (embed x) t = volume.withDensity (fun z => ENNReal.ofReal (p t x.val z)))
    (hP : ∀ t : ℝ≥0, 0 < t → ContinuousOn (Function.uncurry (p t)) (I ×ˢ I))
    (hn : ∀ t : ℝ≥0, 0 < t → ∀ x ∈ I, ∀ z ∈ I, 0 ≤ p t x z)
    (hd : ∀ t : ℝ≥0, 0 < t → ∀ x ∈ I, ∀ z ∈ I, DifferentiableAt ℝ (fun v => p t v z) x)
    (hD : ∀ t : ℝ≥0, 0 < t →
      ContinuousOn (fun xz : ℝ × ℝ => deriv (fun v => p t v xz.2) xz.1) (I ×ˢ I))
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : I in scalarEndpointStartFilter I (wall : EReal),
      ∀ t : ℝ≥0, 0 < t → t ≤ T →
        (∀ z ∈ KX, |diffusionTerminalC (p t) mhat y.val z| < ε) ∧
        (∀ z ∈ KY, |phat t y.val z| < ε) := by
  have hFlux (t : ℝ≥0) (ht : 0 < t) (y z : I) :
      HasDerivAt (fun u => phat t y.val u / mhat u)
        (diffusionTerminalC (p t) mhat y.val z.val) z.val :=
    X.hasDerivAt_normalizedDualDensity_C_of_regularReflecting G R D hNull hc hk L hb hρ hNoise
      q₀ hEnd ht (p t) (hDen t ht) (hP t ht) (hn t ht) (hd t ht) (hD t ht) y z
  have hN := scalarFellerN_lt_top_at_regularWall (W := W) R D hc hk q₀
  have hWall := W.physicalWall_eq_scalarAbsorbingEndpoint R.ordConnected D.endpoint_outside
  cases isLower
  · change (wall : EReal) = scalarAbsorbingUpper I at hWall
    rw [hWall]
    exact G.eventually_actualBlockCD_abs_lt_compact_physUpper_of_primalN_lt_top
      R hNull hc hk hKX hKXI hKY hKYI q₀ hN p hFlux T hε
  · change (wall : EReal) = scalarAbsorbingLower I at hWall
    rw [hWall]
    exact G.eventually_actualBlockCD_abs_lt_compact_physLower_of_primalN_lt_top
      R hNull hc hk hKX hKXI hKY hKYI q₀ hN p hFlux T hε

end OneWallLifetimeKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
