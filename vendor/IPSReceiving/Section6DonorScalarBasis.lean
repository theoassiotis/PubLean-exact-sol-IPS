import Section6DonorDual
import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryExhaustion
import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedDensityRows
import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomRankOneKernel

/-! Exact scalar transition transport between the independent Gibbs array
basis and the analytic scalar basis when the spatial exhaustion is shared. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ScalarWeakLaw
open scoped NNReal ENNReal ProbabilityTheory

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ}
  {hB : IsBrownianReal B P} {hB' : IsBrownianReal B' Q}
  {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'}
  {hBa : StronglyAdapted ℱ B} {hBa' : StronglyAdapted ℱ' B'}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {hind' : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B' t ω - B' s ω) inferInstance) (ℱ' s) Q}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a b E hB' ℱ' hBa' hind')
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ A : Set Ω, P A = 0 → MeasurableSet[ℱ 0] A)
  (hNull' : ∀ A : Set Ω', Q A = 0 → MeasurableSet[ℱ' 0] A)
  (hc : c ∈ I)

include hNull hNull' hc in
/-- The compact weak-law identity holds on each shared interval after
removing the artificial time cap. Its monotone exhaustion identifies
the actual scalar lifetime kernel across the two Brownian bases. -/
theorem section6ScalarKernel_eq_on_shared_exhaustion : F.kernel R = G.kernel R := by
  obtain ⟨U⟩ := exists_uncappedSpatialStages_of_regular hB ℱ hBa hind
    (fun A _ hA => hNull A hA) R hc E
  obtain ⟨V⟩ := exists_uncappedSpatialStages_of_regular hB' ℱ' hBa' hind'
    (fun A _ hA => hNull' A hA) R hc E
  have hStage (n : ℕ) (q : ℝ × ℝ≥0) : U.kernel R n q = V.kernel R n q := by
    by_cases hq : q.1 ∈ Ioo (E.lower n) (E.upper n)
    · obtain ⟨k, hk⟩ := scalarInteriorHorizon_covers q.2
      obtain ⟨A, C, hAl, huC, hSeg⟩ := E.outer_margin R.isOpen R.ordConnected n
      rw [U.kernel_eq_stage_of_lt R n k q hq hk, V.kernel_eq_stage_of_lt R n k q hq hk,
        CompactScalarKernelFamily.kernel_apply, CompactScalarKernelFamily.kernel_apply]
      let x : Ioo (E.lower n) (E.upper n) := ⟨q.1, hq⟩
      exact regular_bounded_stopped_killedLaw_eq hB hB' ℱ ℱ' hBa hBa' hind hind'
        (fun A _ hA => hNull A hA) (fun A _ hA => hNull' A hA)
        R A (E.lower n) q.1 (E.upper n) C hAl hq.1 hq.2 huC hSeg
        (scalarInteriorHorizon k) (scalarInteriorHorizon_pos k)
        ((U n k).stopped x) ((V n k).stopped x) ((U n k).cap x) ((V n k).cap x)
        ((U n k).bounded x) ((V n k).bounded x) q.2
    · rw [U.kernel_eq_zero_of_notMem R n q hq, V.kernel_eq_zero_of_notMem R n q hq]
  have hReal (q : ℝ × ℝ≥0) : F.realStartKernel R q = G.realStartKernel R q := by
    ext A hA
    rw [F.realStartKernel_eq_iSup_uncapped R U q hA, G.realStartKernel_eq_iSup_uncapped R V q hA]
    simp_rw [hStage]
  ext q : 1
  have he := hReal (q.1.val, q.2)
  rw [F.realStartKernel_apply_of_mem R _ q.1.property, G.realStartKernel_apply_of_mem R _ q.1.property] at he
  exact he

variable {c' : ℝ} {E' : ScalarInteriorExhaustion I c'}
  (G' : LifetimeScalarKernelFamily a b E' hB' ℱ' hBa' hind')

include hNull hNull' hc in
/-- The conservative or killed scalar law is intrinsic to the same
coefficients and interval, with arbitrary exhaustion anchors and bases. -/
theorem section6ScalarKernel_eq_across_bases : F.kernel R = G'.kernel R := by
  obtain ⟨V⟩ := exists_lifetimeScalarKernelFamily_of_regular hB' ℱ' hBa' hind'
    (fun A _ hA => hNull' A hA) R hc E
  rw [section6ScalarKernel_eq_on_shared_exhaustion F V R hNull hNull' hc]
  ext q : 1
  exact V.kernel_eq_of_same_basis R q.1 q.2 (G'.interior q.1)

include hNull hNull' hc in
/-- The one-particle transitions on the interior subtype agree across the
two Brownian bases and exhaustion choices. -/
theorem section6ScalarInteriorTransition_eq_across_bases (t : ℝ≥0) :
    F.interiorTransition R t = G'.interiorTransition R t := by
  ext x : 1
  apply (MeasurableEmbedding.subtype_coe R.isOpen.measurableSet).map_injective
  rw [F.interiorTransition_map R x t, G'.interiorTransition_map R x t,
    section6ScalarKernel_eq_across_bases F R hNull hNull' hc G']

include hNull hNull' hc in
/-- The continuous Lebesgue densities agree pointwise on the physical
interior after identifying the scalar laws on the two bases. -/
theorem section6ScalarDensity_eq_across_bases
    (hc' : c' ∈ I) {k k' : ℝ} (hk : 0 < k) (hk' : 0 < k')
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    actualLifetimeRegularDensity F R hNull hc hk t x.val y.val =
      actualLifetimeRegularDensity G' R hNull' hc' hk' t x.val y.val := by
  let p := actualLifetimeRegularDensity F R hNull hc hk t x.val
  let q := actualLifetimeRegularDensity G' R hNull' hc' hk' t x.val
  have hp := actualLifetimeRegularDensity_properties F R hNull hc hk ht
  have hq := actualLifetimeRegularDensity_properties G' R hNull' hc' hk' ht
  have h : (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (p y)) =
      volume.withDensity (fun y => ENNReal.ofReal (q y)) := by
    rw [← (hp.1 x).2, ← (hq.1 x).2, section6ScalarKernel_eq_across_bases F R hNull hNull' hc G']
  have hAE := (withDensity_eq_iff_of_sigmaFinite (hp.1 x).1.aemeasurable.ennreal_ofReal
    (hq.1 x).1.aemeasurable.ennreal_ofReal).mp h
  have hReal : p =ᵐ[(volume : Measure ℝ).restrict I] q := by
    filter_upwards [ae_restrict_of_ae hAE] with y hy
    simpa only [ENNReal.toReal_ofReal (hp.2.1 x y), ENNReal.toReal_ofReal (hq.2.1 x y)]
      using congrArg ENNReal.toReal hy
  exact Measure.eqOn_open_of_ae_eq hReal R.isOpen
    (actualLifetimeRegularDensity_continuousOn_terminal F R hNull hc hk ht x)
    (actualLifetimeRegularDensity_continuousOn_terminal G' R hNull' hc' hk' ht x) y.property

include hNull hNull' hc in
/-- The actual Karlin–McGregor chamber kernels agree across the two
bases at every time, including the time-zero identity. -/
theorem section6ActualKMKernel_eq_across_bases {n : ℕ}
    (hc' : c' ∈ I) {k k' : ℝ} (hk : 0 < k) (hk' : 0 < k') (t : ℝ≥0) :
    actualFellerKMKernel (n := n) F R hNull hc hk t =
      actualFellerKMKernel (n := n) G' R hNull' hc' hk' t := by
  by_cases ht : 0 < t
  · ext x : 1
    let val := MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber R.isOpen n).measurableSet
    apply val.map_injective
    rw [(actualFellerKMKernel_map_physicalDensity F R hNull hc hk ht x).2,
      (actualFellerKMKernel_map_physicalDensity G' R hNull' hc' hk' ht x).2]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen n).measurableSet] with y hy
    have hEntry (i j : Fin n) : actualLifetimeRegularDensity F R hNull hc hk t (x.val i) (y j) =
        actualLifetimeRegularDensity G' R hNull' hc' hk' t (x.val i) (y j) :=
      section6ScalarDensity_eq_across_bases F R hNull hNull' hc G' hc' hk hk' ht
        ⟨x.val i, x.property.2 i⟩ ⟨y j, hy.2 j⟩
    simp only [determinantKernel, hEntry]
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
    subst t
    simp only [actualFellerKMKernel_zero]

include hNull hNull' hc in
/-- The Doob transition depends on the common scalar law and weight and
therefore agrees across the analytic and physical array bases. -/
theorem section6ActualKMDoobKernel_eq_across_bases {n : ℕ}
    (hc' : c' ∈ I) {k k' : ℝ} (hk : 0 < k) (hk' : 0 < k') (t : ℝ≥0) (rate : ℝ)
    (w : interiorStrictChamber I n → ℝ≥0∞) (hw : Measurable w) :
    actualFellerKMDoobKernel F R hNull hc hk t (fellerDoobEigenvalue rate t) w =
      actualFellerKMDoobKernel G' R hNull' hc' hk' t (fellerDoobEigenvalue rate t) w := by
  ext x : 1
  rw [actualFellerKMDoobKernel_apply F R hNull hc hk t rate w hw x,
    actualFellerKMDoobKernel_apply G' R hNull' hc' hk' t rate w hw x,
    section6ActualKMKernel_eq_across_bases F R hNull hNull' hc G' hc' hk hk' t]

end ExactSolIPS.Reuse
