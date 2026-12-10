import AbsorbedBesselScopeConsumer
import ExactSolIPS.BesselStanding

/-! The absorbed BESQ position exists on the real half-line, and its
positive marginal is the actual killed scalar kernel. -/

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {δ x : ℝ} {E : ScalarInteriorExhaustion positiveHalfLine.carrier x}
  (S : ScalarInteriorFamily μ B hB F hBa hind (bessel δ).a (bessel δ).b E)

private theorem besselAbsorption_regular (δ : ℝ) :
    ScalarDiffusionRegularOn (bessel δ).a (bessel δ).b positiveHalfLine.carrier :=
  scalarRegularOfPositive positiveHalfLine (bessel δ)
    (fun z hz => bessel_diffusion_positive δ z (positiveHalfLine_mem_iff.mp hz))

/-- With upper escape ruled out, a finite lifetime ends at zero. -/
theorem besselFamily_finite_endpoint_eq_zero_ae
    (hNull : ∀ A : Set Ω, MeasurableSet A → μ A = 0 → MeasurableSet[F 0] A) :
    ∀ᵐ ω ∂μ, ∀ L : ℝ≥0, S.lifetime ω = (L : WithTop ℝ≥0) → S.endpoint ω = 0 := by
  have hNoUpper : ∀ᵐ ω ∂μ, ∀ L : ℝ≥0,
      S.lifetime ω = (L : WithTop ℝ≥0) → S.endpoint ω ≤ (x : EReal) := by
    rw [ae_iff]
    rw [← besselFamily_upper_endpoint_measure_zero S hNull]
    congr 1
    ext ω
    simp only [mem_ofPred_eq, not_forall, not_le, exists_prop]
  have hClosure : closure (Real.toEReal '' positiveHalfLine.carrier) ⊆ Ici (0 : EReal) := by
    apply closure_minimal _ isClosed_Ici
    rintro _ ⟨z, hz, rfl⟩
    exact EReal.coe_nonneg.mpr (positiveHalfLine_mem_iff.mp hz).le
  filter_upwards [hNoUpper,
    S.finite_lifetime_endpoint_boundary hNull (besselAbsorption_regular δ)] with ω hUpper hEnd L hL
  have hNonneg := hClosure (hEnd L hL).1
  apply le_antisymm _ hNonneg
  by_contra! hPos
  have hzTop : S.endpoint ω ≠ ⊤ :=
    ne_of_lt ((hUpper L hL).trans_lt (EReal.coe_lt_top x))
  have hzBot : S.endpoint ω ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le hNonneg)
  have hz := EReal.coe_toReal hzTop hzBot
  apply (hEnd L hL).2
  refine ⟨(S.endpoint ω).toReal, positiveHalfLine_mem_iff.mpr ?_, hz⟩
  exact EReal.coe_lt_coe_iff.mp (by rw [hz]; exact hPos)

/-- The real scalar position, with absorption at zero. -/
def besselAbsorbedPosition (t : ℝ≥0) (ω : Ω) : ℝ := (S.absorbedPath t ω).toReal

theorem besselAbsorbedPosition_stronglyAdapted :
    StronglyAdapted F (besselAbsorbedPosition S) :=
  fun t => (measurable_ereal_toReal.comp (S.absorbedPath_adapted t)).stronglyMeasurable

theorem besselAbsorbedPosition_jointlyMeasurable :
    Measurable (Function.uncurry (besselAbsorbedPosition S)) :=
  measurable_ereal_toReal.comp S.absorbedPath_jointlyMeasurable

theorem besselAbsorbedPosition_zero (ω : Ω) : besselAbsorbedPosition S 0 ω = x := by
  have ht : ((0 : ℝ≥0) : WithTop ℝ≥0) < S.lifetime ω := by simpa using S.lifetime_pos ω
  rw [besselAbsorbedPosition, ScalarInteriorFamily.absorbedPath, ite_eq_left ht, S.path_initial]
  rfl

theorem besselAbsorbedPosition_spec_ae
    (hNull : ∀ A : Set Ω, MeasurableSet A → μ A = 0 → MeasurableSet[F 0] A) :
    ∀ᵐ ω ∂μ, Continuous (fun t => besselAbsorbedPosition S t ω) ∧
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω →
        besselAbsorbedPosition S t ω = S.path t ω ∧ 0 < besselAbsorbedPosition S t ω) ∧
      (∀ t : ℝ≥0, S.lifetime ω ≤ (t : WithTop ℝ≥0) → besselAbsorbedPosition S t ω = 0) := by
  filter_upwards [besselFamily_finite_endpoint_eq_zero_ae S hNull, S.path_mem_before_lifetime,
    S.absorbedPath_continuous_ae hNull (besselAbsorption_regular δ)] with ω hEnd hIn hCont
  have hZero (t : ℝ≥0) (ht : S.lifetime ω ≤ (t : WithTop ℝ≥0)) :
      S.absorbedPath t ω = 0 := by
    obtain ⟨L, hL⟩ := WithTop.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) ht)
    rw [ScalarInteriorFamily.absorbedPath, ite_eq_right (not_lt.mpr ht), hEnd L hL.symm]
  have hFinite (t : ℝ≥0) : S.absorbedPath t ω ∈ ({⊥, ⊤}ᶜ : Set EReal) := by
    by_cases ht : (t : WithTop ℝ≥0) < S.lifetime ω
    · rw [ScalarInteriorFamily.absorbedPath, ite_eq_left ht]
      simp
    · rw [hZero t (le_of_not_gt ht)]
      simp
  refine ⟨EReal.continuousOn_toReal.comp_continuous hCont hFinite, ?_, ?_⟩
  · intro t ht
    have he : besselAbsorbedPosition S t ω = S.path t ω := by
      rw [besselAbsorbedPosition, ScalarInteriorFamily.absorbedPath, ite_eq_left ht]
      rfl
    exact ⟨he, he.symm ▸ positiveHalfLine_mem_iff.mp (hIn t ht)⟩
  · intro t ht
    simp [besselAbsorbedPosition, hZero t ht]

/-- The full real law retains the atom at zero; on the positive half-line
its restriction is exactly that of the surviving scalar family. -/
theorem besselAbsorbedPosition_restrict_coordinateLaw
    (hNull : ∀ A : Set Ω, MeasurableSet A → μ A = 0 → MeasurableSet[F 0] A) (t : ℝ≥0) :
    (Measure.map (besselAbsorbedPosition S t) μ).restrict (Ioi 0) =
      (S.killedLaw t).restrict (Ioi 0) := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  let U := A ∩ Ioi (0 : ℝ)
  have hU : MeasurableSet U := hA.inter measurableSet_Ioi
  have hUI : U ⊆ positiveHalfLine.carrier := by
    intro z hz
    exact positiveHalfLine_mem_iff.mpr hz.2
  have hMeas : Measurable (S.absorbedPath t) :=
    S.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  change Measure.map (besselAbsorbedPosition S t) μ U = S.killedLaw t U
  rw [← S.absorbedLaw_apply_interior (besselAbsorption_regular δ) hNull t hU hUI,
    ScalarInteriorFamily.absorbedLaw,
    Measure.map_apply ((besselAbsorbedPosition_stronglyAdapted S t).mono (F.le t)).measurable hU,
    Measure.map_apply hMeas (EReal.measurableEmbedding_coe.measurableSet_image' hU)]
  congr 1
  ext ω
  change (S.absorbedPath t ω).toReal ∈ U ↔ S.absorbedPath t ω ∈ Real.toEReal '' U
  generalize S.absorbedPath t ω = z
  constructor
  · intro hz
    have hNonzero : z.toReal ≠ 0 := ne_of_gt hz.2
    have hTop : z ≠ ⊤ := by rintro rfl; exact hNonzero rfl
    have hBot : z ≠ ⊥ := by rintro rfl; exact hNonzero rfl
    exact ⟨z.toReal, hz, EReal.coe_toReal hTop hBot⟩
  · rintro ⟨u, hu, rfl⟩
    simpa

#print axioms besselFamily_finite_endpoint_eq_zero_ae
#print axioms besselAbsorbedPosition_stronglyAdapted
#print axioms besselAbsorbedPosition_jointlyMeasurable
#print axioms besselAbsorbedPosition_zero
#print axioms besselAbsorbedPosition_spec_ae
#print axioms besselAbsorbedPosition_restrict_coordinateLaw

end ExactSolIPS
