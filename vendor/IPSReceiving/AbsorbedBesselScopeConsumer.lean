import ActualScalarDynamicsConsumer
import InterlacingDiffusions.Stochastic.CompactExitScaleLyapunov
import InterlacingDiffusions.Analysis.ScalarDiffusionAbsorbedLaw

/-! Scope check for the absorbed squared-Bessel branch. Upper nonexplosion
is proved for every real dimension; endpoint SDE gluing is not asserted. -/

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

/-- The actual BESQ interior family never reaches the upper endpoint at
finite lifetime, for any real dimension, including the nonpositive dimensions
in Theorem 1.6. The Lyapunov function is the original coordinate. -/
theorem besselFamily_upper_endpoint_measure_zero
    (hNull : ∀ A : Set Ω, MeasurableSet A → μ A = 0 → MeasurableSet[F 0] A) :
    μ {ω | ∃ L : ℝ≥0, S.lifetime ω = (L : WithTop ℝ≥0) ∧ (x:EReal) < S.endpoint ω} = 0 := by
  have hPos : ∀ z ∈ positiveHalfLine.carrier, 0 < (bessel δ).a z := by
    intro z hz
    have hz' : 0 < z := by simpa [Interval.carrier,positiveHalfLine] using hz.1
    simpa [Coefficients.a,bessel] using mul_pos (by norm_num : (0:ℝ)<2) hz'
  let R := scalarRegularOfPositive positiveHalfLine (bessel δ) hPos
  have hUpper : Tendsto E.upper atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have hz : max b 0 + 1 ∈ positiveHalfLine.carrier := by
      change (0:EReal) < (max b 0 + 1:ℝ) ∧ (max b 0 + 1:ℝ) < (⊤:EReal)
      constructor
      · exact EReal.coe_lt_coe_iff.mpr (by positivity)
      · exact EReal.coe_lt_top _
    obtain ⟨n,hn⟩ := E.covers (max b 0 + 1) hz
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (le_max_left b 0).trans ((le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans
      (hn.2.le.trans (E.upper_monotone hm)))
  have hGen (z : ℝ) : scalarDiffusionGenerator (bessel δ).a (bessel δ).b (fun y => y) z = δ := by
    simp [scalarDiffusionGenerator,Coefficients.a,Coefficients.b,bessel]
  have hZero := S.cutoff_arrival_measure_zero_of_lyapunov R (fun z => z) (by fun_prop)
    (fun z hz => (by simpa [Interval.carrier,positiveHalfLine] using hz.1 : (0:ℝ)<z).le)
    ⟨|δ|,abs_nonneg δ⟩ (fun z _ => by rw [hGen]; exact le_rfl) E.upper hUpper
  exact le_antisymm ((measure_mono_ae (S.upper_endpoint_ae_subset_cutoff_arrival hNull R)).trans_eq hZero) bot_le

#print axioms besselFamily_upper_endpoint_measure_zero

end ExactSolIPS
