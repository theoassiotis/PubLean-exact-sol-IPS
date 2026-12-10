import IntrinsicAbsorbedBesselPrefixConsumer
import IntrinsicStoppedBrownianExtensionConsumer

/-! Realize a compact killed BESQ prefix with an actual Brownian driver on
the completed independent product space. The positional process and its
literal compact exit remain projections of the original sample. -/

open Set Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

theorem exists_compactBesselLamperti_brownian_extension
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {δ x l u : ℝ} (hx : 0 < x) (hl : 0 < l)
    (hlx : l < x) (hxu : x < u) (T : ℝ≥0) (hT : 0 < T)
    (X : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted F X) (hXc : ∀ ω, Continuous (X · ω))
    (hX0 : ∀ ω, X 0 ω = x)
    (hM :
      let τ := scalarInteriorExit X l u T
      let φ := scalarLampertiPrimitive (bessel δ).a x
      let L := scalarDiffusionGenerator (bessel δ).a (bessel δ).b φ
      let U := fun t ω => φ (X (min t (τ ω)) ω) - φ (X 0 ω) -
        vandermondeTimePrimitive (fun r ξ => L (X r ξ)) (min t (τ ω)) ω
      Martingale U F μ ∧
        Martingale (fun t ω => U t ω * U t ω - ((min t (τ ω) : ℝ≥0) : ℝ)) F μ) :
    let ν := brownianExtensionMeasure μ
    let G := completedBrownianExtensionFiltration μ F
    let Y (t : ℝ≥0) (p : BrownianExtensionSample μ) := X t p.1
    ∃ B : ℝ≥0 → BrownianExtensionSample μ → ℝ,
      IsBrownianReal B ν ∧ StronglyAdapted G B ∧
      (∀ s t : ℝ≥0, s ≤ t →
        Indep (MeasurableSpace.comap (fun p => B t p - B s p) inferInstance) (G s) ν) ∧
      ∀ p : BrownianExtensionSample μ, ∀ t ≤ scalarInteriorExit Y l u T p,
        scalarLampertiPrimitive (bessel δ).a x (Y t p) - scalarLampertiPrimitive (bessel δ).a x x =
          B t p - B 0 p + ∫ r in Ioc (0 : ℝ) (t : ℝ),
            scalarDiffusionGenerator (bessel δ).a (bessel δ).b (scalarLampertiPrimitive (bessel δ).a x)
              (Y r.toNNReal p) := by
  intro ν G Y
  let τ := scalarInteriorExit X l u T
  let φ := scalarLampertiPrimitive (bessel δ).a x
  let L := scalarDiffusionGenerator (bessel δ).a (bessel δ).b φ
  let U := fun t ω => φ (X (min t (τ ω)) ω) - φ (X 0 ω) -
    vandermondeTimePrimitive (fun r ξ => L (X r ξ)) (min t (τ ω)) ω
  have hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) :=
    scalarInteriorExit_isStoppingTime F X l u T hXa hXc
  let R := scalarRegularOfPositive positiveHalfLine (bessel δ)
    (fun z hz => bessel_diffusion_positive δ z (positiveHalfLine_mem_iff.mp hz))
  have hseg : Icc l u ⊆ positiveHalfLine.carrier :=
    fun z hz => positiveHalfLine_mem_iff.mpr (hl.trans_le hz.1)
  obtain ⟨hU0,hUc,hUs⟩ := intrinsicCompactLamperti_residual_path R
    (positiveHalfLine_mem_iff.mpr hx) hlx hxu hseg T hT X hXc hX0
  obtain ⟨B,hB,hBa,hBi,hPrefix⟩ := exists_completedBrownianExtension_of_stopped_unit_martingale τ hτ
    (U := U) hM.1 (by simpa only [pow_two] using hM.2) (ae_of_all _ hU0) (ae_of_all _ hUc)
    (ae_of_all _ fun ω t => hUs t ω)
  refine ⟨B,hB,hBa,hBi,fun p t ht => ?_⟩
  have hBt := hPrefix p t ht
  have hB0 : B 0 p = 0 := (hPrefix p 0 bot_le).trans (hU0 p.1)
  have ht' : t ≤ τ p.1 := ht
  change φ (X t p.1) - φ x = B t p - B 0 p + ∫ r in Ioc (0 : ℝ) (t : ℝ), L (X r.toNNReal p.1)
  rw [hBt,hB0]
  change _ = (φ (X (min t (τ p.1)) p.1) - φ (X 0 p.1) -
    (∫ r in (0 : ℝ)..((min t (τ p.1) : ℝ≥0) : ℝ), L (X r.toNNReal p.1))) - 0 + _
  rw [min_eq_left ht',hX0,intervalIntegral.integral_of_le t.coe_nonneg]
  ring

#print axioms exists_compactBesselLamperti_brownian_extension

end ExactSolIPS
