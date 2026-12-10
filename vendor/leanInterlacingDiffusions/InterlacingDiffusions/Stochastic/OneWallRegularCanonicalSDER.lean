module

public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalEquation

/-! The canonical original-coefficient reflected equation at a physical
one-sided regular wall and at the moving interlacing faces. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic
open ContinuousPathHorizon

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The canonical SDE with the original coefficients at every physical
position, including the regular wall. The two push measures charge only
the specified moving face or the exposed regular reflecting face. -/
def HasCanonicalOneWallReflectedSDER [LT κ]
    (ν : Measure C(ℝ≥0,ReflectedPathValues ι κ)) [IsProbabilityMeasure ν]
    (a b : ℝ → ℝ) (I : Set ℝ) (w : InterlacingWallIndices ι κ)
    (isLower : Bool) (wall : ℝ) : Prop :=
  ∀ i,
    let X (t : ℝ≥0) (f : C(ℝ≥0,ReflectedPathValues ι κ)) := (f t).1.1 i
    let K (t : ℝ≥0) (f : C(ℝ≥0,ReflectedPathValues ι κ)) :=
      interiorCoefficient (insert wall I) (fun r => Real.sqrt (2*a r)) (X t f)
    let D (t : ℝ≥0) (f : C(ℝ≥0,ReflectedPathValues ι κ)) := canonicalReflectedDriver i (f t)
    let L : C(ReflectedPathValues ι κ,ℝ) := ⟨fun e => e.2.1 i,
      (continuous_apply i).comp canonicalReflectedLowerPush.continuous⟩
    let U : C(ReflectedPathValues ι κ,ℝ) := ⟨fun e => e.2.2.1 i,
      (continuous_apply i).comp canonicalReflectedUpperPush.continuous⟩
    ∃ (hD : IsBrownianReal D ν)
      (hindD : ∀ s t, s ≤ t → Indep
        (MeasurableSpace.comap (fun f => D t f-D s f) inferInstance) (canonicalFiltration s) ν)
      (hKa : StronglyAdapted canonicalFiltration K)
      (hKc : ∀ᵐ f ∂ν, Continuous (fun t => K t f)),
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, X t f ∈ insert wall I ∧ K t f = Real.sqrt (2*a (X t f))) ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, X t f-X 0 f-(∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal f)) -
        (L (f t)-U (f t)) =
          continuousLocalIto hD canonicalFiltration
            (canonicalFiltration_adapted (canonicalReflectedDriver (κ := κ) i))
            hindD K hKa hKc t f) ∧
      (∀ᵐ f ∂ν, Monotone (fun t => L (f t)) ∧ L (f 0) = 0 ∧
        ∀ᵐ t ∂(canonicalPathRegulator L f).measure, (∃ k, w.lower i = some k ∧ X t f = (f t).1.2 k) ∨
          (isLower = true ∧ w.lower i = none ∧ X t f = wall)) ∧
      (∀ᵐ f ∂ν, Monotone (fun t => U (f t)) ∧ U (f 0) = 0 ∧
        ∀ᵐ t ∂(canonicalPathRegulator U f).measure, (∃ k, w.upper i = some k ∧ X t f = (f t).1.2 k) ∨
          (isLower = false ∧ w.upper i = none ∧ X t f = wall))

set_option quotPrecheck false
/-- Exact solution-law transfer from all surviving finite reflected
horizons. The same pair, pushes and driver vector enter every map. -/
theorem hasCanonicalOneWallReflectedSDER_of_horizons [LT κ]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ) {isLower : Bool} {wall : ℝ}
    (D : ScalarRegularEndpointLimits a b I wall)
    (hPhysical : IsLocallyClosed (insert wall I))
    (ν : Measure C(ℝ≥0,ReflectedPathValues ι κ)) [IsProbabilityMeasure ν]
    (Q : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (Q n)]
    (F : ∀ n : ℕ, Ω → Segment (ReflectedPathValues ι κ) n)
    (hF : ∀ n, Measurable (F n))
    (hν : ∀ n, ν.map (ContinuousPathHorizon.restrict n) = (Q n).map (F n))
    (Z : ℝ≥0 → Ω → (ι → ℝ) × (κ → ℝ))
    (L U : ℝ≥0 → Ω → ι → ℝ) (B : ι → ℝ≥0 → Ω → ℝ)
    (hEq : ∀ n : ℕ, ∀ᵐ ω ∂Q n, ∀ t : Iic (n : ℝ≥0),
      F n ω t = reflectedPathValues Z L U B t ω)
    (hZ : StronglyAdapted ℱ Z) (hL : StronglyAdapted ℱ L) (hU : StronglyAdapted ℱ U)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hB : ∀ (n : ℕ) i, IsBrownianReal (B i) (Q n))
    (hind : ∀ (n : ℕ) i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) (Q n))
    (C : ∀ n : ℕ, ReflectedContactHorizon (Q n) (hB n) ℱ hBa (hind n) a b
      (oneWallLowerContactGap w isLower wall) (oneWallUpperContactGap w isLower wall) Z (n : ℝ≥0))
    (hPush : ∀ n : ℕ, (C n).lowerPush = L ∧ (C n).upperPush = U)
    (hX : ∀ (n : ℕ), ∀ᵐ ω ∂Q n, ∀ t ≤ (n : ℝ≥0), ∀ i, (Z t ω).1 i ∈ insert wall I) :
    HasCanonicalOneWallReflectedSDER ν a b I w isLower wall := by
  let W := reflectedPathValues Z L U B
  have hW : StronglyAdapted ℱ W := reflectedPathValues_adapted hZ hL hU hBa
  have hLaw (n : ℕ) : IdentDistrib (F n) (ContinuousPathHorizon.restrict n) (Q n) ν :=
    ⟨(hF n).aemeasurable,(measurable_restrict n).aemeasurable,(hν n).symm⟩
  intro i
  obtain ⟨ha,hb⟩ := D.continuousOn_insertWall R
  have hσ : ContinuousOn (fun r => Real.sqrt (2 * a r)) (insert wall I) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul ha)
  obtain ⟨hDriver,hInd,hAd,hCont,hMem,hSDE,hLower,hUpper⟩ :=
    canonical_reflected_contact_equation_of_windows Q W F hEq hLaw hW hPhysical hσ hb
      (oneWallLowerContactGap w isLower wall) (oneWallUpperContactGap w isLower wall)
      canonicalReflectedPair canonicalReflectedLowerPush canonicalReflectedUpperPush
      hB hBa hind C i (canonicalReflectedDriver i)
    (fun _ _ => rfl) (fun n t ω => by
      change L t ω i = (C n).lowerPush t ω i ∧ U t ω i = (C n).upperPush t ω i
      rw [(hPush n).1,(hPush n).2]
      exact ⟨rfl,rfl⟩) (fun n => (hX n).mono fun _ h t ht => h t ht i)
  exact ⟨hDriver,hInd,hAd,hCont,hMem,hSDE,
    hLower.mono (fun f h => ⟨h.1,h.2.1,h.2.2.mono fun _ ht =>
      (oneWallLowerContactGap_zero_iff _ _ _ _ _).mp ht⟩),
    hUpper.mono (fun f h => ⟨h.1,h.2.1,h.2.2.mono fun _ ht =>
      (oneWallUpperContactGap_zero_iff _ _ _ _ _).mp ht⟩)⟩

end InterlacingDiffusions.Stochastic
