module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointRandomReadout
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalEquation

/-! Canonical continuous path transfer for the original two-wall reflected
equations, keeping both physical push measures and the original drivers. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic

open ContinuousPathHorizon TwoRegularJointRandomStage

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem twoRegularLowerContactGap_zero_iff [LT κ]
    (w : InterlacingWallIndices ι κ) (l : ℝ) (i : ι) (z : (ι → ℝ) × (κ → ℝ)) :
    twoRegularLowerContactGap w l i z = 0 ↔
      (∃ k, w.lower i = some k ∧ z.1 i = z.2 k) ∨ (w.lower i = none ∧ z.1 i = l) := by
  cases h : w.lower i <;> simp [twoRegularLowerContactGap,h,sub_eq_zero]

private theorem twoRegularUpperContactGap_zero_iff [LT κ]
    (w : InterlacingWallIndices ι κ) (u : ℝ) (i : ι) (z : (ι → ℝ) × (κ → ℝ)) :
    twoRegularUpperContactGap w u i z = 0 ↔
      (∃ k, w.upper i = some k ∧ z.1 i = z.2 k) ∨ (w.upper i = none ∧ z.1 i = u) := by
  cases h : w.upper i <;> simp [twoRegularUpperContactGap,h,sub_eq_zero] <;> exact eq_comm

/-- The canonical original-coefficient upper equations with physical
reflection at both regular endpoints and explicit moving-wall contacts. -/
def HasCanonicalTwoRegularReflectedSDER [LT κ]
    (ν : Measure C(ℝ≥0,ReflectedPathValues ι κ)) [IsProbabilityMeasure ν]
    (a b : ℝ → ℝ) (l u : ℝ) (w : InterlacingWallIndices ι κ) : Prop :=
  ∀ i,
    let X (t : ℝ≥0) (f : C(ℝ≥0,ReflectedPathValues ι κ)) := (f t).1.1 i
    let K (t : ℝ≥0) (f : C(ℝ≥0,ReflectedPathValues ι κ)) :=
      interiorCoefficient (Icc l u) (fun r => Real.sqrt (2*a r)) (X t f)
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
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, X t f ∈ Icc l u ∧ K t f = Real.sqrt (2*a (X t f))) ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, X t f-X 0 f-(∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal f)) -
        (L (f t)-U (f t)) =
          continuousLocalIto hD canonicalFiltration
            (canonicalFiltration_adapted (canonicalReflectedDriver (κ := κ) i))
            hindD K hKa hKc t f) ∧
      (∀ᵐ f ∂ν, Monotone (fun t => L (f t)) ∧ L (f 0) = 0 ∧
        ∀ᵐ t ∂(canonicalPathRegulator L f).measure, (∃ k, w.lower i = some k ∧ X t f = (f t).1.2 k) ∨
          (w.lower i = none ∧ X t f = l)) ∧
      (∀ᵐ f ∂ν, Monotone (fun t => U (f t)) ∧ U (f 0) = 0 ∧
        ∀ᵐ t ∂(canonicalPathRegulator U f).measure, (∃ k, w.upper i = some k ∧ X t f = (f t).1.2 k) ∨
          (w.upper i = none ∧ X t f = u))

/-- Transport the exact original-coefficient SDER and both contact
measures from the actual surviving finite horizons. -/
theorem hasCanonicalTwoRegularReflectedSDER_of_horizons [LT κ]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u)
    (w : InterlacingWallIndices ι κ)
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
      (twoRegularLowerContactGap w l) (twoRegularUpperContactGap w u) Z (n : ℝ≥0))
    (hPush : ∀ n : ℕ, (C n).lowerPush = L ∧ (C n).upperPush = U)
    (hX : ∀ (n : ℕ), ∀ᵐ ω ∂Q n, ∀ t ≤ (n : ℝ≥0), ∀ i, (Z t ω).1 i ∈ Icc l u) :
    HasCanonicalTwoRegularReflectedSDER ν a b l u w := by
  let W := reflectedPathValues Z L U B
  have hW : StronglyAdapted ℱ W := reflectedPathValues_adapted hZ hL hU hBa
  have hLaw (n : ℕ) : IdentDistrib (F n) (ContinuousPathHorizon.restrict n) (Q n) ν :=
    ⟨(hF n).aemeasurable,(measurable_restrict n).aemeasurable,(hν n).symm⟩
  have ha : ContinuousOn a (Icc l u) :=
    (E.regular.diffusion.continuousOn.mono (subset_univ _)).congr
      (fun r hr => (E.diffusion_eq hr).symm)
  have hb : ContinuousOn b (Icc l u) :=
    (E.regular.drift.mono (subset_univ _)).congr (fun r hr => (E.drift_eq hr).symm)
  have hσ : ContinuousOn (fun r => Real.sqrt (2 * a r)) (Icc l u) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul ha)
  intro i
  obtain ⟨hDriver,hInd,hAd,hCont,hMem,hSDE,hLower,hUpper⟩ :=
    canonical_reflected_contact_equation_of_windows Q W F hEq hLaw hW isClosed_Icc.isLocallyClosed hσ hb
      (twoRegularLowerContactGap w l) (twoRegularUpperContactGap w u)
      canonicalReflectedPair canonicalReflectedLowerPush canonicalReflectedUpperPush
      hB hBa hind C i (canonicalReflectedDriver i)
    (fun _ _ => rfl) (fun n t ω => by
      change L t ω i = (C n).lowerPush t ω i ∧ U t ω i = (C n).upperPush t ω i
      rw [(hPush n).1,(hPush n).2]
      exact ⟨rfl,rfl⟩) (fun n => (hX n).mono fun _ h t ht => h t ht i)
  exact ⟨hDriver,hInd,hAd,hCont,hMem,hSDE,
    hLower.mono (fun f h => ⟨h.1,h.2.1,h.2.2.mono fun _ ht =>
      (twoRegularLowerContactGap_zero_iff _ _ _ _).mp ht⟩),
    hUpper.mono (fun f h => ⟨h.1,h.2.1,h.2.2.mono fun _ ht =>
      (twoRegularUpperContactGap_zero_iff _ _ _ _).mp ht⟩)⟩

/-- Coherent surviving horizons glue to a single continuous law of the
pair, both individual pushes, and the original upper Brownian drivers. -/
theorem exists_twoRegularCanonicalReflectedLaw_of_horizons
    {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [Fintype κ] [LT κ]
    {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u)
    (w : InterlacingWallIndices ι κ)
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (Z : ℝ≥0 → Ω → (ι → ℝ) × (κ → ℝ))
    (L U : ℝ≥0 → Ω → ι → ℝ) (B : ι → ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hZ : StronglyAdapted ℱ Z) (hL : StronglyAdapted ℱ L) (hU : StronglyAdapted ℱ U)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hZc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun s => Z s ω) t)
    (hLUc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousOn (fun s => L s ω) (Iic t) ∧ ContinuousOn (fun s => U s ω) (Iic t))
    (hBc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => B i t ω))
    (Q : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (Q n)]
    (hAC : ∀ n, Q n ≪ P)
    (hAlive : ∀ n : ℕ, ∀ᵐ ω ∂Q n, ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω)
    (hQ : ∀ m n : ℕ, m ≤ n → ∀ A : Set Ω,
      MeasurableSet[ℱ (m : ℝ≥0)] A → Q n A = Q m A)
    (hB : ∀ (n : ℕ) i, IsBrownianReal (B i) (Q n))
    (hind : ∀ (n : ℕ) i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) (Q n))
    (hVec : ∀ (n : ℕ) (s t : ℝ≥0), s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (fun i => B i t ω) - (fun i => B i s ω)) inferInstance)
      (ℱ s) (Q n))
    (hDrivers : ∀ n : ℕ, iIndepFun (fun i ω t => B i t ω) (Q n))
    (hLower : ∀ n : ℕ, IndepFun (fun ω t i => B i t ω) (fun ω t => (Z t ω).2) (Q n))
    (C : ∀ n : ℕ, ReflectedContactHorizon (Q n) (hB n) ℱ hBa (hind n) a b
      (twoRegularLowerContactGap w l) (twoRegularUpperContactGap w u) Z (n : ℝ≥0))
    (hPush : ∀ n : ℕ, (C n).lowerPush = L ∧ (C n).upperPush = U)
    (hX : ∀ (n : ℕ), ∀ᵐ ω ∂Q n, ∀ t ≤ (n : ℝ≥0), ∀ i, (Z t ω).1 i ∈ Icc l u) :
    let W := reflectedPathValues Z L U B
    ∃ (ν : Measure C(ℝ≥0,ReflectedPathValues ι κ))
      (F : ∀ n : ℕ, Ω → Segment (ReflectedPathValues ι κ) n)
      (hν : IsProbabilityMeasure ν),
      letI := hν
      HasCanonicalTwoRegularReflectedSDER ν a b l u w ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,ReflectedPathValues ι κ) =>
          canonicalReflectedDriverVector (f t) - canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : C(ℝ≥0,ReflectedPathValues ι κ)) =>
        (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,ReflectedPathValues ι κ) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ n : ℕ, Measurable[ℱ (n : ℝ≥0)] (F n)) ∧
      (∀ᵐ ω ∂P, ∀ n : ℕ, ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω →
        ∀ t : Iic (n : ℝ≥0), F n ω t = W t ω) ∧
      (∀ n, ν.map (ContinuousPathHorizon.restrict n) = (Q n).map (F n)) := by
  intro W
  obtain ⟨ν,F,hν,hF,hPath,hLaw⟩ := exists_reflectedPathMeasure_of_coherent_horizons
    P ℱ Z L U B τ hτ hNull hZ hL hU hBa hZc hLUc hBc Q hAC hAlive hQ
  let _ : IsProbabilityMeasure ν := hν
  have hFm (n : ℕ) : Measurable (F n) := (hF n).mono (ℱ.le _) le_rfl
  have hEq (n : ℕ) : ∀ᵐ ω ∂Q n, ∀ t : Iic (n : ℝ≥0), F n ω t = W t ω := by
    filter_upwards [(hAC n).ae_le hPath,hAlive n] with ω hω hωa t
    exact hω n hωa t
  have hDist (n : ℕ) : IdentDistrib (F n) (ContinuousPathHorizon.restrict n) (Q n) ν :=
    ⟨(hFm n).aemeasurable,(measurable_restrict n).aemeasurable,(hLaw n).symm⟩
  have hW : StronglyAdapted ℱ W := reflectedPathValues_adapted hZ hL hU hBa
  exact ⟨ν,F,hν,
    hasCanonicalTwoRegularReflectedSDER_of_horizons E w ν Q F hFm hLaw
      Z L U B hEq hZ hL hU hBa hB hind C hPush hX,
    vector_increment_indep_canonicalFiltration_of_windows Q W F hEq hDist
      canonicalReflectedDriverVector ℱ hW hVec,
    iIndepFun_components_of_horizon_laws ν Q F hFm hLaw W hEq canonicalReflectedDriver hDrivers,
    indepFun_components_of_horizon_laws ν Q F hFm hLaw W hEq
      canonicalReflectedDriverVector canonicalReflectedLowerRow hLower,
    hF,hPath,hLaw⟩

end InterlacingDiffusions.Stochastic
