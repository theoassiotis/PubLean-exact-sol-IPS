module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPredeathRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGluePaths
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCanonicalCouplingLaw
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalSDER
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalSDER

/-! Actual globally live original row prefixes give finite contact horizons
and one measurable continuous record of positions, named pushes and drivers. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon TwoRegularJointRandomStage

variable {Ω ι κ : Type*} [Fintype ι] [Fintype κ] [Preorder κ]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {w : InterlacingWallIndices ι κ} {eL eU : Option ℝ}
  {X : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → κ → ℝ}
  {LP UP : ℝ≥0 → Ω → ι → ℝ} {T : ℝ≥0}

/-- The original physical equation through the supplied closed cap, with
literal drift, state, and the two named regulators. -/
theorem MultilevelOriginalRowPrefix.physical_equation
    (S : MultilevelOriginalRowPrefix P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b
      w eL eU X Y LP UP (fun _ => T)) (i : ι) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      (S.equation i).noise t ω = Real.sqrt (2*a (X t ω i)) ∧
      X t ω i-X 0 ω i-(∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω i))-
        (LP t ω i-UP t ω i) =
          continuousLocalIto (hB i) ℱ (hBa i) (hind i) (S.equation i).noise
            (S.equation i).noise_adapted (S.equation i).noise_continuous t ω := by
  filter_upwards [S.readout,(S.equation i).noise_prefix,(S.equation i).drift_prefix,
    (S.equation i).integral_equation] with ω hr hn hd he t ht
  have hD : (∫ r in Ioc (0 : ℝ) (t : ℝ), (S.equation i).drift r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω i) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hrt
    have hh : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hrt.2).trans ht
    dsimp only
    rw [hd _ hh,(hr _ hh i).1]
  refine ⟨?_,?_⟩
  · rw [hn t ht,(hr t ht i).1]
  · have hh := he t ht
    rwa [(hr t ht i).1,(hr 0 bot_le i).1,(hr t ht i).2.1,(hr t ht i).2.2,hD] at hh

/-- The actual original prefix is already one covering contact chart.
The index j is constant; no contact or equation beyond the cap is asserted. -/
def MultilevelOriginalRowPrefix.toContactHorizon
    (S : MultilevelOriginalRowPrefix P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b
      w eL eU X Y LP UP (fun _ => T))
    (hLP : StronglyAdapted ℱ LP) (hUP : StronglyAdapted ℱ UP)
    (lo hi : ι → C((ι → ℝ) × (κ → ℝ),ℝ))
    (hlo : ∀ i z, MultilevelRowContact (w.lower i) eL z.2 (z.1 i) → lo i z=0)
    (hhi : ∀ i z, MultilevelRowContact (w.upper i) eU z.2 (z.1 i) → hi i z=0) :
    ReflectedContactHorizon P hB ℱ hBa hind a b lo hi (fun t ω => (X t ω,Y t ω)) T where
  lowerPush := LP
  upperPush := UP
  lowerPush_adapted := hLP
  upperPush_adapted := hUP
  cutoff := fun _ _ => T
  lo := fun _ => S.lower
  hi := fun _ => S.upper
  equation := fun _ => S.equation
  covers := S.readout.mono fun ω hr => ⟨0,fun _ ht => ht,hr⟩
  contact := fun i => by
    filter_upwards [S.lower_contact i,S.upper_contact i] with ω hl hu j
    exact ⟨hl.mono fun t ht => hlo i _ ht,hu.mono fun t ht => hhi i _ ht⟩
  physical_equation := fun i => (S.physical_equation i).mono fun ω h j t ht => h t ht

include hB hBa in
/-- One actual continuous measurable bundle retains positions, both named
pushes and every original Brownian coordinate on a common full event. -/
theorem exists_originalRow_continuous_bundle
    (hX : StronglyAdapted ℱ X) (hY : StronglyAdapted ℱ Y)
    (hLP : StronglyAdapted ℱ LP) (hUP : StronglyAdapted ℱ UP)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hLPc : ∀ᵐ ω ∂P, Continuous (fun t => LP t ω))
    (hUPc : ∀ᵐ ω ∂P, Continuous (fun t => UP t ω)) :
    ∃ f : Ω → C(ℝ≥0,ReflectedPathValues ι κ), Measurable f ∧
      ∀ᵐ ω ∂P, ∀ t, f ω t=reflectedPathValues (fun t ω => (X t ω,Y t ω)) LP UP B t ω := by
  classical
  let Z := fun t ω => (X t ω,Y t ω)
  have hZ : StronglyAdapted ℱ Z := fun t => (hX t).prodMk (hY t)
  have hW := reflectedPathValues_adapted hZ hLP hUP hBa
  let W := reflectedPathValues Z LP UP B
  have hCont : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) := by
    filter_upwards [hXc,hYc,hLPc,hUPc,ae_all_iff.mpr (fun i => (hB i).cont)] with ω hx hy hl hu hb
    exact (hx.prodMk hy).prodMk (hl.prodMk (hu.prodMk (continuous_pi hb)))
  obtain ⟨A,hsub,hA,hA0⟩ := exists_measurable_superset_of_null (ae_iff.mp hCont)
  have hgood (ω : Ω) (hω : ω ∉ A) : Continuous (fun t => W t ω) := by
    by_contra hn
    exact hω (hsub hn)
  let f (ω : Ω) : C(ℝ≥0,ReflectedPathValues ι κ) :=
    if hω : ω ∈ A then ContinuousMap.const _ 0 else ⟨fun t => W t ω,hgood ω hω⟩
  refine ⟨f,?_,?_⟩
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have he : (fun ω => f ω t) = A.piecewise (fun _ => 0) (W t) := by
      funext ω
      by_cases hω : ω ∈ A <;> simp [f,hω]
    rw [he]
    exact measurable_const.piecewise hA ((hW t).mono (ℱ.le t)).measurable
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hA0] with ω hω t
    simp [f,hω,W,Z]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
