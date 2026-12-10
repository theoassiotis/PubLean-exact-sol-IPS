module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEqualWeightedIntertwiningSource
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualUnequalWeightedIntertwiningMeasure

/-! The exact positive weighted initial-Y measure for the equal convention. -/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k

/-- Positive-measure form of (25) for the equal-size literal terminal
reference measure on the weak live carrier. -/
theorem map_snd_actual_weightedEqualDensity_terminalInterlacing {n : ℕ}
    (hv : v ∈ I) (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ I) (hOrder : Monotone x) :
    let ν := terminalInterlacingVolume {z | equalInterlaces z.1 z.2} I
    let μ : Measure (Fin (n+1) → ℝ) := volume.restrict (equalInitialFibre I x)
    let q := fun yz => (∏ i, mhat (yz.1 i)) *
      BlockFormula.equalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x yz.2.1 yz.1 yz.2.2
    Measure.map Prod.snd ((μ.prod ν).withDensity (fun yz => ENNReal.ofReal (q yz))) =
      ν.withDensity (fun z => ENNReal.ofReal ((∏ i, mhat (z.2 i)) * determinantKernel (p t) x z.1)) := by
  intro ν μ q
  let W : Set ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) := {z |
    Sum.elim z.1 z.2 ∘ equalFlowRankEquiv (n+1) ∈ interiorStrictChamber I (2*(n+1))}
  have hRef : volume.restrict W = ν :=
    volume_restrict_strictRanked_eq_terminalInterlacing (equalFlowRankEquiv (n+1)) I
      {z | equalInterlaces z.1 z.2} mem_weakChamber_iff_rankedTerminalEqual
      (fun _ hz => monotone_equalInterlaces_Y hz)
  rw [← hRef]
  let S := (equalInitialFibre I x) ×ˢ W
  have hY : MeasurableSet (equalInitialFibre I x) := measurableSet_equalInitialFibre R.isOpen.measurableSet x
  have hRank : Continuous (fun z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) =>
      Sum.elim z.1 z.2 ∘ equalFlowRankEquiv (n+1)) := by
    apply continuous_pi
    intro i
    cases h : equalFlowRankEquiv (n+1) i with
    | inl j =>
      simpa only [Function.comp_apply,Function.comp_def,h,Sum.elim_inl] using (continuous_apply j).comp
        (continuous_fst : Continuous (Prod.fst : ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) → _))
    | inr j =>
      simpa only [Function.comp_apply,Function.comp_def,h,Sum.elim_inr] using (continuous_apply j).comp
        (continuous_snd : Continuous (Prod.snd : ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) → _))
  have hW := (isOpen_interiorStrictChamber R.isOpen (2*(n+1))).measurableSet.preimage hRank.measurable
  have hS : MeasurableSet S := hY.prod hW
  have hTerm (z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) (hz : z ∈ W) :
      (∀ i, z.1 i ∈ I) ∧ ∀ j, z.2 j ∈ I := by
    have h := hz.2
    exact ⟨fun i => by simpa using h ((equalFlowRankEquiv (n+1)).symm (.inl i)),
      fun i => by simpa using h ((equalFlowRankEquiv (n+1)).symm (.inr i))⟩
  have hCont : ContinuousOn q S := by
    simpa only [q,BlockFormula.equalDensity_eq_diffusionBlockDensity] using
      actual_weightedBlockDensity_continuousOn_initialY_terminal F G R hNull hc hk
        (fun i j => if i.val < j.val then 1 else 0) ht x hx S
        (fun yz hyz => ⟨hyz.1.2,hTerm _ hyz.2⟩)
  have hQ : Measurable (S.indicator q) := by
    classical
    convert hCont.measurable_piecewise continuous_zero.continuousOn hS using 1
    funext z
    by_cases hz : z ∈ S <;> simp [hz]
  have hNonneg (z) (hz : z ∈ W) : ∀ᵐ y ∂μ, 0 ≤ q (y,z) := by
    filter_upwards [ae_restrict_mem hY] with y hy
    have h := actual_absorbedBlockDensity_nonneg_weak_start F G R hNull hc hk hv
      (Or.inr hLower) (Or.inl hUpper) (equalFlowRankEquiv (n+1)) ht x z.1 y z.2 hx
      (hTerm z hz).1 hy.2 (hTerm z hz).2 (monotone_equalFlowRankEquiv hy.1) hz.1
    have hBlock : 0 ≤ BlockFormula.equalDensity (p t) (F.absorbedRealCDF t) (phat t) mhat x z.1 y z.2 := by
      simpa only [BlockFormula.equalDensity_eq_diffusionBlockDensity,equalFlowRankEquiv_symm_val,
        equalFlowRankShift_upperRight] using h
    exact mul_nonneg (Finset.prod_nonneg (fun i _ => (scalarScaleDensity_pos a b c hk (y i)).le)) hBlock
  change Measure.map Prod.snd (((volume.restrict (equalInitialFibre I x)).prod (volume.restrict W)).withDensity _) = _
  rw [Measure.prod_restrict]
  apply map_snd_withDensity_restrict_of_terminal_fibres volume volume S W (fun _ => equalInitialFibre I x)
    hS hW (fun _ _ => hY) (fun _ _ => Iff.rfl) q _ hQ hNonneg
  intro z hz
  exact integral_actual_weighted_equalDensity_of_nonregularBC F G R hNull hc hk hv hLower hUpper
    ht x z.1 z.2 hx (hTerm z hz).1 (hTerm z hz).2 hOrder hz.1

end InterlacingDiffusions.Stochastic.ScalarStartLaw
