import Section6DonorDual
import CanonicalCommonEntranceConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobCouplingReadout
import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomRankOneKernel

/-! Normalization of the actual adjacent top-row transitions in Section 6.5,
arXiv:2210.12450v2, under the paper's standing scalar hypotheses. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal BigOperators ProbabilityTheory

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The Vandermonde Doob weight on an interior row. -/
def section6PrimalWeight {I : Set ℝ} {n : ℕ} (x : interiorStrictChamber I n) : ℝ≥0∞ :=
  ENNReal.ofReal (InterlacingDiffusions.vandermonde x.val)

theorem measurable_section6PrimalWeight {I : Set ℝ} {n : ℕ} :
    Measurable (section6PrimalWeight (I := I) (n := n)) :=
  ENNReal.measurable_ofReal.comp
    (InterlacingDiffusions.continuous_vandermonde.measurable.comp measurable_subtype_coe)

theorem section6PrimalWeight_pos_finite {I : Set ℝ} {n : ℕ} (x : interiorStrictChamber I n) :
    0 < section6PrimalWeight x ∧ section6PrimalWeight x < ∞ :=
  ⟨ENNReal.ofReal_pos.mpr (InterlacingDiffusions.vandermonde_pos x.property.1), ENNReal.ofReal_lt_top⟩

section Generic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ A : Set Ω, P A = 0 → MeasurableSet[ℱ 0] A)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

/-- The fibre normalizer differs from the upper Vandermonde by a constant,
which cancels in the source's upper Doob transition. -/
theorem section6ActualUpperDoobKernel_eq {n : ℕ} (t : ℝ≥0) (rate : ℝ) :
    actualFellerKMDoobKernel (n := n+1) F R hNull hc hk t (fellerDoobEigenvalue rate t)
      (gtFibreNormalizer R c k (section6VandermondeWeight a b c k)) =
    actualFellerKMDoobKernel (n := n+1) F R hNull hc hk t (fellerDoobEigenvalue rate t)
      section6PrimalWeight := by
  let Δ (y : interiorStrictChamber I (n+1)) := InterlacingDiffusions.vandermonde y.val
  let w (y : interiorStrictChamber I (n+1)) := ENNReal.ofReal (Δ y / (n.factorial : ℝ))
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    ((InterlacingDiffusions.continuous_vandermonde.measurable.comp measurable_subtype_coe).div_const _)
  have hW : gtFibreNormalizer R c k (section6VandermondeWeight a b c k) = w :=
    funext (section6VandermondeFibreNormalizer R hc hk)
  rw [hW]
  ext x : 1
  rw [actualFellerKMDoobKernel_apply F R hNull hc hk _ rate w hw x,
    actualFellerKMDoobKernel_apply F R hNull hc hk _ rate section6PrimalWeight
      measurable_section6PrimalWeight x]
  apply withDensity_congr_ae
  exact Eventually.of_forall fun y => by
    have hx : 0 < Δ x := InterlacingDiffusions.vandermonde_pos x.property.1
    have hn : 0 < (n.factorial : ℝ) := by positivity
    change ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) * ENNReal.ofReal (Δ y / _) /
      ENNReal.ofReal (Δ x / _) = ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) *
      ENNReal.ofReal (Δ y) / ENNReal.ofReal (Δ x)
    rw [section6OfReal_discounted_ratio rate t _ (div_pos hx hn),
      section6OfReal_discounted_ratio rate t _ hx]
    congr 1
    field_simp [hx.ne', hn.ne']

end Generic

section Standing

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {I : Interval} {C : Coefficients} {L : ℕ} {c : ℝ}
  {E : ScalarInteriorExhaustion I.carrier c}
  (h : Standing I C L) (j : Fin L)
  (F : LifetimeScalarKernelFamily (C.atLevel L (j.val+1)).a (C.atLevel L (j.val+1)).b
    E hB ℱ hBa hind)
  (hNull : ∀ A : Set Ω, P A = 0 → MeasurableSet[ℱ 0] A)
  (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)

local notation "D" => C.atLevel L (j.val+1)
local notation "R" => scalarRegularOfPositive I D h.1
local notation "p" => (fun s : ℝ => actualLifetimeRegularDensity F R hNull hc hk s.toNNReal)
local notation "λV" => vandermondeEigenvalue D

theorem section6PrimalWeight_eq_IPS (n : ℕ) :
    (section6PrimalWeight : interiorStrictChamber I.carrier n → ℝ≥0∞) =
      fun x => ENNReal.ofReal (ExactSolIPS.vandermonde x.val) :=
  funext fun x => congrArg ENNReal.ofReal (section6Vandermonde_eq x.val)

/-- The actual primal Doob transition is exactly the IPS density (24). -/
theorem section6ActualIPSDoobKernel_map {n : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (x : interiorStrictChamber I.carrier n) :
    Measure.map Subtype.val (actualFellerKMDoobKernel F R hNull hc hk t
      (fellerDoobEigenvalue (λV n) t) section6PrimalWeight x) =
      (chamberLebesgue I n).withDensity (fun y => ENNReal.ofReal (doobDensity D p (t : ℝ) x.val y)) := by
  rw [section6PrimalWeight_eq_IPS n]
  exact CanonicalCommonEntrance.actualVandermondeDoob_map_eq_ips h j F hNull hc hk ht x

private theorem section6ActualIPSDoobKernel_semigroup (n : ℕ) :
    let Q (t : ℝ≥0) := actualFellerKMDoobKernel (n := n) F R hNull hc hk t
      (fellerDoobEigenvalue (λV n) t) section6PrimalWeight
    Q 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Q t)) ∧
      ∀ s t, Q (s+t) = Q t ∘ₖ Q s := by
  dsimp only
  simp_rw [section6PrimalWeight_eq_IPS n]
  exact CanonicalCommonEntrance.canonicalVandermondeDoob_semigroup h j F hNull hc hk

/-- Polynomial moments and the continuous Andréief identity supply unit
mass for the normalized actual primal kernel at each IPS level. -/
theorem section6ActualIPSDoobKernel_isMarkov {n : ℕ} (t : ℝ≥0) :
    IsMarkovKernel (actualFellerKMDoobKernel (n := n) F R hNull hc hk t
      (fellerDoobEigenvalue (λV n) t) section6PrimalWeight) :=
  (section6ActualIPSDoobKernel_semigroup h j F hNull hc hk n).2.1 t

/-- Time-homogeneous chronological Markov family of the actual IPS
Doob transition. The index counts the rows below the top. -/
def section6ActualIPSDoobTransitions (n : ℕ) :
    MarkovTransitionFamily (GTInteriorRow I.carrier n) :=
  OneWallRegularTwoLevelStage.elapsedTransitionFamily
    (fun t => actualFellerKMDoobKernel F R hNull hc hk t
      (fellerDoobEigenvalue (λV (n+1)) t) section6PrimalWeight)
    (section6ActualIPSDoobKernel_semigroup h j F hNull hc hk (n+1))

/-- The rank-one Vandermonde transform is exactly the scalar bottom
transition required by the multilevel source. -/
theorem section6ActualIPSDoobTransitions_rankOne (s t : ℝ≥0) :
    (section6ActualIPSDoobTransitions h j F hNull hc hk 0).kernel s t =
      scalarBottomRowKernel (F.interiorTransition R (t-s)) := by
  change actualFellerKMDoobKernel (n := 1) F R hNull hc hk (t-s)
    (fellerDoobEigenvalue (λV 1) (t-s)) section6PrimalWeight = _
  have hw : (section6PrimalWeight : GTInteriorRow I.carrier 0 → ℝ≥0∞) = fun _ => 1 := by
    funext x
    simp [section6PrimalWeight, InterlacingDiffusions.vandermonde]
  have hRate : λV 1 = 0 := by simp [vandermondeEigenvalue]
  rw [hRate, hw]
  ext x : 1
  rw [actualFellerKMDoobKernel_apply F R hNull hc hk _ 0 _ measurable_const x,
    actualFellerKMKernel_rankOne]
  simp

end Standing

end ExactSolIPS.Reuse
