module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelDisplacementTails
public import InterlacingDiffusions.Analysis.ScalarSeparatedEstimates
import Mathlib.Tactic

/-! Transfer of the separated mass estimate to the actual positive-time
Lebesgue density using the local derivative envelope. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk

/-- The canonical density has the actual separated mass at each start and
every positive deterministic observation time. -/
theorem actualLifetimeRegularDensity_integral_eq_kernel_real
    {t : ℝ≥0} (ht : 0 < t) (x : I) {D : Set ℝ} (hD : MeasurableSet D) :
    (∫ y in D, p t x.val y) = (F.kernel R (x,t)).real D := by
  have H := actualLifetimeRegularDensity_properties F R hNull hc hk ht
  rw [measureReal_def,(H.1 x).2,withDensity_apply _ hD,
    ← ofReal_integral_eq_lintegral_ofReal ((H.1 x).1.integrableOn)
      (ae_of_all _ (H.2.1 x)),ENNReal.toReal_ofReal (integral_nonneg (H.2.1 x))]

/-- Pointwise separation for the actual density from compact displacement
tails and any polynomial terminal Lipschitz estimate on the containing
interval. The output holds for every integer order at once. -/
theorem actualLifetimeRegularDensity_separated_le_pow_of_terminal_lipschitz
    {A Z L v w U ε ρ B₀ : ℝ} (hAZ : A ≤ Z) (hK : Icc A Z ⊆ I)
    (hLv : L ≤ v) (hwU : w+ρ ≤ U) (hρ : 0 < ρ) (hρε : ρ ≤ ε) (hB₀ : 0 ≤ B₀)
    (d : ℕ) (hLip : ∀ (t : ℝ≥0), 0 < t → t ≤ 1 → ∀ (x : I), x.val ∈ Icc A Z →
      ∀ y ∈ Icc L U, ∀ z ∈ Icc L U, |p t x.val z-p t x.val y| ≤ (B₀/(t:ℝ)^d)*|z-y|) :
    ∃ M : ℕ → ℝ, (∀ m, 0 ≤ M m) ∧ ∀ m, ∀ (t : ℝ≥0), 0 < t → t ≤ 1 →
      ∀ (x : I), x.val ∈ Icc A Z → ∀ y ∈ Icc v w,
      2*ε ≤ |y-x.val| → p t x.val y ≤ M m*(t:ℝ)^m := by
  obtain ⟨C,hC,hTail⟩ := F.kernel_displacement_tail_le_pow R hAZ hK (hρ.trans_le hρε)
  let X := {x : I // x.val ∈ Icc A Z}
  let coord : X → ℝ := fun x => x.val.val
  let K (t : ℝ≥0) (x : X) := p t x.val.val
  have hInt (t : ℝ≥0) (ht : 0 < t) (x : X) : Integrable (K t x) volume :=
    ((actualLifetimeRegularDensity_properties F R hNull hc hk ht).1 x.val).1
  have hPos (t : ℝ≥0) (ht : 0 < t) (x : X) (y : ℝ) : 0 ≤ K t x y :=
    (actualLifetimeRegularDensity_properties F R hNull hc hk ht).2.1 x.val y
  have hLip' (t : ℝ≥0) (ht : 0 < t) (ht₁ : t ≤ 1) (x : X) (y : ℝ) (hy : y ∈ Icc L U)
      (z : ℝ) (hz : z ∈ Icc L U) :
      |K t x z-K t x y| ≤ (B₀/(t:ℝ)^d)*|z-y| :=
    hLip t ht ht₁ x.val x.property y hy z hz
  have hTail' (m : ℕ) (t : ℝ≥0) (ht : 0 < t) (_ : t ≤ 1) (x : X) :
      (∫ y in {y : ℝ | ε ≤ |y-coord x|}, K t x y) ≤ C m*(t:ℝ)^m := by
    have hD : MeasurableSet {y : ℝ | ε ≤ |y-coord x|} :=
      measurableSet_le measurable_const (by fun_prop)
    rw [actualLifetimeRegularDensity_integral_eq_kernel_real F R hNull hc hk ht x.val hD]
    exact hTail x.val x.property m t
  obtain ⟨M,hM,hBound⟩ := Analysis.separated_density_le_pow_of_mass coord K
    hLv hwU hρ hρε hB₀ d C hC hInt hPos hLip' hTail'
  exact ⟨M,hM,fun m t ht ht₁ x hx y hy hsep => hBound m t ht ht₁ ⟨x,hx⟩ y hy hsep⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
