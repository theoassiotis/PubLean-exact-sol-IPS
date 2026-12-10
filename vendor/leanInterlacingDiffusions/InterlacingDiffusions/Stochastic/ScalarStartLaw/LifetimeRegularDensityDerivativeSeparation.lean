module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularSecondDerivative
public import InterlacingDiffusions.Analysis.ScalarSeparatedEstimates
public import InterlacingDiffusions.Analysis.ScalarScaleDerivativePDE
import Mathlib.Tactic

/-! Arbitrary-order separation of the actual first spatial derivative and
the C-block entry, from polynomial envelopes for second derivatives. -/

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

/-- A polynomial second-derivative bound and arbitrary-order value decay
for the actual density on a containing interval imply the corresponding
arbitrary-order decay for the first starting-point derivative. -/
theorem actualLifetimeRegularDensity_startDeriv_separated_le_pow_of_bounds
    {K : Set ℝ} {L v w U ε ρ B₀ : ℝ} (hJ : Icc L U ⊆ I)
    (hLv : L ≤ v) (hwU : w+ρ ≤ U) (hρ : 0 < ρ) (hρε : ρ ≤ ε) (hB₀ : 0 ≤ B₀)
    (d : ℕ) (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (hValue : ∀ m, ∀ (t : ℝ≥0), 0 < t → t ≤ 1 → ∀ (y : I), y.val ∈ K →
      ∀ x ∈ Icc L U, ε ≤ |x-y.val| → |p t x y.val| ≤ C m*(t:ℝ)^m)
    (hSecond : ∀ (t : ℝ≥0), 0 < t → t ≤ 1 → ∀ (y : I), y.val ∈ K →
      ∀ x ∈ Icc L U, |deriv (deriv (fun z => p t z y.val)) x| ≤ B₀/(t:ℝ)^d) :
    ∃ M : ℕ → ℝ, (∀ m, 0 ≤ M m) ∧ ∀ m, ∀ (t : ℝ≥0), 0 < t → t ≤ 1 →
      ∀ (y : I), y.val ∈ K → ∀ x ∈ Icc v w, 2*ε ≤ |x-y.val| →
      |deriv (fun z => p t z y.val) x| ≤ M m*(t:ℝ)^m := by
  let X := {y : I // y.val ∈ K}
  let ξ (y : X) := y.val.val
  let f (t : ℝ≥0) (y : X) (x : ℝ) := p t x y.val.val
  have hCont (t : ℝ≥0) (ht : 0 < t) (_ : t ≤ 1) (y : X) : ContinuousOn (f t y) (Icc L U) :=
    ((actualLifetimeRegularDensity_start_contDiffOn_two F R hNull hc hk ht y.val).continuousOn).mono hJ
  have hDiff (t : ℝ≥0) (ht : 0 < t) (_ : t ≤ 1) (y : X) : DifferentiableOn ℝ (f t y) (Icc L U) := by
    exact ((actualLifetimeRegularDensity_start_contDiffOn_two F R hNull hc hk ht y.val).differentiableOn
      (by norm_num)).mono hJ
  have hLip (t : ℝ≥0) (ht : 0 < t) (ht₁ : t ≤ 1) (y : X) :
      ∀ x ∈ Icc L U, ∀ z ∈ Icc L U,
      |deriv (f t y) z-deriv (f t y) x| ≤ (B₀/(t:ℝ)^d)*|z-x| :=
    actualLifetimeRegularDensity_startDeriv_lipschitz_of_second_bound F R hNull hc hk hJ ht y.val
      (hSecond t ht ht₁ y.val y.property)
  obtain ⟨M,hM,hDecay⟩ := Analysis.separated_deriv_le_pow_of_values ξ f
    hLv hwU hρ hρε hB₀ d C hC hCont hDiff hLip
    (fun m t ht ht₁ y x hx hSep => hValue m t ht ht₁ y.val y.property x hx hSep)
  exact ⟨M,hM,fun m t ht ht₁ y hy x hx hSep => hDecay m t ht ht₁ ⟨y,hy⟩ x hx hSep⟩

/-- The reciprocal dual speed in the source C entry is bounded on
compact interior starting intervals and preserves every order of
separated decay of the literal first derivative. -/
theorem actualLifetimeRegularDensity_cEntry_separated_le_pow_of_startDeriv
    {K : Set ℝ} {v w ε : ℝ} (hJ : Icc v w ⊆ I)
    (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (hDeriv : ∀ m, ∀ (t : ℝ≥0), 0 < t → t ≤ 1 → ∀ (y : I), y.val ∈ K →
      ∀ x ∈ Icc v w, ε ≤ |x-y.val| →
      |deriv (fun z => p t z y.val) x| ≤ C m*(t:ℝ)^m) :
    ∃ M : ℕ → ℝ, (∀ m, 0 ≤ M m) ∧ ∀ m, ∀ (t : ℝ≥0), 0 < t → t ≤ 1 →
      ∀ (y : I), y.val ∈ K → ∀ x ∈ Icc v w, ε ≤ |x-y.val| →
      |scalarBlockCEntry a b c k (fun (s z : ℝ) => p s.toNNReal z y.val) t x| ≤ M m*(t:ℝ)^m := by
  let σ := scalarScaleDensity a b c k
  have hCont : ContinuousOn (fun x => (σ x)⁻¹) (Icc v w) :=
    ((R.scaleDensity_continuousOn hc k).mono hJ).inv₀
      (fun x _ => (scalarScaleDensity_pos a b c hk x).ne')
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  let D₀ := max D 0
  have hD₀ : 0 ≤ D₀ := le_max_right _ _
  refine ⟨fun m => D₀*C m,fun m => mul_nonneg hD₀ (hC m),?_⟩
  intro m t ht ht₁ y hy x hx hSep
  have hCoeff : |(σ x)⁻¹| ≤ D₀ := (hD x hx).trans (le_max_left _ _)
  unfold scalarBlockCEntry
  simp only [Real.toNNReal_coe,abs_mul,abs_neg]
  rw [mul_assoc]
  exact mul_le_mul hCoeff (hDeriv m t ht ht₁ y hy x hx hSep) (abs_nonneg _) hD₀

end InterlacingDiffusions.Stochastic.ScalarStartLaw
