module

public import InfiniteDyson.RegularDysonReconstruction
public import InfiniteDyson.BurgersFromCoupledLimit

/-! Conditional assembly of the unchanged Theorem B of Assiotis–Li,
arXiv:2609.26386v1. The only external inputs are finite strong existence,
Tsai's adapted regular uniqueness, and the explicit geometric gap-limit
construction from §8.3. Reciprocal renormalization, particle reconstruction,
strong measurability, finite-version transfer, and the Burgers passage are checked. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace InfiniteDyson

noncomputable section

universe u

/-- Finite strong existence for the literal finite Dyson SDE with a supplied
Brownian family and an ordered finite initial row. -/
def FiniteStrongDysonExistenceInput : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (B : Particles Ω) (β : ℝ) (a : FiniteRow),
    1 ≤ β → BrownianFamily P F B →
    ∃ X : Particles Ω,
      FiniteDysonSolution P F B β a.labels a.positions X ∧ StrongFor P B X

/-- Tsai's unshifted pathwise uniqueness in the adapted regular class.
The deterministic translation then supplies every discrepancy parameter. -/
def TsaiRegularDysonUniquenessInput : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (B : Particles Ω) (β κ ρ p : ℝ) (x : ℤ → ℝ),
    1 ≤ β → 0 < κ → κ < 1 → 0 < ρ → 1 < p →
    BrownianFamily P F B → RegularGaps κ ρ p (realGaps x) →
    ∀ Y Z : Particles Ω,
      RegularDysonSolution P F B β κ ρ p 0 x Y →
      RegularDysonSolution P F B β κ ρ p 0 x Z →
      ∀ᵐ ω ∂P, ∀ i t, Y i t ω = Z i t ω

/-- The remaining geometric construction from (8.15)–(8.17): a regular gap
carrier driven by the same adjacent Brownian increments, fixed cumulative-gap
convergence, and the uniform cumulative displacement bound. No anchor equation,
particle solution, reciprocal correction, or Burgers property is assumed. -/
def RegularGapLimitInput : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (B : Particles Ω) (β κ ρ p : ℝ)
    (x : ℤ → ℝ) (a : ℕ → FiniteRow) (XN : ℕ → Particles Ω),
    1 ≤ β → 0 < κ → κ < 1 → 0 < ρ → 1 < p →
    BrownianFamily P F B →
    RegularGaps κ ρ p (realGaps x) → RegularApproximation κ ρ p a x →
    (∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N)) →
    ∃ Y : Particles Ω,
      (∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t i => Y i t ω)) ∧
      (∀ᵐ ω ∂P, ∀ i : ℤ, ∀ t : Time,
        realGaps (fun j => Y j t ω) i = realGaps x i + (B (i + 1) t ω - B i t ω) + β / 2 *
          ∫ s in (0 : ℝ)..(t : ℝ),
            principalDrift (fun j => Y j s.toNNReal ω) (i + 1) -
              principalDrift (fun j => Y j s.toNNReal ω) i) ∧
      (∀ᵐ ω ∂P, ∀ T : Time, ∀ i : ℤ,
        TendstoUniformlyOn (fun N t => XN N i t ω - XN N 0 t ω)
          (fun t => Y i t ω - Y 0 t ω) atTop (Iic T)) ∧
      (∀ᵐ ω ∂P, ∀ T : Time, ∃ A : ℝ, 0 ≤ A ∧ ∃ M₁ : ℕ, ∀ᶠ N in atTop,
        ∀ t ≤ T, ∀ i ∈ (a N).labels, M₁ ≤ i.natAbs →
          |(XN N i t ω - XN N 0 t ω) - ((a N).positions i - (a N).positions 0)| ≤
            A * |(i : ℝ)| ^ (1 - κ))

/-- The exact Theorem B follows from its three named external inputs.
The original-filtration common localization and the Burgers brackets are derived. -/
theorem theoremB_of_finite_strong_existence_gap_limit_and_tsai_uniqueness
    (hFinite : FiniteStrongDysonExistenceInput.{u})
    (hGap : RegularGapLimitInput.{u})
    (hTsai : TsaiRegularDysonUniquenessInput.{u}) : TheoremB.{u} := by
  intro Ω m P hP F B β κ ρ p x a b reciprocalLimit hβ hκ hκ₁ hρ hp hB hx ha hb hrec
  let γ := reciprocalLimit - limUnder atTop (labelReciprocal b x)
  change (∀ b', AdmissibleLabelCutoff b' a x → HasReciprocalDiscrepancy b' a x γ) ∧
    (∃ XN : ℕ → Particles Ω, ∀ N,
      FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N) ∧
      StrongFor P B (XN N)) ∧
    ∃ X : Particles Ω, ∃ U : Time → Ω → ℂ → ℂ,
      RegularDysonSolution P F B β κ ρ p γ x X ∧ StrongFor P B X ∧
      (∀ Y : Particles Ω, RegularDysonSolution P F B β κ ρ p γ x Y →
        ∀ᵐ ω ∂P, ∀ i t, Y i t ω = X i t ω) ∧
      (∀ YN : ℕ → Particles Ω, (∀ N,
        FiniteDysonSolution P F B β (a N).labels (a N).positions (YN N)) →
        CoupledLimit P a YN X γ) ∧
      BurgersEquation P F β γ X U
  have hdisc : ∀ b', AdmissibleLabelCutoff b' a x → HasReciprocalDiscrepancy b' a x γ :=
    hx.reciprocal_discrepancy_all_cutoffs hκ hρ ha hb hrec
  choose XN hXN using fun N => hFinite P F B β (a N) hβ hB
  have hfinite (N : ℕ) := (hXN N).1
  have hstrong (N : ℕ) := (hXN N).2
  obtain ⟨Y, hreg, hgapEq, hgaplim, hdisplace⟩ :=
    hGap P F B β κ ρ p x a XN hβ hκ hκ₁ hρ hp hB hx ha hfinite
  obtain ⟨hsol, hStrong, hCoupled, _⟩ :=
    regularDyson_reconstruction_of_original_reciprocal_and_gap_inputs hB hfinite hstrong
      hx ha hb hrec hκ hκ₁ hρ hreg hgapEq hgaplim hdisplace
  obtain ⟨X, U, hX, hXs, _, hlim, hBurg⟩ :=
    hsol.exists_burgersEquation_of_coupledLimit hStrong (by linarith : 0 ≤ p) hx hB
      hfinite hCoupled hκ hρ
  refine ⟨hdisc, ⟨XN, hXN⟩, X, U, hX, hXs, ?_, ?_, hBurg⟩
  · intro Z hZ
    exact regularDyson_shifted_unique_of_unshifted_unique
      (hTsai P F B β κ ρ p x hβ hκ hκ₁ hρ hp hB hx) γ hZ hX
  · intro YN hYN
    exact hlim.of_finiteDyson_versions (by linarith : 0 ≤ β) ha.1 hfinite hYN

end
end InfiniteDyson
