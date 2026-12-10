module

public import InterlacingDiffusions.Reflection.PrefixRegulators
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeConsistency

/-! Two genuine compact equations that have been put on common walls
agree on the path and on both actual local regulators. The wall
restriction can replace any inactive artificial walls. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u : Ω → C(ℝ≥0, ℝ)} {q : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- Actual finite-prefix Yamada–Watanabe uniqueness with individual
regulators, directly for contact equations on the same stopped walls. -/
theorem ReflectedPrefixEquation.path_push_unique_of_contact
    (S R : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u (boundedClosedExitTime q T))
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    {D : Set ℝ} {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, S.path t ω ∈ D)
    (hRD : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, R.path t ω ∈ D)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D) (h₀ : S.path 0 =ᵐ[P] R.path 0)
    (hsep : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, l ω t < u ω t) :
    ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω,
      S.path t ω = R.path t ω ∧
        S.lowerPush ω t = R.lowerPush ω t ∧ S.upperPush ω t = R.upperPush ω t := by
  have hPath := S.pathwise_unique R hqa hqc (hρ.testFamilyOn σ D K hnoise) hSD hRD L hb h₀
  have hNet := S.regulator_net_eq_on_prefix R hPath
  filter_upwards [hPath,hNet,hsep,S.continuous_path,R.continuous_path,
    S.continuous_lower,S.continuous_upper,R.continuous_lower,R.continuous_upper,
    S.lower_zero,S.upper_zero,R.lower_zero,R.upper_zero,
    S.lower_bound,S.upper_bound,R.lower_bound,R.upper_bound,
    S.lower_contact,S.upper_contact,R.lower_contact,R.upper_contact]
    with ω hp hn hsepω hSc hRc hSLc hSUc hRLc hRUc hSL₀ hSU₀ hRL₀ hRU₀
      hSL hSU hRL hRU hSCL hSCU hRCL hRCU
  have h := Reflection.regulators_eq_on_prefix_of_path_net_contact
    ⟨fun t => S.path t ω,hSc⟩ ⟨fun t => R.path t ω,hRc⟩ (l ω) (u ω)
    (S.lowerPush ω) (S.upperPush ω) (R.lowerPush ω) (R.upperPush ω)
    (boundedClosedExitTime q T ω) hSLc hSUc hRLc hRUc hSL₀ hSU₀ hRL₀ hRU₀
    hSL hSU hRL hRU hSCL hSCU hRCL hRCU hsepω hp hn
  exact fun t ht => ⟨hp t ht,h t ht⟩

end InterlacingDiffusions.Stochastic
