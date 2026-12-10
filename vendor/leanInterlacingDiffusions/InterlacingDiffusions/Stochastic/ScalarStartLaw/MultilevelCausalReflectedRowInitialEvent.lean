module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRowLive
public import MatrixBougerol.ContinuousLocalItoLocality

/-! Compare on an eligible initial event without changing the Brownian law.
Outside the event use the reference equation itself. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.ContinuousLocalItoLocality

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u l' u' : Ω → C(ℝ≥0,ℝ)} {τ r : Ω → ℝ≥0}
  (U : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u r)
  (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l' u' τ)
  (A : Set Ω) (hA : MeasurableSet[ℱ 0] A)

include hA in
/-- Use the supplied original path and regulators on an initial event where
their bounds and contact supports match the reference walls. Elsewhere the
reference equation supplies all fields. -/
def initialEventReflectedPrefix
    (hτ : ∀ᵐ ω ∂P, ω ∈ A → τ ω ≤ r ω)
    (hL : ∀ᵐ ω ∂P, ω ∈ A → ∀ t ≤ τ ω, l' ω t ≤ U.path t ω)
    (hU : ∀ᵐ ω ∂P, ω ∈ A → ∀ t ≤ τ ω, U.path t ω ≤ u' ω t)
    (hLC : ∀ᵐ ω ∂P, ω ∈ A → ∀ᵐ t ∂(U.lowerPush ω).measure.restrict (Iic (τ ω)),
      U.path t ω = l' ω t)
    (hUC : ∀ᵐ ω ∂P, ω ∈ A → ∀ᵐ t ∂(U.upperPush ω).measure.restrict (Iic (τ ω)),
      U.path t ω = u' ω t) :
    ReflectedPrefixEquation P B hB ℱ hBa hind σ b l' u' τ := by
  classical
  let pick (F G : ℝ≥0 → Ω → ℝ) := fun t => A.piecewise (F t) (G t)
  have hAdapt {F G : ℝ≥0 → Ω → ℝ} (hF : StronglyAdapted ℱ F) (hG : StronglyAdapted ℱ G) :
      StronglyAdapted ℱ (pick F G) :=
    fun t => (hF t).piecewise (ℱ.mono bot_le _ hA) (hG t)
  have hCont {F G : ℝ≥0 → Ω → ℝ}
      (hF : ∀ᵐ ω ∂P, Continuous (fun t => F t ω)) (hG : ∀ᵐ ω ∂P, Continuous (fun t => G t ω)) :
      ∀ᵐ ω ∂P, Continuous (fun t => pick F G t ω) := by
    filter_upwards [hF,hG] with ω hf hg
    by_cases hω : ω ∈ A <;> simp_all [pick]
  let N := pick U.noise S.noise
  let hNa := hAdapt U.noise_adapted S.noise_adapted
  let hNc := hCont U.noise_continuous S.noise_continuous
  refine {
    path := pick U.path S.path
    noise := N
    drift := pick U.drift S.drift
    lowerPush := A.piecewise U.lowerPush S.lowerPush
    upperPush := A.piecewise U.upperPush S.upperPush
    adapted := hAdapt U.adapted S.adapted
    continuous_path := hCont U.continuous_path S.continuous_path
    continuous_lower := ?_
    continuous_upper := ?_
    lower_zero := ?_
    upper_zero := ?_
    regulator_adapted := ?_
    lower_bound := ?_
    upper_bound := ?_
    lower_contact := ?_
    upper_contact := ?_
    noise_adapted := hNa
    noise_continuous := hNc
    drift_adapted := hAdapt U.drift_adapted S.drift_adapted
    drift_continuous := hCont U.drift_continuous S.drift_continuous
    drift_integrable := ?_
    noise_prefix := ?_
    drift_prefix := ?_
    integral_equation := ?_ }
  · filter_upwards [U.continuous_lower,S.continuous_lower] with ω hU hS
    by_cases hω : ω ∈ A <;> simp_all [Set.piecewise]
  · filter_upwards [U.continuous_upper,S.continuous_upper] with ω hU hS
    by_cases hω : ω ∈ A <;> simp_all [Set.piecewise]
  · filter_upwards [U.lower_zero,S.lower_zero] with ω hU hS
    by_cases hω : ω ∈ A <;> simp_all [Set.piecewise]
  · filter_upwards [U.upper_zero,S.upper_zero] with ω hU hS
    by_cases hω : ω ∈ A <;> simp_all [Set.piecewise]
  · have he : (fun t ω => A.piecewise U.lowerPush S.lowerPush ω t -
        A.piecewise U.upperPush S.upperPush ω t) =
      pick (fun t ω => U.lowerPush ω t - U.upperPush ω t)
        (fun t ω => S.lowerPush ω t - S.upperPush ω t) := by
      funext t ω
      by_cases hω : ω ∈ A <;> simp [hω,pick,Set.piecewise]
    rw [he]
    exact hAdapt U.regulator_adapted S.regulator_adapted
  · filter_upwards [hL,S.lower_bound] with ω hLU hLS t ht
    by_cases hω : ω ∈ A
    · simpa [hω,pick,Set.piecewise] using hLU hω t ht
    · simpa [hω,pick,Set.piecewise] using hLS t ht
  · filter_upwards [hU,S.upper_bound] with ω hUU hUS t ht
    by_cases hω : ω ∈ A
    · simpa [hω,pick,Set.piecewise] using hUU hω t ht
    · simpa [hω,pick,Set.piecewise] using hUS t ht
  · filter_upwards [hLC,S.lower_contact] with ω hLU hLS
    by_cases hω : ω ∈ A
    · simpa [hω,pick,Set.piecewise] using hLU hω
    · simpa [hω,pick,Set.piecewise] using hLS
  · filter_upwards [hUC,S.upper_contact] with ω hUU hUS
    by_cases hω : ω ∈ A
    · simpa [hω,pick,Set.piecewise] using hUU hω
    · simpa [hω,pick,Set.piecewise] using hUS
  · filter_upwards [U.drift_integrable,S.drift_integrable] with ω hU hS s t
    by_cases hω : ω ∈ A
    · simpa [hω,pick,Set.piecewise] using hU s t
    · simpa [hω,pick,Set.piecewise] using hS s t
  · filter_upwards [hτ,U.noise_prefix,S.noise_prefix] with ω hτ hU hS t ht
    by_cases hω : ω ∈ A
    · simpa [hω,N,pick,Set.piecewise] using hU t (ht.trans (hτ hω))
    · simpa [hω,N,pick,Set.piecewise] using hS t ht
  · filter_upwards [hτ,U.drift_prefix,S.drift_prefix] with ω hτ hU hS t ht
    by_cases hω : ω ∈ A
    · simpa [hω,pick,Set.piecewise] using hU t (ht.trans (hτ hω))
    · simpa [hω,pick,Set.piecewise] using hS t ht
  · have hIL := continuousLocalIto_prefix_locality hB ℱ hBa hind N U.noise hNa U.noise_adapted hNc U.noise_continuous
    have hIR := continuousLocalIto_prefix_locality hB ℱ hBa hind N S.noise hNa S.noise_adapted hNc S.noise_continuous
    filter_upwards [hτ,U.integral_equation,S.integral_equation,hIL,hIR] with ω hτ hU hS hL hR t ht
    by_cases hω : ω ∈ A
    · have h := hL t (fun r _ => by simp [N,pick,hω]) t le_rfl
      rw [h]
      simpa [pick,Set.piecewise,hω] using hU t (ht.trans (hτ hω))
    · have h := hR t (fun r _ => by simp [N,pick,hω]) t le_rfl
      rw [h]
      simpa [pick,Set.piecewise,hω] using hS t ht

end InterlacingDiffusions.Stochastic.ScalarStartLaw
