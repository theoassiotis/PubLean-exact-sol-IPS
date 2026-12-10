import Section6ArrayProjection
import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureIto
import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobCanonicalPrefix

/-! The original projected moving-wall equations under a change of
initial probability. Their paths and regulators are retained on each fibre. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

section Fibre

variable {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 mΩ}
  {B : ∀ k, Fin (k+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ k i, IsBrownianReal (B k i) μ}
  {hBa : ∀ k i, StronglyAdapted F (B k i)}
  {hind : ∀ k i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B k i t ω - B k i s ω) inferInstance) (F s) μ}
  {X LP UP : ∀ k, ℝ≥0 → Ω → GTPhysicalRow k}
  {n : ℕ} {a : ℝ → ℝ} {b : Fin (n+1) → ℝ → ℝ} {d : Direction}

set_option maxHeartbeats 1300000 in
/-- Transfer the same moving-wall stochastic integrals to a conditional
Brownian fibre and then complete that fibre. Integer caps suffice to
keep one full set of initial parameters for every real time bound. -/
theorem section6ProjectedPrefix_on_initialFibre
    (ν : Measure A) [IsProbabilityMeasure ν] (J : Kernel A Ω) [IsMarkovKernel J]
    (hMix : μ = J ∘ₘ ν)
    (hPrefix : ∀ T : ℝ≥0, Section6ProjectedPrefix (hB := hB) (hBa := hBa) (hind := hind)
      X LP UP a b d (fun _ => T)) :
    ∀ᵐ x ∂ν, ∀ (hBx : ∀ k i, IsBrownianReal (B k i) (J x))
      (hindx : ∀ k i s t, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω => B k i t ω - B k i s ω) inferInstance) (F s) (J x)),
      letI : IsProbabilityMeasure (J x).completion := completion_probability (J x)
      ∀ T : ℝ≥0, Section6ProjectedPrefix
        (hB := fun k i => completedPrefixDriver_isBrownian (hBx k i) (hBa k i))
        (hBa := fun k i => completedPrefixFiltration_adapted (P := J x) (hBa k i))
        (hind := fun k i => completedPrefixDriver_increment_indep (hindx k i))
        (fun k t ω => X k t ω) (fun k t ω => LP k t ω) (fun k t ω => UP k t ω) a b d (fun _ => T) := by
  let lift {p : Ω → Prop} (hp : ∀ᵐ ω ∂μ, p ω) : ∀ᵐ x ∂ν, ∀ᵐ ω ∂J x, p ω :=
    Measure.ae_ae_of_ae_comp (hMix ▸ hp)
  simp only [Section6ProjectedPrefix] at hPrefix ⊢
  choose lo hi S hRead hBase hWall using fun (k : ℕ) => hPrefix (k : ℝ≥0)
  have hEq := ae_all_iff.mpr fun k : ℕ => ae_all_iff.mpr fun i : Fin (n+1) =>
    (S k i).exists_on_initialMixture_fibre ν J hMix
  filter_upwards [hEq, ae_all_iff.mpr (fun k => lift (hRead k)),
    ae_all_iff.mpr (fun k => lift (hBase k)), ae_all_iff.mpr (fun k => lift (hWall k))]
    with x hEqx hReadx hBasex hWallx hBx hindx T
  obtain ⟨k, hk⟩ := exists_nat_ge T
  choose U hU using fun i => hEqx k i (hBx i.val (section6CornerSlot d i.val))
    (hindx i.val (section6CornerSlot d i.val))
  let short (i : Fin (n+1)) := (U i).restrictPrefix (fun _ => T) (ae_of_all _ fun _ => hk)
    (lo k i) (hi k i) (ae_of_all _ fun _ _ _ => rfl) (ae_of_all _ fun _ _ _ => rfl)
  refine ⟨lo k, hi k, fun i => (short i).complete, ?_, ?_, ?_⟩
  · filter_upwards [hReadx k] with ω h t ht i
    change (U i).path t ω = _ ∧ (U i).lowerPush ω t = _ ∧ (U i).upperPush ω t = _
    simpa only [(hU i).1, (hU i).2.1, (hU i).2.2.1] using h t (ht.trans hk) i
  · filter_upwards [hBasex k] with ω h t ht
    change (U 0).path t ω ≠ lo k 0 ω t ∧ (U 0).path t ω ≠ hi k 0 ω t
    simpa only [(hU 0).1] using h t (ht.trans hk)
  · filter_upwards [hWallx k] with ω h t ht i
    cases d <;> simpa only [short, ReflectedPrefixEquation.complete,
      ReflectedPrefixEquation.restrictPrefix, ReflectedPrefixEquation.restrictPrefixOfContact,
      (hU i.castSucc).1, (hU i.succ).1] using h t (ht.trans hk) i

end Fibre

end ExactSolIPS.Reuse
