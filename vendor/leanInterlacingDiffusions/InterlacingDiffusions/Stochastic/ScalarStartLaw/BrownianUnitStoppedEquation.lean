module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayUnitEquation

/-! The unit-coefficient Brownian equation on the original random prefix. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}

local notation "U" => (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ))

private theorem ae_ito_one_eq_driver :
    ∀ᵐ ω ∂P, ∀ t,
      continuousLocalIto hB ℱ hBa hind U (fun _ => stronglyMeasurable_const)
        (Eventually.of_forall fun _ => continuous_const) t ω = B t ω := by
  let hUa : StronglyAdapted ℱ U := fun _ => stronglyMeasurable_const
  let hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) := Eventually.of_forall fun _ => continuous_const
  let J := continuousLocalIto hB ℱ hBa hind U hUa hUc
  have hJ := continuousLocalIto_spec hB ℱ hBa hind U hUa hUc
  have h0 := continuousLocalIto_zero_time hB ℱ hBa hind U hUa hUc
  let S (T : ℝ≥0) : UnreflectedPrefixEquation P B hB ℱ hBa hind
      (fun _ => 1) fullLineBrownianB (fun _ => T) :=
    { path := J
      noise := U
      drift := fun _ _ => 0
      adapted := hJ.1
      continuous_path := hJ.2.1
      noise_adapted := hUa
      noise_continuous := hUc
      drift_adapted := fun _ => stronglyMeasurable_const
      drift_continuous := Eventually.of_forall fun _ => continuous_const
      drift_integrable := Eventually.of_forall fun _ _ _ => intervalIntegrable_const
      noise_prefix := Eventually.of_forall fun _ _ _ => rfl
      drift_prefix := Eventually.of_forall fun _ _ _ => rfl
      integral_equation := h0.mono fun ω hω t _ => by
        change J t ω - J 0 ω - (∫ r in Ioc (0 : ℝ) (t : ℝ), (0 : ℝ)) = J t ω
        change J 0 ω = 0 at hω
        rw [hω,integral_zero,sub_zero,sub_zero] }
  filter_upwards [h0,ae_all_iff.mpr (fun m : ℕ =>
    UnreflectedPrefixEquation.ae_unit_brownian_eq (S m) (fun _ => rfl))]
    with ω hω hS t
  obtain ⟨m,hm⟩ := exists_nat_ge t
  have h := hS m t hm
  change J 0 ω = 0 at hω
  change J t ω = J 0 ω + B t ω at h
  simpa only [hω,zero_add] using h

/-- Unit noise and zero drift give the additive Brownian readout all the
way to each sample's actual prefix time. -/
theorem UnreflectedPrefixEquation.ae_unit_brownian_eq_random
    {σ : ℝ → ℝ} {T : Ω → ℝ≥0}
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind σ fullLineBrownianB T)
    (hσ : ∀ x, σ x = 1) :
    ∀ᵐ ω ∂P, ∀ t ≤ T ω, S.path t ω = S.path 0 ω + B t ω := by
  let hUa : StronglyAdapted ℱ U := fun _ => stronglyMeasurable_const
  let hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) := Eventually.of_forall fun _ => continuous_const
  have hLoc := MatrixBougerol.ContinuousLocalItoLocality.continuousLocalIto_prefix_locality
    hB ℱ hBa hind S.noise U S.noise_adapted hUa S.noise_continuous hUc
  filter_upwards [hLoc,ae_ito_one_eq_driver (hB := hB) (hBa := hBa) (hind := hind),
    S.noise_prefix,S.drift_prefix,S.integral_equation] with ω hL hI hN hD hEquation t ht
  have hNoise (s : ℝ≥0) (hs : s ≤ T ω) : S.noise s ω = U s ω := (hN s hs).trans (hσ _)
  have hJ := (hL (T ω) hNoise t ht).trans (hI t)
  have hDrift : (∫ r in Ioc (0 : ℝ) (t : ℝ), S.drift r.toNNReal ω) = 0 := by
    calc
      _ = ∫ r in Ioc (0 : ℝ) (t : ℝ), (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
        exact hD _ (hrt.trans ht)
      _ = 0 := integral_zero _ _
  have h := hEquation t ht
  rw [hJ,hDrift] at h
  linarith

/-- The constructed full-line scalar lifetime path is the original driver
plus the given start, simultaneously at every time. -/
theorem ScalarInteriorFamily.ae_fullLineBrownian_path_eq {x : ℝ} {E : ScalarInteriorExhaustion univ x}
    (F : ScalarInteriorFamily P B hB ℱ hBa hind fullLineBrownianA fullLineBrownianB E) :
    ∀ᵐ ω ∂P, F.lifetime ω = ⊤ ∧ ∀ t, F.path t ω = x + B t ω := by
  have hLife := F.lifetime_eq_top_ae_of_both_fellerSigma_eq_top fullLineBrownianR
    (mem_univ (0 : ℝ)) (show (0 : ℝ) < 1 from one_pos) (mem_univ (0 : ℝ))
    fullLineBrownian_lowerSigma fullLineBrownian_upperSigma
  have hLocal (j : ℕ) := UnreflectedPrefixEquation.ae_unit_brownian_eq_random
    ((F.prefix_data j).toUnreflected (F.noise_cap j) (F.noise_bound j))
    (fun _ => by norm_num [fullLineBrownianA])
  filter_upwards [hLife,F.path_prefix,ae_all_iff.mpr hLocal] with ω hL hp hEq
  refine ⟨hL,fun t => ?_⟩
  obtain ⟨j,hj⟩ := (F.clock_lt_lifetime_coverage ω t).mp (hL ▸ WithTop.coe_lt_top t)
  rw [hp j t hj.le]
  have h := hEq j t hj.le
  change (F.prefix_data j).path t ω = (F.prefix_data j).path 0 ω + B t ω at h
  rw [(F.prefix_data j).initial ω] at h
  exact h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
