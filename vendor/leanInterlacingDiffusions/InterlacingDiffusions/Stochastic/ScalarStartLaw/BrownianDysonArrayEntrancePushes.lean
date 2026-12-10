module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntranceRestartSurvival
public import InterlacingDiffusions.Stochastic.OneWallGlobalStieltjes

/-! Recover the actual positive-time Stieltjes pushes of the Brownian array
from its checked compact-prefix equations. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Reflection InterlacingDiffusions.Multilevel

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem regular_of_stieltjes_prefixes (K : ℝ≥0 → ℝ)
    (R : ℕ → StieltjesFunction ℝ≥0) (hC : ∀ j, Continuous (R j))
    (hZ : ∀ j, R j 0 = 0) (hEq : ∀ j t, t ≤ prefixTime j → R j t = K t) :
    Continuous K ∧ Monotone K ∧ K 0 = 0 := by
  have he : K = patchPrefixes (fun j => R j) :=
    funext fun t => (hEq ⌈t⌉₊ t (le_prefixTime_ceil t)).symm
  have hCons (j k : ℕ) (t : ℝ≥0) (hj : t ≤ prefixTime j) (hk : t ≤ prefixTime k) : R j t = R k t :=
    (hEq j t hj).trans (hEq k t hk).symm
  have h0 : K 0 = 0 := (hEq 0 0 bot_le).symm.trans (hZ 0)
  refine ⟨?_,?_,h0⟩ <;> rw [he]
  · exact continuous_patchPrefixes _ hC hCons
  · exact monotone_patchPrefixes _ (fun j => (R j).mono) hCons

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ} {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i s ω) inferInstance) (ℱ s) μ}
  {ξ : ∀ n, Ω → GTInteriorRow (univ : Set ℝ) n} {N : ℕ}
  {ν : Measure (GTInteriorRow (univ : Set ℝ) N)}

/-- Continuous increasing versions of both actual pushes of an upper
coordinate. Their net regains the adaptedness of the prefix equations. -/
structure BrownianGTStieltjesPushReadout (G : BrownianGTArrayOnBasis (B := B) hB hBa hind ξ N ν)
    (n : ℕ) (i : Fin (n+2)) where
  lower : Ω → StieltjesFunction ℝ≥0
  upper : Ω → StieltjesFunction ℝ≥0
  continuous_lower : ∀ ω, Continuous (lower ω)
  continuous_upper : ∀ ω, Continuous (upper ω)
  lower_zero : ∀ ω, lower ω 0 = 0
  upper_zero : ∀ ω, upper ω 0 = 0
  net_adapted : StronglyAdapted ℱ (fun t ω => lower ω t - upper ω t)
  readout : ∀ᵐ ω ∂μ, ∀ t, lower ω t = (G.ref (n+1)).lowerPush t ω i ∧
    upper ω t = (G.ref (n+1)).upperPush t ω i

/-- A single pair of versions agrees with the actual reference pushes
simultaneously at all times, using only the checked deterministic prefixes. -/
theorem BrownianGTArrayOnBasis.exists_stieltjesPushReadout
    (G : BrownianGTArrayOnBasis (B := B) hB hBa hind ξ N ν)
    (n : ℕ) (hn : n < N) (i : Fin (n+2))
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A) :
    Nonempty (BrownianGTStieltjesPushReadout G n i) := by
  let S (t : ℝ≥0) := (G.upper_equation n hn t).some
  let L (ω : Ω) := continuousMonotoneStieltjes (fun t => (G.ref (n+1)).lowerPush t ω i)
  let U (ω : Ω) := continuousMonotoneStieltjes (fun t => (G.ref (n+1)).upperPush t ω i)
  have hStage (m : ℕ) : ∀ᵐ ω ∂μ,
      Continuous ((S (prefixTime m)).equation i |>.lowerPush ω) ∧
      Continuous ((S (prefixTime m)).equation i |>.upperPush ω) ∧
      ((S (prefixTime m)).equation i).lowerPush ω 0 = 0 ∧
      ((S (prefixTime m)).equation i).upperPush ω 0 = 0 ∧
      ∀ t ≤ prefixTime m,
        ((S (prefixTime m)).equation i).lowerPush ω t = (G.ref (n+1)).lowerPush t ω i ∧
        ((S (prefixTime m)).equation i).upperPush ω t = (G.ref (n+1)).upperPush t ω i := by
    let R := (S (prefixTime m)).equation i
    filter_upwards [R.continuous_lower,R.continuous_upper,R.lower_zero,R.upper_zero,(S (prefixTime m)).readout]
      with ω hL hU hZL hZU hRead
    exact ⟨hL,hU,hZL,hZU,fun t ht => (hRead t ht i).2⟩
  have hRead : ∀ᵐ ω ∂μ, ∀ t, L ω t = (G.ref (n+1)).lowerPush t ω i ∧
      U ω t = (G.ref (n+1)).upperPush t ω i := by
    filter_upwards [ae_all_iff.mpr hStage] with ω hω t
    have hL := regular_of_stieltjes_prefixes (fun r => (G.ref (n+1)).lowerPush r ω i)
      (fun m => ((S (prefixTime m)).equation i).lowerPush ω)
      (fun m => (hω m).1) (fun m => (hω m).2.2.1) (fun m r hr => ((hω m).2.2.2.2 r hr).1)
    have hU := regular_of_stieltjes_prefixes (fun r => (G.ref (n+1)).upperPush r ω i)
      (fun m => ((S (prefixTime m)).equation i).upperPush ω)
      (fun m => (hω m).2.1) (fun m => (hω m).2.2.2.1) (fun m r hr => ((hω m).2.2.2.2 r hr).2)
    exact ⟨continuousMonotoneStieltjes_apply_of_regular _ hL t,
      continuousMonotoneStieltjes_apply_of_regular _ hU t⟩
  have hNet : StronglyAdapted ℱ (fun t ω => L ω t - U ω t) := by
    let Y (t : ℝ≥0) (ω : Ω) := ((S t).equation i).lowerPush ω t - ((S t).equation i).upperPush ω t
    have hYa : Adapted ℱ Y := fun t => (((S t).equation i).regulator_adapted t).measurable
    refine (adapted_of_ae_eq_with_initial_nulls hYa (fun t => ?_) hNull).stronglyAdapted
    filter_upwards [hRead,(S t).readout] with ω hω hS
    rw [(hω t).1,(hω t).2,← (hS t le_rfl i).2.1,← (hS t le_rfl i).2.2]
  exact ⟨⟨L,U,fun _ => continuous_continuousMonotoneStieltjes _,
    fun _ => continuous_continuousMonotoneStieltjes _,fun _ => continuousMonotoneStieltjes_zero _,
    fun _ => continuousMonotoneStieltjes_zero _,hNet,hRead⟩⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
