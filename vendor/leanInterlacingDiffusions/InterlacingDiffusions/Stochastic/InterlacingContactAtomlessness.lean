module

public import InterlacingDiffusions.Stochastic.MovingWallContactAtomlessness
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorSourceRankEquivalences

/-! Finite and countable assembly of the deterministic-time live
moving-wall non-contact result. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

section Pair

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B C : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {hC : IsBrownianReal C P}
  {ℱ : Filtration ℝ≥0 m} {hBa : StronglyAdapted ℱ B} {hCa : StronglyAdapted ℱ C}
  {hindB : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {hindC : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => C t ω - C s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {κ : Ω → ℝ≥0} {lower upper : Ω → C(ℝ≥0,ℝ)}
  (S : ReflectedPrefixEquation P B hB ℱ hBa hindB (fun z => Real.sqrt (2*a z)) b lower upper κ)
  (Y : UnreflectedPrefixEquation P C hC ℱ hCa hindC (fun z => Real.sqrt (2*a z))
    (fun z => deriv a z-b z) κ)
  (hInd : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)
  {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
  {c l u : ℝ} (hc : c ∈ I) (hlu : l < u) (hI : Icc l u ⊆ I)
  (hX : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, S.path s ω ∈ Icc l u)
  (hY : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, Y.path s ω ∈ Icc l u)
  {t : ℝ≥0} (ht : 0 < t)

include hInd R hc hlu hI hX hY ht in
theorem ReflectedPrefixEquation.fixedTime_movingLower_lt_of_regular
    (hWall : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, lower ω s = Y.path s ω) :
    ∀ᵐ ω ∂P, t ≤ κ ω → lower ω t < upper ω t → Y.path t ω < S.path t ω := by
  have hNull := (S.fixedTime_dualWallContact_null_of_regular Y hInd R hc hlu hI hX hY ht).1
    (hWall.mono fun _ h s hs _ => h s hs)
  have hAE : ∀ᵐ ω ∂P, ¬(t ≤ κ ω ∧ t ≤ κ ω ∧ lower ω t < upper ω t ∧ S.path t ω = Y.path t ω) :=
    ae_iff.mpr (by simpa only [not_not] using hNull)
  filter_upwards [hAE,hWall,S.lower_bound] with ω hω hW hL htω hsep
  exact lt_of_le_of_ne ((hW t htω) ▸ hL t htω) (fun he => hω ⟨htω,htω,hsep,he.symm⟩)

include hInd R hc hlu hI hX hY ht in
theorem ReflectedPrefixEquation.fixedTime_lt_movingUpper_of_regular
    (hWall : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, upper ω s = Y.path s ω) :
    ∀ᵐ ω ∂P, t ≤ κ ω → lower ω t < upper ω t → S.path t ω < Y.path t ω := by
  have hNull := (S.fixedTime_dualWallContact_null_of_regular Y hInd R hc hlu hI hX hY ht).2
    (hWall.mono fun _ h s hs _ => h s hs)
  have hAE : ∀ᵐ ω ∂P, ¬(t ≤ κ ω ∧ t ≤ κ ω ∧ lower ω t < upper ω t ∧ S.path t ω = Y.path t ω) :=
    ae_iff.mpr (by simpa only [not_not] using hNull)
  filter_upwards [hAE,hWall,S.upper_bound] with ω hω hW hU htω hsep
  exact lt_of_le_of_ne ((hW t htω) ▸ hU t htω) (fun he => hω ⟨htω,htω,hsep,he⟩)

end Pair

/-- All specified moving-wall incidences are strict at a fixed positive
time on the common surviving compact prefix. -/
theorem ae_strict_movingWall_incidence_of_regular
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ι ι' : Type*} [Countable ι] [Countable ι']
    {BX : ι → ℝ≥0 → Ω → ℝ} {hBX : ∀ i, IsBrownianReal (BX i) P}
    {BY : ι' → ℝ≥0 → Ω → ℝ} {hBY : ∀ j, IsBrownianReal (BY j) P}
    {ℱ : Filtration ℝ≥0 m}
    {hBaX : ∀ i, StronglyAdapted ℱ (BX i)} {hBaY : ∀ j, StronglyAdapted ℱ (BY j)}
    {hindX : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => BX i t ω - BX i s ω) inferInstance) (ℱ s) P}
    {hindY : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => BY j t ω - BY j s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {κ : Ω → ℝ≥0} {lower upper : ι → Ω → C(ℝ≥0,ℝ)}
    (X : ∀ i, ReflectedPrefixEquation P (BX i) (hBX i) ℱ (hBaX i) (hindX i)
      (fun z => Real.sqrt (2*a z)) b (lower i) (upper i) κ)
    (Y : ∀ j, UnreflectedPrefixEquation P (BY j) (hBY j) ℱ (hBaY j) (hindY j)
      (fun z => Real.sqrt (2*a z)) (fun z => deriv a z-b z) κ)
    (hInd : ∀ i j, IndepFun (fun ω s => BX i s ω) (fun ω s => BY j s ω) P)
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c l u : ℝ} (hc : c ∈ I) (hlu : l < u) (hI : Icc l u ⊆ I)
    (hX : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ κ ω, (X i).path s ω ∈ Icc l u)
    (hY : ∀ j, ∀ᵐ ω ∂P, ∀ s ≤ κ ω, (Y j).path s ω ∈ Icc l u)
    {t : ℝ≥0} (ht : 0 < t)
    (hSep : ∀ᵐ ω ∂P, t ≤ κ ω → ∀ i, lower i ω t < upper i ω t)
    (lowerIncidence upperIncidence : ι → ι' → Prop)
    (hL : ∀ i j, lowerIncidence i j → ∀ᵐ ω ∂P, ∀ s ≤ κ ω, lower i ω s = (Y j).path s ω)
    (hU : ∀ i j, upperIncidence i j → ∀ᵐ ω ∂P, ∀ s ≤ κ ω, upper i ω s = (Y j).path s ω) :
    ∀ᵐ ω ∂P, t ≤ κ ω →
      (∀ i j, lowerIncidence i j → (Y j).path t ω < (X i).path t ω) ∧
      (∀ i j, upperIncidence i j → (X i).path t ω < (Y j).path t ω) := by
  have hl (i : ι) (j : ι') : ∀ᵐ ω ∂P, t ≤ κ ω →
      lowerIncidence i j → (Y j).path t ω < (X i).path t ω := by
    by_cases hij : lowerIncidence i j
    · filter_upwards [hSep,
        (X i).fixedTime_movingLower_lt_of_regular (Y j) (hInd i j) R hc hlu hI (hX i) (hY j)
          ht (hL i j hij)] with ω hsep h htω _
      exact h htω (hsep htω i)
    · exact Eventually.of_forall fun _ _ h => (hij h).elim
  have hu (i : ι) (j : ι') : ∀ᵐ ω ∂P, t ≤ κ ω →
      upperIncidence i j → (X i).path t ω < (Y j).path t ω := by
    by_cases hij : upperIncidence i j
    · filter_upwards [hSep,
        (X i).fixedTime_lt_movingUpper_of_regular (Y j) (hInd i j) R hc hlu hI (hX i) (hY j)
          ht (hU i j hij)] with ω hsep h htω _
      exact h htω (hsep htω i)
    · exact Eventually.of_forall fun _ _ h => (hij h).elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hl i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hu i)] with ω hl hu htω
  exact ⟨fun i j => hl i j htω,fun i j => hu i j htω⟩

/-- Every live observation is covered by some compact stage. A countable
union of the stage exceptional events leaves the strict ordering intact for
the actual surviving observation. -/
theorem ae_strictRank_of_compactPrefix_cover
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {n : ℕ}
    (Z : Ω → Fin n → ℝ) (Zstage : ℕ → Ω → Fin n → ℝ)
    (live : Set Ω) (κ : ℕ → Ω → ℝ≥0) (t : ℝ≥0)
    (hstage : ∀ j, ∀ᵐ ω ∂P, t ≤ κ j ω → StrictMono (Zstage j ω))
    (hcover : ∀ᵐ ω ∂P, ω ∈ live → ∃ j, t ≤ κ j ω ∧ Z ω = Zstage j ω) :
    ∀ᵐ ω ∂P, ω ∈ live → StrictMono (Z ω) := by
  filter_upwards [ae_all_iff.mpr hstage,hcover] with ω hstage hcover hω
  obtain ⟨j,hj,he⟩ := hcover hω
  rw [he]
  exact hstage j hj

end InterlacingDiffusions.Stochastic
