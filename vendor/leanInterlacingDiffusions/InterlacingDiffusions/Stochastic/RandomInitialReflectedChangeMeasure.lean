module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedSolution
public import InterlacingDiffusions.Stochastic.ReflectedChangeMeasure

/-! The reflected X equations, actual moving-wall contacts and regulators
survive a Y-only change of measure on its finite observation horizon. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage.InteriorStageConstruction

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c₀ : ℝ} {E : ScalarInteriorExhaustion I c₀}
  {y : Ω → Fin (n+1) → ℝ}
  {G : ∀ i : Fin (n+1), RandomInitialInteriorFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    a (fun r => deriv a r-b r) E (fun ω => y ω i)}
  {w : InterlacingWallIndices ι (Fin (n+1))} {x : ι → I}
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : InteriorStageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G w x)

set_option quotPrecheck false
local notation "F" => RandomInitialDualClock.prefixes G
local notation "Y" => RandomInitialDualClock.path G
local notation "S" => C.prefixes
local notation "κ" => clock F w x C.outer C.inner S
local notation "τ" => lifetime F w x C.outer C.inner S
local notation "X" => path F w x C.outer S
local notation "L" => lowerPush F w x C.outer S
local notation "U" => upperPush F w x C.outer S
local notation "lo" => lower F w C.outer
local notation "hi" => upper F w C.outer

variable (hXBQ : ∀ i, IsBrownianReal (XB i) Q)
  (hindXQ : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q)
  (hac : Q ≪ P) (T : ℝ≥0)

local notation "κT" => (fun j ω => min T (κ j ω))

/-- The actual finite-horizon prefix equation under the tilted law. Its
path, individual pushes, and integrands are definitionally the originals. -/
def tiltedPrefixEquation (j : ℕ) (i : ι) :
    ReflectedPrefixEquation Q (XB i) (hXBQ i) ℱ (hXBa i) (hindXQ i)
      (fun r => Real.sqrt (2*a r)) b (lo j i) (hi j i) (κT j) :=
  ((C.prefixEquation j i).changeMeasure (hXBQ i) (hindXQ i) hac).restrictPrefix (κT j)
    (Eventually.of_forall fun _ => min_le_right _ _) (lo j i) (hi j i)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

/-- The tilted canonical stochastic integral gives the original-coefficient
equation for the glued X path and regulators on each clipped common stage. -/
theorem tilted_original_equation_prefix (i : ι) :
    ∀ᵐ ω ∂Q, ∀ j t, t ≤ κT j ω →
      (C.tiltedPrefixEquation hXBQ hindXQ hac T j i).noise t ω = Real.sqrt (2*a (X t ω i)) ∧
      X t ω i - (x i).val - (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω i)) -
        (L t ω i - U t ω i) =
          continuousLocalIto (hXBQ i) ℱ (hXBa i) (hindXQ i)
            (C.tiltedPrefixEquation hXBQ hindXQ hac T j i).noise
            (C.tiltedPrefixEquation hXBQ hindXQ hac T j i).noise_adapted
            (C.tiltedPrefixEquation hXBQ hindXQ hac T j i).noise_continuous t ω := by
  have hI (j : ℕ) := continuousLocalIto_absolutelyContinuous_agreement
    (hXB i) (hXBQ i) ℱ (hXBa i) (hindX i) (hindXQ i) hac (C.prefixEquation j i).noise
    (C.prefixEquation j i).noise_adapted (C.prefixEquation j i).noise_continuous
  filter_upwards [hac.ae_le (C.original_equation_prefix i), ae_all_iff.mpr hI]
    with ω he hIω j t ht
  obtain ⟨hn,he⟩ := he j t (ht.trans (min_le_right _ _))
  exact ⟨hn,he.trans (hIω j t)⟩

/-- Every actual regulator measure of a tilted prefix is supported on
contact with the specified original Y coordinate. -/
theorem tilted_regulator_contacts (hy : ∀ ω, StrictMono (y ω)) (i : ι) :
    ∀ᵐ ω ∂Q, ∀ j,
      (∀ᵐ t ∂((C.tiltedPrefixEquation hXBQ hindXQ hac T j i).lowerPush ω).measure.restrict
        (Iic (κT j ω)), ∃ k, w.lower i = some k ∧ X t ω i = Y t ω k) ∧
      (∀ᵐ t ∂((C.tiltedPrefixEquation hXBQ hindXQ hac T j i).upperPush ω).measure.restrict
        (Iic (κT j ω)), ∃ k, w.upper i = some k ∧ X t ω i = Y t ω k) := by
  filter_upwards [hac.ae_le (C.regulator_contacts hy i)] with ω h j
  have hs : Iic (κT j ω) ⊆ Iic (κ j ω) := Iic_subset_Iic.mpr (min_le_right _ _)
  exact ⟨ae_restrict_of_ae_restrict_of_subset hs (h j).1,
    ae_restrict_of_ae_restrict_of_subset hs (h j).2⟩

/-- A lower side without a moving wall carries zero actual tilted
regulator mass throughout every chart before the observation horizon. -/
theorem tilted_lower_measure_eq_zero_of_no_wall
    (hy : ∀ ω, StrictMono (y ω)) (i : ι) (hi₀ : w.lower i = none) :
    ∀ᵐ ω ∂Q, ∀ j,
      ((C.tiltedPrefixEquation hXBQ hindXQ hac T j i).lowerPush ω).measure.restrict
        (Iic (κT j ω)) = 0 := by
  filter_upwards [C.tilted_regulator_contacts hXBQ hindXQ hac T hy i] with ω h j
  have hFalse : ∀ᵐ t ∂((C.tiltedPrefixEquation hXBQ hindXQ hac T j i).lowerPush ω).measure.restrict
      (Iic (κT j ω)), False :=
    (h j).1.mono fun _ ⟨_,he,_⟩ => by rw [hi₀] at he; contradiction
  rw [← Measure.measure_univ_eq_zero]
  simpa only [not_false_eq_true,Set.setOf_true] using ae_iff.mp hFalse

/-- An upper side without a moving wall carries zero actual tilted
regulator mass throughout every chart before the observation horizon. -/
theorem tilted_upper_measure_eq_zero_of_no_wall
    (hy : ∀ ω, StrictMono (y ω)) (i : ι) (hi₀ : w.upper i = none) :
    ∀ᵐ ω ∂Q, ∀ j,
      ((C.tiltedPrefixEquation hXBQ hindXQ hac T j i).upperPush ω).measure.restrict
        (Iic (κT j ω)) = 0 := by
  filter_upwards [C.tilted_regulator_contacts hXBQ hindXQ hac T hy i] with ω h j
  have hFalse : ∀ᵐ t ∂((C.tiltedPrefixEquation hXBQ hindXQ hac T j i).upperPush ω).measure.restrict
      (Iic (κT j ω)), False :=
    (h j).2.mono fun _ ⟨_,he,_⟩ => by rw [hi₀] at he; contradiction
  rw [← Measure.measure_univ_eq_zero]
  simpa only [not_false_eq_true,Set.setOf_true] using ae_iff.mp hFalse

/-- On a tilted law supported on Y survival through T, one genuine chart
covers the whole horizon almost surely. The selected tilted equations
have exactly the glued path and regulators throughout that horizon. -/
theorem ae_tilted_horizon_prefix
    (hLive : ∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < RandomInitialDualClock.lifetime G ω) :
    ∀ᵐ ω ∂Q, ∃ j, T < κ j ω ∧ ∀ t ≤ T, ∀ i,
      (C.tiltedPrefixEquation hXBQ hindXQ hac T j i).path t ω = X t ω i ∧
      (C.tiltedPrefixEquation hXBQ hindXQ hac T j i).lowerPush ω t = L t ω i ∧
      (C.tiltedPrefixEquation hXBQ hindXQ hac T j i).upperPush ω t = U t ω i := by
  filter_upwards [hLive,hac.ae_le C.lifetime_eq,hac.ae_le C.patch] with ω hl he hp
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x C.outer C.inner S ω T).mp (hl.trans_eq he.symm)
  exact ⟨j,hj,fun t ht i => hp j t (ht.trans hj.le) i⟩

end InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage.InteriorStageConstruction
