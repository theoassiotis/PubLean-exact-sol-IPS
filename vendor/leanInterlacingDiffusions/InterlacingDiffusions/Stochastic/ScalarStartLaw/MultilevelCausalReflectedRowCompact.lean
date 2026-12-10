module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRow
public import InterlacingDiffusions.Stochastic.CompactInterlacingPrefixOrientations
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixUniqueness

/-! Causality of the genuine reflected YW equation on a compact prefix.
The auxiliary construction uses only the row's own inputs. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory
open MatrixBougerol.RelativeNullAugmentation LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω ι Y : Type*} [Fintype ι] [MeasurableSpace Y] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
  (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (ξ : Ω → ι → ℝ) (hξ : StronglyMeasurable[ℱ 0] ξ)
  (Z : ℝ≥0 → Ω → Y) (hZ : ∀ t, Measurable[ℱ t] (Z t))

/-- A coordinate array of drivers, observed one time slice at a time. -/
def reflectedRowDriver (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ := B i t ω

omit [Fintype ι] in
include hBa in
theorem reflectedRowDriver_measurable (t : ℝ≥0) : Measurable[ℱ t] (reflectedRowDriver B t) := by
  let : MeasurableSpace Ω := ℱ t
  exact Measurable.of_eval (fun i => (hBa i t).measurable)

local notation "D" => reflectedRowDriver B
local notation "hD" => reflectedRowDriver_measurable ℱ B hBa
local notation "𝒢" => reflectedRowCompletedFiltration P ℱ ξ D Z hξ.measurable hD hZ
local notation "ℱ̄" => relativeFiltration P ℱ

omit [IsProbabilityMeasure P] in
include hind in
/-- Each original driver is adapted to its row's generated filtration.
Its increment already independent of the original past stays independent. -/
theorem reflectedRow_driver_contract :
    (∀ i, StronglyAdapted 𝒢 (B i)) ∧
      ∀ i s t, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (𝒢 s) P := by
  constructor
  · intro i t
    let : MeasurableSpace Ω := 𝒢 t
    exact ((measurable_pi_apply i).comp
      (reflectedRowCompletedFiltration_driver_measurable P ℱ ξ D Z hξ.measurable hD hZ t)).stronglyMeasurable
  · intro i s t hst
    exact reflectedRowCompletedFiltration_indep P ℱ ξ D Z hξ.measurable hD hZ (hind i s t hst)

variable {σ b : ℝ → ℝ} {a c : ℝ} {T : ℝ≥0}
  (l u : ι → Ω → C(ℝ≥0,ℝ))
  (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i) σ b
    (l i) (u i) (fun _ => T))

include hind hξ hZ in
/-- Any supplied solution of the actual compact reflected equations
factors through the random own initial row, own Brownian driver prefix
and the given lower prefix. The wall paths must be readable in that
filtration. The comparison uses the original integrals and regulators. -/
theorem compactReflectedRow_factorsThrough_inputPrefix
    (hl : ∀ i, Adapted 𝒢 (fun t ω => l i ω t)) (hu : ∀ i, Adapted 𝒢 (fun t ω => u i ω t))
    (hac : a ≤ c) (Lb K : ℝ≥0)
    (hb : LipschitzOnWith Lb b (Icc a c)) (hσ : ContinuousOn σ (Icc a c))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, x ≠ y → (σ x-σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hsep : ∀ i ω t, t ≤ T → l i ω t < u i ω t)
    (hwall : ∀ i ω t, t ≤ T → a ≤ l i ω t ∧ u i ω t ≤ c)
    (hξl : ∀ i ω, l i ω 0 ≤ ξ ω i) (hξu : ∀ i ω, ξ ω i ≤ u i ω 0)
    (hS₀ : ∀ i, (S i).path 0 =ᵐ[P] fun ω => ξ ω i) :
    ∃ F : ReflectedRowHistory (ι → ℝ) (ι → ℝ) Y T → Iic T → (ι → ℝ), Measurable F ∧
      ∀ᵐ ω ∂P, ∀ t : Iic T, (fun i => (S i).path t.val ω) =
        F (reflectedRowHistory ξ D Z T ω) t := by
  obtain ⟨hBG,hIG⟩ := reflectedRow_driver_contract ℱ B hBa hind ξ hξ Z hZ
  have hGle : 𝒢 ≤ ℱ̄ :=
    reflectedRowCompletedFiltration_le_relativeFiltration P ℱ ξ D Z hξ.measurable hD hZ
  have hBA : ∀ i, StronglyAdapted ℱ̄ (B i) :=
    fun i => stronglyAdapted_mono P ℱ (B i) (hBa i)
  have hIA : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ̄ s) P :=
    fun i _ _ hst => indep_relativeCompletion_right P (hind i _ _ hst)
  have hNull := reflectedRowCompletedFiltration_null_initial P ℱ ξ D Z hξ.measurable hD hZ
  have hξA : ∀ i, StronglyMeasurable[𝒢 0] (fun ω => ξ ω i) := by
    intro i
    let : MeasurableSpace Ω := 𝒢 0
    exact ((measurable_pi_apply i).comp
      (reflectedRowCompletedFiltration_initial_measurable P ℱ ξ D Z hξ.measurable hD hZ)).stronglyMeasurable
  obtain ⟨C⟩ := exists_compact_coordinate_prefix_family B hB 𝒢 hBG hIG hNull
    b σ a c hac Lb hb hσ hρ K hnoise (fun i ω => ξ ω i) hξA l u hl hu
    T hsep hξl hξu hwall
  have hPath (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ T, (S i).path t ω = (C.equation i).path t ω := by
    let U := (S i).monotoneFiltrationLift (hBg := hBA i) (hindg := hIA i) (le_relativeFiltration P ℱ)
    let V := (C.equation i).monotoneFiltrationLift (hBg := hBA i) (hindg := hIA i) hGle
    have hUD : ∀ᵐ ω ∂P, ∀ t ≤ T, U.path t ω ∈ Icc a c := by
      filter_upwards [(S i).lower_bound,(S i).upper_bound] with ω hL hU t ht
      exact ⟨(hwall i ω t ht).1.trans (hL t ht),(hU t ht).trans (hwall i ω t ht).2⟩
    have hVD : ∀ᵐ ω ∂P, ∀ t ≤ T, V.path t ω ∈ Icc a c :=
      Eventually.of_forall fun ω t _ => C.domain i ω t
    have hinit : U.path 0 =ᵐ[P] V.path 0 :=
      (hS₀ i).mono fun ω h => h.trans (C.initial i ω).symm
    exact U.finite_prefix_pathwise_unique_of_modulus V hρ K hnoise hUD hVD Lb hb hinit
  obtain ⟨F,hFm,hF⟩ := exists_measurable_reflectedRow_historyFactor P ℱ ξ D Z hξ.measurable hD hZ
    (fun t ω i => (C.equation i).path t ω) T
    (fun s hs => (C.adapted s).mono ((𝒢).mono hs))
    (Eventually.of_forall fun ω => (C.continuous ω).comp continuous_subtype_val)
  refine ⟨F,hFm,?_⟩
  filter_upwards [ae_all_iff.mpr hPath,hF] with ω hw hFw t
  exact (funext fun i => hw i t.val t.property).trans (hFw t)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
