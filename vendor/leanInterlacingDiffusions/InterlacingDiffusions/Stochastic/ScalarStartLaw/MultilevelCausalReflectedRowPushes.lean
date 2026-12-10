module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRowPath

/-! Causal readouts retaining the original position and both original
increasing contact regulators on supplied prefixes. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Read a shorter deterministic prefix from a longer one. -/
def restrictEarlierReflectedRowHistory {A D Y : Type*} {s T : ℝ≥0} (h : s ≤ T)
    (p : ReflectedRowHistory A D Y T) : ReflectedRowHistory A D Y s :=
  (p.1,(fun t => p.2.1 ⟨t.val,t.property.trans h⟩),(fun t => p.2.2 ⟨t.val,t.property.trans h⟩))

theorem measurable_restrictEarlierReflectedRowHistory {A D Y : Type*}
    [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace Y] {s T : ℝ≥0} (h : s ≤ T) :
    Measurable (restrictEarlierReflectedRowHistory (A := A) (D := D) (Y := Y) h) :=
  measurable_fst.prodMk ((Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd.fst).prodMk
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd.snd))

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
  (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {n : ℕ} {I : Set ℝ} {c : ℝ}
  (E : ScalarInteriorExhaustion I c)
  (w : InterlacingWallIndices ι (Fin (n+1))) (ξ : Ω → ι → ℝ)
  (hξ : StronglyMeasurable[ℱ 0] ξ)
  (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ)
  (hXA : StronglyAdapted ℱ X) (hYA : StronglyAdapted ℱ Y)
  (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
  (hYC : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))

local notation "D" => reflectedRowDriver B

variable {σ b : ℝ → ℝ} (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
  (hσ : ContinuousOn σ I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ z ∈ I, ∀ z' ∈ I, z ≠ z' → (σ z-σ z')^2 ≤ (K : ℝ) * ρ |z-z'|)
  (hx : X 0 =ᵐ[P] ξ)
  (hXI : ∀ᵐ ω ∂P, ∀ t i, X t ω i ∈ I)
  (hYI : ∀ᵐ ω ∂P, ∀ t, StrictMono (Y t ω) ∧ ∀ k, Y t ω k ∈ I)
  (hInc : ∀ᵐ ω ∂P, ∀ t,
    (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
    (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))

local notation "Data" => ι → ℝ × ℝ × ℝ

include E hξ hXA hYA hXC hYC L K hb hσ hρ hnoise hx hXI hYI hInc in
/-- All three supplied records factor simultaneously on a closed finite
horizon through the own initial row, own drivers, and lower positions. -/
theorem suppliedRandomLiveReflectedRow_prefixDataFactor
    (T : ℝ≥0) (U : SuppliedRankedReflectedPrefix P B hB ℱ hBa hind σ b w X Y (fun _ => T)) :
    ∃ F : ReflectedRowHistory (ι → ℝ) (ι → ℝ) (Fin (n+1) → ℝ) T → Iic T → Data,
      Measurable F ∧ ∀ᵐ ω ∂P, ∀ s : Iic T,
        (fun i => (X s.val ω i,(U.equation i).lowerPush ω s.val,(U.equation i).upperPush ω s.val)) =
          F (reflectedRowHistory ξ D Y T ω) s := by
  let W (s : ℝ≥0) (ω : Ω) (i : ι) : ℝ × ℝ × ℝ :=
    (X s ω i,(U.equation i).lowerPush ω s,(U.equation i).upperPush ω s)
  apply exists_measurable_reflectedRow_historyFactor_of_pointwise P ξ D Y W T
  · intro s
    obtain ⟨F,hF,hEq⟩ := suppliedRandomLiveReflectedRow_fixedTimeDataFactor ℱ B hB hBa hind
      E w ξ hξ X Y hXA hYA hXC hYC L K hb hσ hρ hnoise hx hXI hYI hInc T U s.val s.property
    exact ⟨F ∘ restrictEarlierReflectedRowHistory s.property,
      hF.comp (measurable_restrictEarlierReflectedRowHistory s.property),hEq⟩
  · have hK : ∀ᵐ ω ∂P, ∀ i, Continuous ((U.equation i).lowerPush ω) ∧
        Continuous ((U.equation i).upperPush ω) :=
      ae_all_iff.mpr fun i => (U.equation i).continuous_lower.and (U.equation i).continuous_upper
    filter_upwards [hXC,hK] with ω hX hPush
    have hCont : Continuous (fun s => W s ω) := continuous_pi fun i =>
      ((continuous_apply i).comp hX).prodMk ((hPush i).1.prodMk (hPush i).2)
    exact hCont.comp continuous_subtype_val

variable (LP UP : ℝ≥0 → Ω → ι → ℝ)
  (hLP : ∀ᵐ ω ∂P, Continuous (fun t => LP t ω))
  (hUP : ∀ᵐ ω ∂P, Continuous (fun t => UP t ω))
  (hNamed : ∀ T : ℝ≥0, ∃ U : SuppliedRankedReflectedPrefix P B hB ℱ hBa hind σ b w X Y (fun _ => T),
    ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, (U.equation i).lowerPush ω t = LP t ω i ∧
      (U.equation i).upperPush ω t = UP t ω i)
  (β : Ω → C(ℝ≥0,ι → ℝ)) (y : Ω → C(ℝ≥0,Fin (n+1) → ℝ))
  (hβ : ∀ᵐ ω ∂P, ∀ t, β ω t = reflectedRowDriver B t ω)
  (hy : ∀ᵐ ω ∂P, ∀ t, y ω t = Y t ω)

include E hB hBa hind hξ hXA hYA hXC hYC L K hb hσ hρ hnoise hx hXI hYI hInc hLP hUP hNamed hβ hy in
/-- One standard-Borel continuous-path readout retains the upper position
and both named contact pushes, simultaneously for every time. -/
theorem suppliedRandomLiveReflectedRow_allTimeDataReadout :
    ∃ F : ReflectedRowContinuousHistory (ι → ℝ) (ι → ℝ) (Fin (n+1) → ℝ) → C(ℝ≥0,Data),
      Measurable F ∧ ∀ᵐ ω ∂P, ∀ t,
        (fun i => (X t ω i,LP t ω i,UP t ω i)) = F (ξ ω,β ω,y ω) t := by
  let W (s : ℝ≥0) (ω : Ω) (i : ι) : ℝ × ℝ × ℝ := (X s ω i,LP s ω i,UP s ω i)
  have hc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) := by
    filter_upwards [hXC,hLP,hUP] with ω hX hL hU
    exact continuous_pi fun i => ((continuous_apply i).comp hX).prodMk
      (((continuous_apply i).comp hL).prodMk ((continuous_apply i).comp hU))
  have hPref (T : ℝ≥0) : ∃ F : ReflectedRowHistory (ι → ℝ) (ι → ℝ) (Fin (n+1) → ℝ) T → Iic T → Data,
      Measurable F ∧ ∀ᵐ ω ∂P, ∀ s : Iic T, W s.val ω = F (reflectedRowHistory ξ D Y T ω) s := by
    obtain ⟨U,hU⟩ := hNamed T
    obtain ⟨F,hF,hEq⟩ := suppliedRandomLiveReflectedRow_prefixDataFactor ℱ B hB hBa hind
      E w ξ hξ X Y hXA hYA hXC hYC L K hb hσ hρ hnoise hx hXI hYI hInc T U
    refine ⟨F,hF,?_⟩
    filter_upwards [hEq,hU] with ω hFactors hNamed s
    refine (funext fun i => ?_).trans (hFactors s)
    exact Prod.ext rfl (Prod.ext (hNamed s.val s.property i).1.symm (hNamed s.val s.property i).2.symm)
  exact exists_measurable_reflectedRow_continuousInputReadout P ξ D Y W hc hPref β y hβ hy

end InterlacingDiffusions.Stochastic.ScalarStartLaw
