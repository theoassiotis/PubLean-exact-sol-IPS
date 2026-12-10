module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRowPushes
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobComparison

/-! Causal readout for an actual reflected row with one regular primal
endpoint. The fixed wall is encoded as an extra constant rank only in the
comparison, and original processes and regulator sides are retained. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open OneWallRegularTwoLevelStage

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
  (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {n : ℕ} {I : Set ℝ} {isLower : Bool} {wall : ℝ} {a b : ℝ → ℝ}
  (W : ScalarOneWallExhaustion I isLower wall)
  (R : ScalarDiffusionRegularOn a b I) (Ewall : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r → (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
  (w : InterlacingWallIndices ι (Fin (n+1))) (ξ : Ω → ι → ℝ)
  (hξ : StronglyMeasurable[ℱ 0] ξ)
  (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ)
  (hXA : StronglyAdapted ℱ X) (hYA : StronglyAdapted ℱ Y)
  (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
  (hYC : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
  (hx : X 0 =ᵐ[P] ξ)
  (hGeo : ∀ᵐ ω ∂P, ∀ t,
    StrictMono (Y t ω) ∧ (∀ k, Y t ω k ∈ I) ∧ (∀ i, X t ω i ∈ insert wall I) ∧
      (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
      (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))

local notation "D" => reflectedRowDriver B
local notation "J" => oneWallComparisonDomain I isLower
local notation "Data" => ι → ℝ × ℝ × ℝ
local notation "pad" => oneWallComparisonRow (n := n) isLower wall
local notation "wi" => oneWallComparisonIndices w isLower

include W R Ewall L hb hρ hNoise hξ hXA hYA hXC hYC hx hGeo in
/-- A Borel causal prefix readout for the upper position and both genuine
regulators when one endpoint is regular and the other remains interior. -/
theorem suppliedOneRegularReflectedRow_prefixDataFactor
    (T : ℝ≥0) (U : SuppliedOneWallRankedReflectedPrefix P B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b w isLower wall X Y (fun _ => T)) :
    ∃ F : ReflectedRowHistory (ι → ℝ) (ι → ℝ) (Fin (n+1) → ℝ) T → Iic T → Data,
      Measurable F ∧ ∀ᵐ ω ∂P, ∀ t : Iic T,
        (fun i => (X t.val ω i,(U.equation i).lowerPush ω t.val,(U.equation i).upperPush ω t.val)) =
          F (reflectedRowHistory ξ D Y T ω) t := by
  have hSide (r : ℝ) (hr : r ∈ I) := W.strict_side_of_mem R.ordConnected Ewall.endpoint_outside hr
  have hJ := insertWall_subset_oneWallComparisonDomain W
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion (isOpen_oneWallComparisonDomain (I := I) (isLower := isLower))
    (ordConnected_oneWallComparisonDomain (I := I) (isLower := isLower))
    (hJ (mem_insert wall I))
  obtain ⟨hc,hLip,hMod⟩ := oneWallComparison_coefficients W R Ewall L hb hρ hNoise
  let clamp := oneWallComparisonClamp isLower wall
  let σ' (r : ℝ) := Real.sqrt (2*a (clamp r))
  have hσEq : EqOn (fun r => Real.sqrt (2*a r)) σ' (insert wall I) :=
    fun _ hr => congrArg (fun r => Real.sqrt (2*a r)) (oneWallComparisonClamp_eq_of_mem hr hSide).symm
  have hbEq : EqOn b (b ∘ clamp) (insert wall I) :=
    fun _ hr => congrArg b (oneWallComparisonClamp_eq_of_mem hr hSide).symm
  let Z (t : ℝ≥0) (ω : Ω) := pad (Y t ω)
  have hp := continuous_oneWallComparisonRow (n := n) isLower wall
  have hZI : ∀ᵐ ω ∂P, ∀ t, StrictMono (Z t ω) ∧ ∀ k, Z t ω k ∈ J := by
    filter_upwards [hGeo] with ω h t
    exact ⟨oneWallComparisonRow_strictMono isLower wall (Y t ω) (h t).1
      (fun j => hSide _ ((h t).2.1 j)),
      oneWallComparisonRow_mem (hJ (mem_insert wall I))
        (fun j => hJ (mem_insert_of_mem wall ((h t).2.1 j)))⟩
  have hInc : ∀ᵐ ω ∂P, ∀ t,
      (∀ i k, (wi).lower i = some k → Z t ω k ≤ X t ω i) ∧
      (∀ i k, (wi).upper i = some k → X t ω i ≤ Z t ω k) := by
    filter_upwards [hGeo] with ω h t
    obtain ⟨_,_,hX,hL,hU⟩ := h t
    apply oneWallComparisonIncidence w isLower wall (X t ω) (Y t ω) _ hL hU
    intro i
    rcases mem_insert_iff.mp (hX i) with he | he
    · rw [he]
      cases isLower <;> exact le_rfl
    · have hs := hSide _ he
      cases isLower <;> exact hs.le
  have hOrigDomain := hGeo.mono fun _ hg t (_ : t ≤ T) => (hg t).2.2.1
  let V := U.toComparisonRank w isLower wall hOrigDomain hσEq hbEq
  have hL (i : ι) : (V.equation i).lowerPush = (U.equation i).lowerPush :=
    (U.toComparisonRank_pushes w isLower wall hOrigDomain hσEq hbEq i).1
  have hU (i : ι) : (V.equation i).upperPush = (U.equation i).upperPush :=
    (U.toComparisonRank_pushes w isLower wall hOrigDomain hσEq hbEq i).2
  obtain ⟨F,hF,hEq⟩ := suppliedRandomLiveReflectedRow_prefixDataFactor
    ℱ B hB hBa hind E wi ξ hξ X Z hXA (fun t => hp.comp_stronglyMeasurable (hYA t))
    hXC (hYC.mono fun _ h => hp.comp h) L 2 hLip hc hρ hMod hx
    (hGeo.mono fun _ hg t i => hJ ((hg t).2.2.1 i)) hZI hInc T V
  let augment (p : ReflectedRowHistory (ι → ℝ) (ι → ℝ) (Fin (n+1) → ℝ) T) :
      ReflectedRowHistory (ι → ℝ) (ι → ℝ) (Fin (n+2) → ℝ) T :=
    (p.1,p.2.1,fun t => pad (p.2.2 t))
  have hAug : Measurable augment := measurable_fst.prodMk (measurable_snd.fst.prodMk
    (Measurable.of_eval fun t => hp.measurable.comp ((measurable_pi_apply t).comp measurable_snd.snd)))
  refine ⟨F ∘ augment,hF.comp hAug,?_⟩
  change ∀ᵐ ω ∂P, ∀ t : Iic T,
    (fun i => (X t.val ω i,(U.equation i).lowerPush ω t.val,(U.equation i).upperPush ω t.val)) =
      F (reflectedRowHistory ξ D Z T ω) t
  simpa only [hL,hU] using hEq

variable (LP UP : ℝ≥0 → Ω → ι → ℝ)
  (hLP : ∀ᵐ ω ∂P, Continuous (fun t => LP t ω))
  (hUP : ∀ᵐ ω ∂P, Continuous (fun t => UP t ω))
  (hNamed : ∀ T : ℝ≥0, ∃ U : SuppliedOneWallRankedReflectedPrefix P B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b w isLower wall X Y (fun _ => T),
    ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, (U.equation i).lowerPush ω t = LP t ω i ∧
      (U.equation i).upperPush ω t = UP t ω i)
  (β : Ω → C(ℝ≥0,ι → ℝ)) (y : Ω → C(ℝ≥0,Fin (n+1) → ℝ))
  (hβ : ∀ᵐ ω ∂P, ∀ t, β ω t = reflectedRowDriver B t ω)
  (hy : ∀ᵐ ω ∂P, ∀ t, y ω t = Y t ω)

include W R Ewall L hb hρ hNoise hξ hXA hYA hXC hYC hx hGeo hLP hUP hNamed hβ hy in
/-- A single continuous-path readout preserves the original positions
and both named pushes with one regular physical endpoint, for all times together. -/
theorem suppliedOneRegularReflectedRow_allTimeDataReadout :
    ∃ F : ReflectedRowContinuousHistory (ι → ℝ) (ι → ℝ) (Fin (n+1) → ℝ) → C(ℝ≥0,Data),
      Measurable F ∧ ∀ᵐ ω ∂P, ∀ t,
        (fun i => (X t ω i,LP t ω i,UP t ω i)) = F (ξ ω,β ω,y ω) t := by
  let Wdata (s : ℝ≥0) (ω : Ω) (i : ι) : ℝ × ℝ × ℝ := (X s ω i,LP s ω i,UP s ω i)
  have hc : ∀ᵐ ω ∂P, Continuous (fun t => Wdata t ω) := by
    filter_upwards [hXC,hLP,hUP] with ω hX hL hU
    exact continuous_pi fun i => ((continuous_apply i).comp hX).prodMk
      (((continuous_apply i).comp hL).prodMk ((continuous_apply i).comp hU))
  have hPref (T : ℝ≥0) : ∃ F : ReflectedRowHistory (ι → ℝ) (ι → ℝ) (Fin (n+1) → ℝ) T → Iic T → Data,
      Measurable F ∧ ∀ᵐ ω ∂P, ∀ s : Iic T, Wdata s.val ω = F (reflectedRowHistory ξ D Y T ω) s := by
    obtain ⟨U,hU⟩ := hNamed T
    obtain ⟨F,hF,hEq⟩ := suppliedOneRegularReflectedRow_prefixDataFactor ℱ B hB hBa hind
      W R Ewall L hb hρ hNoise w ξ hξ X Y hXA hYA hXC hYC hx hGeo T U
    refine ⟨F,hF,?_⟩
    filter_upwards [hEq,hU] with ω hFactors hNamed s
    refine (funext fun i => ?_).trans (hFactors s)
    exact Prod.ext rfl (Prod.ext (hNamed s.val s.property i).1.symm
      (hNamed s.val s.property i).2.symm)
  exact exists_measurable_reflectedRow_continuousInputReadout P ξ D Y Wdata hc hPref β y hβ hy

end InterlacingDiffusions.Stochastic.ScalarStartLaw
