module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRowPushes
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularDoobComparison

/-! Causal readout for an actual compact two-regular reflected row. The
two physical endpoint pushes are kept by adding constant selected ranks
and extending the coefficients by projection onto the physical interval. -/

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

open TwoRegularJointStage OneWallRegularTwoLevelStage

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
  (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {n : ℕ} {l u : ℝ} {a b : ℝ → ℝ}
  (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
  (Dl : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Du : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (w : InterlacingWallIndices ι (Fin (n+1))) (ξ : Ω → ι → ℝ)
  (hξ : StronglyMeasurable[ℱ 0] ξ)
  (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ)
  (hXA : StronglyAdapted ℱ X) (hYA : StronglyAdapted ℱ Y)
  (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
  (hYC : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
  (hx : X 0 =ᵐ[P] ξ)
  (hGeo : ∀ᵐ ω ∂P, ∀ t,
    StrictMono (Y t ω) ∧ (∀ k, Y t ω k ∈ Ioo l u) ∧ (∀ i, X t ω i ∈ Icc l u) ∧
      (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
      (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))

local notation "σ" => (fun r => Real.sqrt (2*a r))
local notation "D" => reflectedRowDriver B
local notation "Data" => ι → ℝ × ℝ × ℝ
local notation "pad" => twoRegularComparisonRow l u
local notation "wi" => twoRegularComparisonIndices w

include R hlu Dl Du L hb hξ hXA hYA hXC hYC hx hGeo in
/-- A Borel causal prefix readout for the positions and original two
contact regulators, allowing reflection at either physical endpoint. -/
theorem suppliedTwoRegularReflectedRow_prefixDataFactor
    (T : ℝ≥0) (U : SuppliedTwoRegularRankedReflectedPrefix P B hB ℱ hBa hind σ b w l u
      X Y (fun _ => T)) :
    ∃ F : ReflectedRowHistory (ι → ℝ) (ι → ℝ) (Fin (n+1) → ℝ) T → Iic T → Data,
      Measurable F ∧ ∀ᵐ ω ∂P, ∀ t : Iic T,
        (fun i => (X t.val ω i,(U.equation i).lowerPush ω t.val,(U.equation i).upperPush ω t.val)) =
          F (reflectedRowHistory ξ D Y T ω) t := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion (I := (univ : Set ℝ))
    isOpen_univ ordConnected_univ (mem_univ l)
  let σ' := retractCoefficient σ l u hlu.le
  let b' := retractCoefficient b l u hlu.le
  obtain ⟨K,hbC,hσ,hN⟩ := exists_closed_coefficients R hlu Dl Du L hb
  have hσC : ContinuousOn σ' univ :=
    (retractCoefficient_uniformContinuous hlu.le hσ).continuous.continuousOn
  have hbL : LipschitzOnWith L b' univ :=
    (lipschitzWith_retractCoefficient_of_lipschitzOnWith hlu.le hbC).lipschitzOnWith
  have hσEq : EqOn σ σ' (Icc l u) := fun _ hv => (@retractCoefficient_eq σ l u hlu.le _ hv).symm
  have hbEq : EqOn b b' (Icc l u) := fun _ hv => (retractCoefficient_eq hlu.le hv).symm
  have hNoise (s : ℝ) (_hs : s ∈ univ) (r : ℝ) (_hr : r ∈ univ) (hne : s ≠ r) :
      (σ' s - σ' r)^2 ≤ (K : ℝ)*|s-r| :=
    yw_bound_retractCoefficient hlu.le scalarLinearYWModulus K (fun x hx y hy _ => hN x hx y hy) hne
  let Z (t : ℝ≥0) (ω : Ω) := pad (Y t ω)
  have hp : Continuous (pad : (Fin (n+1) → ℝ) → Fin (n+3) → ℝ) :=
    (continuous_oneWallComparisonRow false u).comp (continuous_oneWallComparisonRow true l)
  have hZ := hGeo.mono fun ω hg t =>
    padded_geometry w hlu (X t ω) (Y t ω) (hg t).1 (hg t).2.1 (hg t).2.2.1
      (hg t).2.2.2.1 (hg t).2.2.2.2
  have hOrigDomain := hGeo.mono fun _ hg t (_ : t ≤ T) => (hg t).2.2.1
  let V := U.toComparisonRank hOrigDomain hσEq hbEq
  have hL (i : ι) : (V.equation i).lowerPush = (U.equation i).lowerPush :=
    (U.toComparisonRank_pushes hOrigDomain hσEq hbEq i).1
  have hU (i : ι) : (V.equation i).upperPush = (U.equation i).upperPush :=
    (U.toComparisonRank_pushes hOrigDomain hσEq hbEq i).2
  obtain ⟨F,hF,hEq⟩ := suppliedRandomLiveReflectedRow_prefixDataFactor
    ℱ B hB hBa hind E wi ξ hξ X Z hXA (fun t => hp.comp_stronglyMeasurable (hYA t))
    hXC (hYC.mono fun _ h => hp.comp h) L K hbL hσC scalarLinearYWModulus hNoise hx
    (Eventually.of_forall fun _ _ _ => mem_univ _)
    (hZ.mono fun _ h t => ⟨(h t).1,fun _ => mem_univ _⟩)
    (hZ.mono fun _ h t => (h t).2) T V
  let augment (p : ReflectedRowHistory (ι → ℝ) (ι → ℝ) (Fin (n+1) → ℝ) T) :
      ReflectedRowHistory (ι → ℝ) (ι → ℝ) (Fin (n+3) → ℝ) T :=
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
  (hNamed : ∀ T : ℝ≥0, ∃ U : SuppliedTwoRegularRankedReflectedPrefix P B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b w l u X Y (fun _ => T),
    ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, (U.equation i).lowerPush ω t = LP t ω i ∧
      (U.equation i).upperPush ω t = UP t ω i)
  (β : Ω → C(ℝ≥0,ι → ℝ)) (y : Ω → C(ℝ≥0,Fin (n+1) → ℝ))
  (hβ : ∀ᵐ ω ∂P, ∀ t, β ω t = reflectedRowDriver B t ω)
  (hy : ∀ᵐ ω ∂P, ∀ t, y ω t = Y t ω)

include R hlu Dl Du L hb hξ hXA hYA hXC hYC hx hGeo hLP hUP hNamed hβ hy in
/-- A single continuous-path readout preserves the original positions
and both named pushes with two regular physical endpoints, for all times together. -/
theorem suppliedTwoRegularReflectedRow_allTimeDataReadout :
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
    obtain ⟨F,hF,hEq⟩ := suppliedTwoRegularReflectedRow_prefixDataFactor ℱ B hB hBa hind
      R hlu Dl Du L hb w ξ hξ X Y hXA hYA hXC hYC hx hGeo T U
    refine ⟨F,hF,?_⟩
    filter_upwards [hEq,hU] with ω hFactors hNamed s
    refine (funext fun i => ?_).trans (hFactors s)
    exact Prod.ext rfl (Prod.ext (hNamed s.val s.property i).1.symm
      (hNamed s.val s.property i).2.symm)
  exact exists_measurable_reflectedRow_continuousInputReadout P ξ D Y Wdata hc hPref β y hβ hy

end InterlacingDiffusions.Stochastic.ScalarStartLaw
