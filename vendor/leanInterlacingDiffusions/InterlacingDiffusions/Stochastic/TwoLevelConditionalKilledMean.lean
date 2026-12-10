module

public import InterlacingDiffusions.Stochastic.TwoLevelActualKilledBlock
public import InterlacingDiffusions.Stochastic.ConditionalCutoffLimit

/-! Conditional compact means through the actual killing clock. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.TwoLevelCompactStage
open ScalarStartLaw

variable {Ω Ω₀ A : Type*} {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀}
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E₀ : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {nx n : ℕ} [Nonempty (Fin nx)]
  (B : (Fin nx ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {y : Fin (n+1) → ℝ} {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (B (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices (Fin nx) (Fin (n+1))) (x : Fin nx → I) (δ : ℕ → ℝ)
  (outer inner : ScalarInteriorExhaustion I (y 0))
  (S : ∀ j, CompactCoordinatePrefixFamily P (fun i => B (.inl i)) (fun i => hB (.inl i))
    ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i)) (fun r => Real.sqrt (2*a r)) b
    (outer.lower j) (outer.upper j) (scalarInteriorHorizon j)
    (lower F w δ outer j) (upper F w δ outer j) (fun i _ => (x i).val))

set_option quotPrecheck false
local notation "κ" => clock F w x δ outer inner S
local notation "X" => rawX F w x δ outer S

local notation "raw" => rawState B hB ℱ hBa hind F w x δ outer S
local notation "τ" => lifetime F w x δ outer inner S
local notation "Xp" => path F w x δ outer S
local notation "Lp" => lowerPush F w x δ outer S
local notation "Up" => upperPush F w x δ outer S

local notation "Z" => state B hB ℱ hBa hind F w x δ outer S
local notation "z₀" => (Sum.elim (fun i => (x i).val) y)

variable (hPatch : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock F w x δ outer inner S j ω → ∀ i,
    rawX F w x δ outer S j t ω i = path F w x δ outer S t ω i ∧
      ((S j).equation i).lowerPush ω t = lowerPush F w x δ outer S t ω i ∧
      ((S j).equation i).upperPush ω t = upperPush F w x δ outer S t ω i)

variable (hδ : ∀ j, 0 < δ j)
  (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
  (hXIn : ∀ j i, (x i).val ∈ Ioo (inner.lower j) (inner.upper j))
  (hPad : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j)
  (hYIn : ∀ j i, Icc ((E i).lower j) ((E i).upper j) ⊆ Ioo (inner.lower j) (inner.upper j))

include hPatch hδ hGap hXIn hPad hYIn in
/-- Conditional positive-remaining-time increment for the actual killed
block test, on every event of the earlier filtration. -/
theorem actual_killed_block_setIntegral_increment_zero
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hNullY : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hLife : τ =ᵐ[P] DualInterlacingClock.lifetime F δ)
    (hcross : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B l t ω-B l s ω) P)
    (hjoint : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B l t ω-B l s ω)) inferInstance) (ℱ s) P)
    (μ : Measure A) [IsFiniteMeasure μ] (rank : Matrix (Fin nx) (Fin (n+1)) ℝ)
    (hRank : ∀ i j, rank i j ∈ Icc 0 1)
    (xp : A → Fin nx → I) (yp : A → Fin (n+1) → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (hTθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let Q := actualFellerBlockTest F₀ G₀ R hNull hc hk μ rank xp yp f θ
    let V (u : ℝ≥0) (ω : Ω) := if (u : WithTop ℝ≥0) < τ ω then Q u (Z u ω) else 0
    Integrable (fun ω => V t ω - V s ω) P ∧ (∫ ω in A₀, V t ω - V s ω ∂P) = 0 := by
  intro Q V
  let ρ (u : ℝ≥0) (j : ℕ) (ω : Ω) := min u (κ j ω)
  let U (u : ℝ≥0) (j : ℕ) (ω : Ω) := Q (ρ u j ω) (raw j (ρ u j ω) ω)
  have hRaw := rawState_eq_state B hB ℱ hBa hind F w x δ outer inner S hPatch
  have hLim (u : ℝ≥0) (hu : (u : ℝ) < θ) :
      ∃ M : ℝ, (∀ j, ∀ᵐ ω ∂P, ‖U u j ω‖ ≤ M) ∧
        ∀ᵐ ω ∂P, Tendsto (fun j => U u j ω) atTop (𝓝 (V u ω)) := by
    obtain ⟨M,hBound,hDeath⟩ := actual_block_cutoff_bound_and_death F₀ G₀ R hNull hc hk
      B hB ℱ hBa hind F w x δ outer inner S hδ hGap hXIn hYIn
      hv hLower hUpper hNullY hδ0 hMono hLife μ rank hRank xp yp hxp hyp f hf θ u hu
    refine ⟨M,hBound,?_⟩
    filter_upwards [hRaw,hDeath,hMono] with ω he hd hm
    by_cases ht : (u : WithTop ℝ≥0) < τ ω
    · obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x δ outer inner S ω u).mp ht
      have hEq : (fun j => U u j ω) =ᶠ[atTop] (fun _ => Q u (Z u ω)) := by
        filter_upwards [eventually_ge_atTop j] with l hjl
        have hClock : u ≤ κ l ω := hj.le.trans (hm hjl)
        change Q (min u (κ l ω)) (raw l (min u (κ l ω)) ω) = Q u (Z u ω)
        rw [min_eq_left hClock,he l u hClock, min_eq_left (NNReal.coe_le_coe.mpr hClock)]
      simpa only [V,ite_eq_left ht] using tendsto_const_nhds.congr' hEq.symm
    · simpa only [V,ite_eq_right ht] using hd ht
  obtain ⟨Ms,hMs,hLs⟩ := hLim s ((NNReal.coe_le_coe.mpr hst).trans_lt hTθ)
  obtain ⟨Mt,hMt,hLt⟩ := hLim t hTθ
  have hMean (j : ℕ) : Integrable (fun ω => U t j ω - U s j ω) P ∧
      (∫ ω in A₀, U t j ω - U s j ω ∂P) = 0 :=
    actual_stopped_test_setIntegral_increment_zero F₀ G₀ R hNull hc hk B hB ℱ hBa hind
      F w x δ outer inner S hδ hGap hXIn hPad hYIn hv hLower hUpper hcross hjoint μ rank xp yp
      hxp hyp f hf θ s t hst hTθ A₀ hA₀ j
  apply setIntegral_sub_eq_zero_of_dominated_cutoff_increments A₀ (U t) (U s) (V t) (V s)
    (fun _ => Mt+Ms) (fun j => (hMean j).1) (integrable_const _)
    _ hLt hLs (fun j => (hMean j).2)
  intro j
  filter_upwards [hMt j,hMs j] with ω ht hs
  exact (norm_sub_le _ _).trans (add_le_add ht hs)

end InterlacingDiffusions.Stochastic.TwoLevelCompactStage
