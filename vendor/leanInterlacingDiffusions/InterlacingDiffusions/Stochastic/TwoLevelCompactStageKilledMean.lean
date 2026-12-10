module

public import InterlacingDiffusions.Stochastic.TwoLevelCompactStageBlockMean
public import InterlacingDiffusions.Kernel.NNRealKilledCarrier

/-! The actual compact stopped means are compatible with the patched live
trajectory. The killed boundary trace and the uniform tested bound are
explicit in the cutoff-limit adapter. -/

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

include S in
/-- The original patched X/Y path in the row order of the determinant. -/
def state (t : ℝ≥0) (ω : Ω) : (Fin nx ⊕ Fin (n+1)) → ℝ :=
  Sum.elim (Xp t ω) (DualInterlacingClock.path F t ω)

local notation "Z" => state B hB ℱ hBa hind F w x δ outer S
local notation "z₀" => (Sum.elim (fun i => (x i).val) y)

theorem state_initial (ω : Ω) : Z 0 ω = z₀ := by
  unfold state
  rw [path_initial,DualInterlacingClock.path_initial]

theorem state_adapted : StronglyAdapted ℱ Z := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  refine (Measurable.of_eval fun i => ?_).stronglyMeasurable
  cases i with
  | inl i => exact ((continuous_apply i).comp_stronglyMeasurable (path_adapted F w x δ outer S t)).measurable
  | inr i => exact ((continuous_apply i).comp_stronglyMeasurable (DualInterlacingClock.path_adapted F t)).measurable

variable (hPatch : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock F w x δ outer inner S j ω → ∀ i,
    rawX F w x δ outer S j t ω i = path F w x δ outer S t ω i ∧
      ((S j).equation i).lowerPush ω t = lowerPush F w x δ outer S t ω i ∧
      ((S j).equation i).upperPush ω t = upperPush F w x δ outer S t ω i)

include hPatch in
theorem rawState_eq_state :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → raw j t ω = Z t ω := by
  filter_upwards [hPatch,DualInterlacingClock.path_eq_raw_on_common_prefix F] with ω hX hY j t ht
  funext i
  cases i with
  | inl i => exact (hX j t ht i).1
  | inr i =>
      have h := hY j t ((ht.trans (clock_le_wall F w x δ outer inner S j ω)).trans
        (DualInterlacingClock.stageClock_le_physical F (δ j) j ω))
      exact (congrFun h i).symm

include hPatch in
theorem state_continuousAt_before_lifetime :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → ContinuousAt (fun s => Z s ω) t := by
  filter_upwards [rawState_eq_state B hB ℱ hBa hind F w x δ outer inner S hPatch] with ω he t ht
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x δ outer inner S ω t).mp ht
  have hC : Continuous (fun s => raw j s ω) := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp ((S j).continuous ω)
    | inr i => exact (continuous_apply i).comp (DualInterlacingClock.raw_continuous F j ω)
  apply hC.continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hj] with s hs
  exact (he j s hs.le).symm

variable (hδ : ∀ j, 0 < δ j)
  (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
  (hXIn : ∀ j i, (x i).val ∈ Ioo (inner.lower j) (inner.upper j))
  (hPad : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j)
  (hYIn : ∀ j i, Icc ((E i).lower j) ((E i).upper j) ⊆ Ioo (inner.lower j) (inner.upper j))

set_option maxHeartbeats 1500000 in
include hPatch hδ hGap hXIn hPad hYIn in
/-- Lift all genuine compact stopped means to the positive-remaining-time
backward identity. The test must vanish along the cutoffs on killed paths
and satisfy the noncircular domination bound. -/
theorem killed_test_mean_of_boundary_trace
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hcross : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B l t ω-B l s ω) P)
    (hjoint : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B l t ω-B l s ω)) inferInstance) (ℱ s) P)
    (μ : Measure A) [IsFiniteMeasure μ] (rank : Matrix (Fin nx) (Fin (n+1)) ℝ)
    (xp : A → Fin nx → I) (yp : A → Fin (n+1) → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (T : ℝ≥0) (hTθ : (T : ℝ) < θ)
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (bound : Ω → ℝ) (hb : Integrable bound P) :
    let Q := actualFellerBlockTest F₀ G₀ R hNull hc hk μ rank xp yp f θ
    let r (j : ℕ) (ω : Ω) := min T (κ j ω)
    (∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
      Tendsto (fun j => Q (r j ω) (raw j (r j ω) ω)) atTop (𝓝 0)) →
    (∀ j, ∀ᵐ ω ∂P, ‖Q (r j ω) (raw j (r j ω) ω)‖ ≤ bound ω) →
    let V (ω : Ω) := if (T : WithTop ℝ≥0) < τ ω then Q T (Z T ω) else 0
    Integrable V P ∧ (∫ ω, V ω ∂P) = Q 0 z₀ := by
  intro Q r hDeath hBound V
  have hRaw := rawState_eq_state B hB ℱ hBa hind F w x δ outer inner S hPatch
  have he (j : ℕ) : ∀ᵐ ω ∂P, raw j (r j ω) ω = Z (r j ω) ω ∧ raw j 0 ω = Z 0 ω :=
    hRaw.mono fun ω h => ⟨h j _ (min_le_right _ _),h j _ bot_le⟩
  have hMean (j : ℕ) : Integrable (fun ω => Q (r j ω) (Z (r j ω) ω) - Q 0 (Z 0 ω)) P ∧
      (∫ ω, Q (r j ω) (Z (r j ω) ω) - Q 0 (Z 0 ω) ∂P) = 0 := by
    have hm := actual_stopped_test_mean F₀ G₀ R hNull hc hk B hB ℱ hBa hind F w x δ outer inner S
      hδ hGap hXIn hPad hYIn hv hLower hUpper hcross hjoint μ rank xp yp hxp hyp f hf θ T hTθ j
    have heq : (fun ω => Q (r j ω) (raw j (r j ω) ω)-Q 0 (raw j 0 ω)) =ᵐ[P]
        (fun ω => Q (r j ω) (Z (r j ω) ω)-Q 0 (Z 0 ω)) := (he j).mono fun ω h => by
      change Q (r j ω) (raw j (r j ω) ω)-Q 0 (raw j 0 ω) =
        Q (r j ω) (Z (r j ω) ω)-Q 0 (Z 0 ω)
      rw [h.1,h.2]
    exact ⟨hm.1.congr heq,(integral_congr_ae heq).symm.trans hm.2⟩
  refine stopped_means_eq_of_dominated_path_limit Z Q z₀ r V
    (Eventually.of_forall (state_initial B hB ℱ hBa hind F w x δ outer S)) hMean ?_ bound hb ?_
  · filter_upwards [hRaw,hDeath,hMono] with ω hRawω hd hm
    by_cases ht : (T : WithTop ℝ≥0) < τ ω
    · obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x δ outer inner S ω T).mp ht
      have hall : (fun k => Q (r k ω) (Z (r k ω) ω)) =ᶠ[atTop] fun _ => Q T (Z T ω) := by
        filter_upwards [eventually_ge_atTop j] with k hkj
        have heq : r k ω = T := min_eq_left (hj.le.trans (hm hkj))
        change Q (r k ω) (Z (r k ω) ω) = Q T (Z T ω)
        rw [heq]
      simpa only [V,ite_eq_left ht] using tendsto_const_nhds.congr' hall.symm
    · have heq : (fun j => Q (r j ω) (raw j (r j ω) ω)) =ᶠ[atTop]
          (fun j => Q (r j ω) (Z (r j ω) ω)) :=
        Eventually.of_forall fun j => congrArg (Q (r j ω)) (hRawω j _ (min_le_right _ _))
      simpa only [V,ite_eq_right ht] using (hd ht).congr' heq
  · intro j
    filter_upwards [hBound j,he j] with ω hb h
    simpa only [h.1] using hb

end InterlacingDiffusions.Stochastic.TwoLevelCompactStage
