module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomCompact
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRow
public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibrePaste
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftStageGeometry

/-! Common-driver comparison and causal readouts for the actual bottom row
of (32). The comparison uses exact (R) strong uniqueness in scale. -/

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
  {a b : ℝ → ℝ} {I : Set ℝ}

section Prefix

variable {σ b : ℝ → ℝ} {r : Ω → ℝ≥0}

/-- An original reflected presentation with zero pushes on its prefix
is the autonomous scalar equation with the same actual integrands. -/
def unreflectedPrefix_of_zero_pushes
    {lo hi : Ω → C(ℝ≥0, ℝ)}
    (U : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lo hi r)
    (hK : ∀ᵐ ω ∂P, ∀ t ≤ r ω, U.lowerPush ω t = 0 ∧ U.upperPush ω t = 0) :
    UnreflectedPrefixEquation P B hB ℱ hBa hind σ b r where
  path := U.path
  noise := U.noise
  drift := U.drift
  adapted := U.adapted
  continuous_path := U.continuous_path
  noise_adapted := U.noise_adapted
  noise_continuous := U.noise_continuous
  drift_adapted := U.drift_adapted
  drift_continuous := U.drift_continuous
  drift_integrable := U.drift_integrable
  noise_prefix := U.noise_prefix
  drift_prefix := U.drift_prefix
  integral_equation := by
    filter_upwards [U.integral_equation,hK] with ω he hk t ht
    simpa only [(hk t ht).1,(hk t ht).2,sub_zero] using he t ht

/-- When no physical contact is allowed on either side, the normalized
Stieltjes regulators vanish on the whole prefix. -/
theorem reflectedPrefix_pushes_zero_of_no_support
    {lo hi : Ω → C(ℝ≥0, ℝ)}
    (U : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lo hi r)
    (hL : ∀ᵐ ω ∂P, ∀ᵐ _ ∂(U.lowerPush ω).measure.restrict (Iic (r ω)), False)
    (hU : ∀ᵐ ω ∂P, ∀ᵐ _ ∂(U.upperPush ω).measure.restrict (Iic (r ω)), False) :
    ∀ᵐ ω ∂P, ∀ t ≤ r ω, U.lowerPush ω t = 0 ∧ U.upperPush ω t = 0 := by
  filter_upwards [U.continuous_lower,U.continuous_upper,U.lower_zero,U.upper_zero,hL,hU]
    with ω hLc hUc hL0 hU0 hl hu t ht
  exact ⟨EqualRegularLeftStage.regulator_zero_through_of_no_contact _ hLc hL0 ht
      (contact := ∅) hl (fun _ _ => notMem_empty _),
    EqualRegularLeftStage.regulator_zero_through_of_no_contact _ hUc hU0 ht
      (contact := ∅) hu (fun _ _ => notMem_empty _)⟩

private def prefixOnInitialEvent
    (U V : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b r)
    (A : Set Ω) (hA : MeasurableSet[ℱ 0] A) :
    UnreflectedPrefixEquation P B hB ℱ hBa hind σ b r := by
  classical
  let k (ω : Ω) : ℕ := if ω ∈ A then 0 else 1
  have hk : Measurable[ℱ 0] k := measurable_const.piecewise hA measurable_const
  let S (i : ℕ) := if i = 0 then U else V
  exact UnreflectedPrefixEquation.pasteInitialNat k hk (τ := fun _ => r) S

private theorem prefixOnInitialEvent_path
    (U V : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b r)
    (A : Set Ω) (hA : MeasurableSet[ℱ 0] A) (t : ℝ≥0) (ω : Ω) :
    (ω ∈ A → (prefixOnInitialEvent U V A hA).path t ω = U.path t ω) ∧
    (ω ∉ A → (prefixOnInitialEvent U V A hA).path t ω = V.path t ω) := by
  classical
  constructor <;> intro hw <;>
    simp [prefixOnInitialEvent,UnreflectedPrefixEquation.pasteInitialNat,hw]

end Prefix

end InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.RandomInitialInteriorFamily

open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ}

variable {c : ℝ} {E : ScalarInteriorExhaustion I c} {ξ : Ω → ℝ}
  (F : RandomInitialInteriorFamily P B hB ℱ hBa hind a b E ξ)

/-- A supplied original scalar equation with the same initial state and
driver agrees with the scalar reference through its closed prefix,
at every time for which the scalar reference is alive. -/
theorem agrees_on_closed_prefix_of_regular
    (R : ScalarDiffusionRegularOn a b I)
    (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    (U : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b
      (boundedClosedExitTime q T))
    (hInit : U.path 0 =ᵐ[P] ξ) :
    ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω,
      (t : WithTop ℝ≥0) < F.lifetime ω → U.path t ω = F.path t ω := by
  have hStage (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω,
      t < F.clock n ω → U.path t ω = F.path t ω := by
    let l := E.lower n
    let u := E.upper n
    let H := scalarInteriorHorizon n
    let V := (F.prefix_data n).equation
    let x := scalarInteriorSensor U.path l u
    let y := scalarInteriorSensor V.path l u
    let z := fun t ω => min (q t ω) (min (x t ω) (y t ω))
    let η := boundedClosedExitTime z (min T H)
    let r := boundedClosedExitTime q T
    let τ := boundedClosedExitTime x H
    let γ := F.clock n
    have hV : V.path = (F.prefix_data n).path := (F.prefix_data n).equation_path
    have hγ : γ = boundedClosedExitTime y H := by
      dsimp only [γ, InterlacingDiffusions.Stochastic.RandomInitialInteriorFamily.clock, y]
      rw [hV]
      rfl
    have hMin (ω : Ω) : η ω = min (r ω) (min (τ ω) (γ ω)) := by
      dsimp only [η,z,r,τ]
      have h := boundedClosedExitTime_min_sensor_horizon x y H H ω
      rw [min_self, ← hγ] at h
      rw [boundedClosedExitTime_min_sensor_horizon, h]
    have hQr (ω : Ω) : η ω ≤ r ω := (hMin ω).trans_le (min_le_left _ _)
    have hU (ω : Ω) : η ω ≤ τ ω :=
      (hMin ω).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hRef (ω : Ω) : η ω ≤ γ ω :=
      (hMin ω).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hxA := scalarInteriorSensor_adapted ℱ U.path l u U.adapted
    have hyA := scalarInteriorSensor_adapted ℱ V.path l u V.adapted
    have hzA : StronglyAdapted ℱ z := fun t =>
      (continuous_fst.min continuous_snd).comp_stronglyMeasurable
        ((hqa t).prodMk ((continuous_fst.min continuous_snd).comp_stronglyMeasurable
          ((hxA t).prodMk (hyA t))))
    have hzC : ∀ᵐ ω ∂P, Continuous (fun t => z t ω) := by
      filter_upwards [hqc,U.continuous_path,V.continuous_path] with ω hq hU hV
      exact hq.min ((scalarInteriorSensor_continuous U.path l u ω hU).min
        (scalarInteriorSensor_continuous V.path l u ω hV))
    let U' := U.scalarRestrict η (Eventually.of_forall hQr)
    let V' := V.scalarRestrict η (Eventually.of_forall hRef)
    have hInU : ∀ᵐ ω ∂P, ∀ t ≤ η ω, U'.path t ω ∈ Icc l u := by
      filter_upwards [hInit,U.continuous_path] with ω h0 hc t ht
      exact scalarInteriorExit_bounds U.path l u H ω hc (scalarInteriorHorizon_pos n)
        (h0.symm ▸ (F.initial_mem n ω).1) (h0.symm ▸ (F.initial_mem n ω).2)
        (ht.trans (hU ω))
    have hInV : ∀ᵐ ω ∂P, ∀ t ≤ η ω, V'.path t ω ∈ Icc l u := by
      apply Eventually.of_forall
      intro ω t ht
      change V.path t ω ∈ Icc l u
      rw [hV]
      exact (F.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n)
        (F.initial_mem n) ω (ht.trans (hRef ω))
    have hInit' : U'.path 0 =ᵐ[P] V'.path 0 := hInit.mono fun ω h =>
      h.trans (by change ξ ω = V.path 0 ω; rw [hV, (F.prefix_data n).initial ω])
    have hAgreement := scalar_unreflected_pathwise_unique_of_regular hB ℱ hBa hind R
      ((E.lower_initial n).trans (E.upper_initial n)).le (E.inside n) hzA hzC
      U' V' hInU hInV hInit'
    filter_upwards [hAgreement,U.continuous_path,F.path_prefix] with ω hEq hC hPatch t htR htG
    have hη : t ≤ η ω := by
      rw [hMin ω]
      refine le_min htR (le_min ?_ htG.le)
      by_contra! hτ
      have he : τ ω ≤ η ω := by
        rw [hMin ω]
        exact le_min (hτ.le.trans htR) (le_min le_rfl (hτ.le.trans htG.le))
      have hc : τ ω < H := hτ.trans_le
        (htG.le.trans ((hγ ▸ boundedClosedExitTime_le y H ω) : γ ω ≤ H))
      have hX := boundedClosedExitTime_touch x H ω (scalarInteriorSensor_continuous U.path l u ω hC) hc
      have hY := boundedClosedExitTime_before y H ω (τ ω)
        (by rw [← hγ]; exact hτ.trans htG)
      have h := hEq (τ ω) he
      change U.path (τ ω) ω = V.path (τ ω) ω at h
      have hxEq : x (τ ω) ω = y (τ ω) ω := by
        dsimp only [x, y, scalarInteriorSensor]
        rw [h]
      exact (not_le_of_gt hY) (hxEq ▸ hX)
    have he := hEq t hη
    change U.path t ω = V.path t ω at he
    rw [hV] at he
    exact he.trans (hPatch n t htG.le).symm
  filter_upwards [ae_all_iff.mpr hStage] with ω h t ht hLive
  obtain ⟨n,hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp hLive
  exact h n t ht hn

/-- The same comparison on an initially measurable chart event, with no
restriction on the supplied starting point on its complement. -/
theorem agrees_on_initialEvent_closed_prefix_of_regular
    (R : ScalarDiffusionRegularOn a b I)
    (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    (U : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b
      (boundedClosedExitTime q T))
    (A : Set Ω) (hA : MeasurableSet[ℱ 0] A)
    (hInit : ∀ᵐ ω ∂P, ω ∈ A → U.path 0 ω = ξ ω) :
    ∀ᵐ ω ∂P, ω ∈ A → ∀ t ≤ boundedClosedExitTime q T ω,
      (t : WithTop ℝ≥0) < F.lifetime ω → U.path t ω = F.path t ω := by
  have hStage (n : ℕ) : ∀ᵐ ω ∂P, ω ∈ A → ∀ t ≤ boundedClosedExitTime q T ω,
      t < F.clock n ω → U.path t ω = F.path t ω := by
    let V := (F.prefix_data n).equation
    let s := scalarInteriorSensor (F.prefix_data n).path (E.lower n) (E.upper n)
    let H := scalarInteriorHorizon n
    let z := fun t ω => min (q t ω) (s t ω)
    let η := boundedClosedExitTime z (min T H)
    have hη (ω : Ω) : η ω = min (boundedClosedExitTime q T ω) (F.clock n ω) :=
      boundedClosedExitTime_min_sensor_horizon q s T H ω
    have hzA : StronglyAdapted ℱ z := fun t =>
      (continuous_fst.min continuous_snd).comp_stronglyMeasurable
        ((hqa t).prodMk ((scalarInteriorSensor_adapted ℱ (F.prefix_data n).path _ _
          (F.prefix_data n).adapted) t))
    have hzC : ∀ᵐ ω ∂P, Continuous (fun t => z t ω) := hqc.mono fun ω h =>
      h.min (scalarInteriorSensor_continuous _ _ _ ω ((F.prefix_data n).continuous_path ω))
    let U' := U.scalarRestrict η (Eventually.of_forall fun ω => (hη ω).trans_le (min_le_left _ _))
    let V' := V.scalarRestrict η (Eventually.of_forall fun ω => (hη ω).trans_le (min_le_right _ _))
    let P' := prefixOnInitialEvent U' V' A hA
    have h0 : P'.path 0 =ᵐ[P] ξ := by
      filter_upwards [hInit] with ω h
      by_cases hm : ω ∈ A
      · exact ((prefixOnInitialEvent_path U' V' A hA 0 ω).1 hm).trans (h hm)
      · refine ((prefixOnInitialEvent_path U' V' A hA 0 ω).2 hm).trans ?_
        change V.path 0 ω = ξ ω
        rw [(F.prefix_data n).equation_path,(F.prefix_data n).initial]
    have he := F.agrees_on_closed_prefix_of_regular R z (min T H) hzA hzC P' h0
    filter_upwards [he] with ω he hω t ht hn
    have hle : t ≤ η ω := (le_min ht hn.le).trans_eq (hη ω).symm
    have hlife := (F.clock_lt_lifetime_coverage ω t).mpr ⟨n,hn⟩
    have hh := he t hle hlife
    exact ((prefixOnInitialEvent_path U' V' A hA t ω).1 hω).symm.trans hh
  filter_upwards [ae_all_iff.mpr hStage] with ω he hω t ht hl
  obtain ⟨n,hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp hl
  exact he n hω t ht hn

end InterlacingDiffusions.Stochastic.RandomInitialInteriorFamily
