module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRowCompact
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedLiveUpperComparison

/-! Open-interval causality of a supplied ranked reflected row with
fixed own initial row, by exact comparison with the compact charts. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory
open MatrixBougerol.RelativeNullAugmentation LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

section Lift

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ 𝒢 : Filtration ℝ≥0 mΩ}
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)} {hBg : ∀ i, StronglyAdapted 𝒢 (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {hindg : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (𝒢 s) P}
  {σ b : ℝ → ℝ} {a c : ℝ} {T : ℝ≥0}
  {l u : ι → Ω → C(ℝ≥0,ℝ)} {ξ : ι → Ω → ℝ}

private def liftCompactRowPrefix
    (C : CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b a c T l u ξ)
    (hFG : ℱ ≤ 𝒢) :
    CompactCoordinatePrefixFamily P B hB 𝒢 hBg hindg σ b a c T l u ξ where
  data := C.data
  equation i := (C.equation i).monotoneFiltrationLift (hBg := hBg i) (hindg := hindg i) hFG
  path_eq := C.path_eq
  lower_eq := C.lower_eq
  upper_eq := C.upper_eq
  walls := C.walls
  initial := C.initial
  domain := C.domain
  continuous := C.continuous
  adapted t := (C.adapted t).mono (hFG t)

end Lift

open SuppliedLiveLowerCharts

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
  (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {n : ℕ} {I : Set ℝ} {c : ℝ}
  (E : ScalarInteriorExhaustion I c)
  (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → ℝ)
  (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ)
  (hXA : StronglyAdapted ℱ X) (hYA : StronglyAdapted ℱ Y)
  (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
  (hYC : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))

local notation "ξ" => fun (_ : Ω) => x
local notation "D" => reflectedRowDriver B
local notation "hξ" => (measurable_const (a := x) : Measurable[ℱ 0] (fun (_ : Ω) => x))
local notation "hD" => reflectedRowDriver_measurable ℱ B hBa
local notation "hY" => fun t => (hYA t).measurable
local notation "𝒢" => reflectedRowCompletedFiltration P ℱ ξ D Y hξ hD hY
local notation "ℱ̄" => relativeFiltration P ℱ

variable {σ b : ℝ → ℝ} (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
  (hσ : ContinuousOn σ I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ z ∈ I, ∀ z' ∈ I, z ≠ z' → (σ z-σ z')^2 ≤ (K : ℝ) * ρ |z-z'|)
  (hx : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i)
  (hXI : ∀ᵐ ω ∂P, ∀ t i, X t ω i ∈ I)
  (hYI : ∀ᵐ ω ∂P, ∀ t, StrictMono (Y t ω) ∧ ∀ k, Y t ω k ∈ I)
  (hInc : ∀ᵐ ω ∂P, ∀ t,
    (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
    (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))
  (hPref : ∀ T : ℝ≥0, Nonempty (SuppliedRankedReflectedPrefix P B hB ℱ hBa hind σ b w X Y (fun _ => T)))

include E hB hind hXA hYA hXC hYC L K hb hσ hρ hnoise hx hXI hYI hInc hPref in
/-- A supplied globally live interior ranked reflected row at a fixed own
start is adapted to its own driver and lower-row input filtration, after
adjoining ambient measurable null sets. The compact comparison also
carries the original regulator supports through each true common cutoff. -/
theorem suppliedLiveReflectedRow_completedAdapted : StronglyAdapted 𝒢 X := by
  have hStart : ∃ z : Fin (n+1) → ℝ, (∀ i, x i ∈ I) ∧
      (∀ k, z k ∈ I) ∧ StrictMono z ∧
      (∀ i k, w.lower i = some k → z k ≤ x i) ∧
      (∀ i k, w.upper i = some k → x i ≤ z k) := by
    have hE : ∀ᵐ ω ∂P, (∀ i, x i ∈ I) ∧
        (∀ k, Y 0 ω k ∈ I) ∧ StrictMono (Y 0 ω) ∧
        (∀ i k, w.lower i = some k → Y 0 ω k ≤ x i) ∧
        (∀ i k, w.upper i = some k → x i ≤ Y 0 ω k) := by
      filter_upwards [hx,hXI,hYI,hInc] with ω h0 hX hLower hinc
      exact ⟨fun i => h0 i ▸ hX 0 i,(hLower 0).2,(hLower 0).1,
        fun i k hk => h0 i ▸ (hinc 0).1 i k hk,fun i k hk => h0 i ▸ (hinc 0).2 i k hk⟩
    obtain ⟨ω,hω⟩ := hE.exists
    exact ⟨Y 0 ω,hω⟩
  obtain ⟨z,hxI,hzI,hzOrder,hzL,hzU⟩ := hStart
  obtain ⟨C⟩ := exists_charts E hxI hzI hzOrder hzL hzU
  obtain ⟨hBG,hIG⟩ := reflectedRow_driver_contract ℱ B hBa hind ξ stronglyMeasurable_const Y hY
  have hGle : 𝒢 ≤ ℱ̄ :=
    reflectedRowCompletedFiltration_le_relativeFiltration P ℱ ξ D Y hξ hD hY
  have hBA : ∀ i, StronglyAdapted ℱ̄ (B i) :=
    fun i => stronglyAdapted_mono P ℱ (B i) (hBa i)
  have hIA : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ̄ s) P :=
    fun i _ _ hst => indep_relativeCompletion_right P (hind i _ _ hst)
  have hNull := reflectedRowCompletedFiltration_null_initial P ℱ ξ D Y hξ hD hY
  have hYsmall : StronglyAdapted 𝒢 Y := by
    intro t
    let : MeasurableSpace Ω := (𝒢) t
    exact (reflectedRowCompletedFiltration_lower_measurable P ℱ ξ D Y hξ hD hY t).stronglyMeasurable
  obtain ⟨Z,hZA,hZC,hZY⟩ := exists_continuous_adapted_version P (𝒢) Y hYsmall hYC hNull z
  have hZI : ∀ᵐ ω ∂P, ∀ t, StrictMono (Z t ω) ∧ ∀ k, Z t ω k ∈ I := by
    filter_upwards [hZY,hYI] with ω he h t
    rw [he t]
    exact h t
  have hZInc : ∀ᵐ ω ∂P, ∀ t,
      (∀ i k, w.lower i = some k → Z t ω k ≤ X t ω i) ∧
      (∀ i k, w.upper i = some k → X t ω i ≤ Z t ω k) := by
    filter_upwards [hZY,hInc] with ω he h t
    rw [he t]
    exact h t
  obtain ⟨S⟩ := C.exists_prefixes_of_continuousNoise Z (𝒢) hZA hZC hσ L K hb hρ hnoise
    B hB hBG hIG hNull
  have hAgree (j : ℕ) : ∀ᵐ ω ∂P,
      Fits w x (C.dual.lower j) (C.dual.upper j) (Z 0 ω) →
      ∀ t ≤ C.jointClock Z X j ω, ∀ i, ((S j).equation i).path t ω = X t ω i := by
    let T := scalarInteriorHorizon j
    obtain ⟨U⟩ := hPref T
    let U' : SuppliedRankedReflectedPrefix P B hB ℱ̄ hBA hIA σ b w X Z (fun _ => T) :=
      { lower := U.lower
        upper := U.upper
        equation := fun i => (U.equation i).monotoneFiltrationLift (le_relativeFiltration P ℱ)
        path_eq := U.path_eq
        lower_rank := fun i => by
          filter_upwards [U.lower_rank i,hZY] with ω h he
          exact h.mono fun t ⟨k,hk,hi⟩ => ⟨k,hk,hi.trans (congrFun (he t).symm k)⟩
        upper_rank := fun i => by
          filter_upwards [U.upper_rank i,hZY] with ω h he
          exact h.mono fun t ⟨k,hk,hi⟩ => ⟨k,hk,hi.trans (congrFun (he t).symm k)⟩ }
    let V := liftCompactRowPrefix (hBg := hBA) (hindg := hIA) (S j) hGle
    have hZA' : StronglyAdapted ℱ̄ Z := fun t => (hZA t).mono (hGle t)
    have hXA' : StronglyAdapted ℱ̄ X := stronglyAdapted_mono P ℱ X hXA
    have hEq := C.supplied_live_upper_agreement Z hZA' hZC j V U'
      hXA' hXC hx (Eventually.of_forall fun ω _ => C.clock_le_horizon Z j ω)
      (hZInc.mono fun _ h _ t _ => h t) L K hb hρ hnoise
    exact hEq.mono fun _ h hfit t ht i => ((h hfit).2 t ht i).1
  have hLim (t : ℝ≥0) : ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop,
      (fun i => ((S j).equation i).path t ω) = X t ω := by
    filter_upwards [ae_all_iff.mpr hAgree,hZI,hZInc,hXC,hXI,hx] with ω he hzi hinc hxc hxi h0
    have hL (i k) (hk : w.lower i = some k) : Z 0 ω k ≤ x i := h0 i ▸ (hinc 0).1 i k hk
    have hU (i k) (hk : w.upper i = some k) : x i ≤ Z 0 ω k := h0 i ▸ (hinc 0).2 i k hk
    filter_upwards [C.eventually_lt_jointClock Z X ω t (hZC ω) hxc
      (fun s _ => (hzi s).1) (fun s _ => (hzi s).2) (fun s _ => hxi s) hL hU] with j hj
    exact funext fun i => he j hj.1 t hj.2.le i
  apply stronglyAdapted_of_measurable_modifications P
    (reflectedRowHistoryFiltration ℱ ξ D Y hξ hD hY) X
    (fun t => ((hXA t).mono (ℱ.le t)).measurable)
  -- The chart sequence already uses the completed input filtration.
  -- Its pointwise limit is a modification adapted to the same filtration.
  intro t
  let V (ω : Ω) := limUnder atTop (fun j => fun i => ((S j).equation i).path t ω)
  have hVA : StronglyMeasurable[(𝒢) t] V := by
    let : MeasurableSpace Ω := (𝒢) t
    exact StronglyMeasurable.limUnder fun j => (S j).adapted t
  have hEq : X t =ᵐ[P] V := by
    filter_upwards [hLim t] with ω h
    have he : (fun _ : ℕ => X t ω) =ᶠ[atTop]
        (fun j => fun i => ((S j).equation i).path t ω) := EventuallyEq.symm h
    exact (tendsto_const_nhds.congr' he).limUnder_eq.symm
  exact (exists_measurable_factor_of_relativeCompletion P (reflectedRowHistory ξ D Y t) V hVA).elim
    fun f ⟨hf,he⟩ => ⟨f ∘ reflectedRowHistory ξ D Y t,
      (hf.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable,hEq.trans he⟩

include E hB hind hXA hYA hXC hYC L K hb hσ hρ hnoise hx hXI hYI hInc hPref in
/-- On every closed deterministic horizon the actual supplied live
upper path is a measurable function of its own finite input prefix. -/
theorem suppliedLiveReflectedRow_factorsThrough_inputPrefix (T : ℝ≥0) :
    ∃ F : ReflectedRowHistory (ι → ℝ) (ι → ℝ) (Fin (n+1) → ℝ) T → Iic T → (ι → ℝ),
      Measurable F ∧ ∀ᵐ ω ∂P, ∀ t : Iic T, X t.val ω =
        F (reflectedRowHistory ξ D Y T ω) t := by
  have hA := suppliedLiveReflectedRow_completedAdapted ℱ B hB hBa hind E w x X Y hXA hYA
    hXC hYC L K hb hσ hρ hnoise hx hXI hYI hInc hPref
  exact exists_measurable_reflectedRow_historyFactor P ℱ ξ D Y hξ hD hY X T
    (fun t ht => (hA t).mono ((𝒢).mono ht))
    (hXC.mono fun _ h => h.comp continuous_subtype_val)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
