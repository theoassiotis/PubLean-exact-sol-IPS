module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRowInitialEvent
public import LaguerreEvolution.Internal.JacobiClosedGapExit
public import InterlacingDiffusions.Stochastic.RegulatorAdaptedCompactPrefix

/-! Causality of a supplied live open-interval reflected row with random
initial data. On each compact chart the initial clipping is read at zero,
and the stopped comparison keeps the original contact equations. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open MatrixBougerol.RelativeNullAugmentation LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private def clipCausalChart (a c x : ℝ) : ℝ := max a (min c x)

private theorem clipCausalChart_mem {a c : ℝ} (h : a ≤ c) (x : ℝ) :
    clipCausalChart a c x ∈ Icc a c :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

private theorem clipCausalChart_eq {a c x : ℝ} (h : x ∈ Icc a c) :
    clipCausalChart a c x = x := by
  unfold clipCausalChart
  rw [min_eq_right h.2,max_eq_right h.1]

private theorem eventually_compactCausalChart {κ : Type*} [Finite κ]
    {I : Set ℝ} {c : ℝ} (E : ScalarInteriorExhaustion I c)
    (T : ℝ≥0) (V : ℝ≥0 → κ → ℝ) (hV : Continuous V)
    (hI : ∀ s ≤ T, ∀ i, V s i ∈ I) :
    ∀ᶠ j : ℕ in atTop, ∀ s ≤ T, ∀ i, V s i ∈ Ioo (E.lower j) (E.upper j) := by
  let A := ⋃ i : κ, (fun s => V s i) '' Icc (0 : ℝ≥0) T
  have hCompact : IsCompact A :=
    isCompact_iUnion fun i => isCompact_Icc.image ((continuous_apply i).comp hV)
  have hA : A ⊆ I := by
    intro z hz
    obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp hz
    exact hI s hs.2 i
  obtain ⟨j,hj⟩ := E.eventually_contains_compact hCompact hA
  refine eventually_atTop.mpr ⟨j,fun k hk s hs i => ?_⟩
  exact hj k hk (mem_iUnion.mpr ⟨i,mem_image_of_mem _ ⟨bot_le,hs⟩⟩)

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
local notation "hD" => reflectedRowDriver_measurable ℱ B hBa
local notation "hY" => fun t => (hYA t).measurable
local notation "𝒢" => reflectedRowCompletedFiltration P ℱ ξ D Y hξ.measurable hD hY
local notation "ℱ̄" => relativeFiltration P ℱ

variable {σ b : ℝ → ℝ} (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
  (hσ : ContinuousOn σ I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ z ∈ I, ∀ z' ∈ I, z ≠ z' → (σ z-σ z')^2 ≤ (K : ℝ) * ρ |z-z'|)
  (hx : X 0 =ᵐ[P] ξ)
  (hXI : ∀ᵐ ω ∂P, ∀ t i, X t ω i ∈ I)
  (hYI : ∀ᵐ ω ∂P, ∀ t, StrictMono (Y t ω) ∧ ∀ k, Y t ω k ∈ I)
  (hInc : ∀ᵐ ω ∂P, ∀ t,
    (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
    (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))
  (hPref : ∀ T : ℝ≥0, Nonempty (SuppliedRankedReflectedPrefix P B hB ℱ hBa hind σ b w X Y (fun _ => T)))

include E hB hind hξ hXA hYA hXC hYC L K hb hσ hρ hnoise hx hXI hYI hInc in
/-- The position and the two individual contact regulators of any supplied
prefix are read from the same causal inputs at each time within its cap. -/
theorem suppliedRandomLiveReflectedRow_fixedTimeDataFactor
    (T₀ : ℝ≥0) (U : SuppliedRankedReflectedPrefix P B hB ℱ hBa hind σ b w X Y (fun _ => T₀))
    (T : ℝ≥0) (hT₀ : T ≤ T₀) :
    ∃ F : ReflectedRowHistory (ι → ℝ) (ι → ℝ) (Fin (n+1) → ℝ) T → (ι → ℝ × ℝ × ℝ),
      Measurable F ∧ ∀ᵐ ω ∂P,
        (fun i => (X T ω i,(U.equation i).lowerPush ω T,(U.equation i).upperPush ω T)) =
          F (reflectedRowHistory ξ D Y T ω) := by
  obtain ⟨E',hp⟩ := E.exists_strictly_padded
  obtain ⟨hBG,hIG⟩ := reflectedRow_driver_contract ℱ B hBa hind ξ hξ Y hY
  have hGle : 𝒢 ≤ ℱ̄ :=
    reflectedRowCompletedFiltration_le_relativeFiltration P ℱ ξ D Y hξ.measurable hD hY
  have hBA : ∀ i, StronglyAdapted ℱ̄ (B i) :=
    fun i => stronglyAdapted_mono P ℱ (B i) (hBa i)
  have hIA : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ̄ s) P :=
    fun i _ _ hst => indep_relativeCompletion_right P (hind i _ _ hst)
  have hNull := reflectedRowCompletedFiltration_null_initial P ℱ ξ D Y hξ.measurable hD hY
  have hYsmall : StronglyAdapted 𝒢 Y := by
    intro t
    let : MeasurableSpace Ω := (𝒢) t
    exact (reflectedRowCompletedFiltration_lower_measurable P ℱ ξ D Y hξ.measurable hD hY t).stronglyMeasurable
  obtain ⟨Z,hZA,hZC,hZY⟩ := SuppliedLiveLowerCharts.exists_continuous_adapted_version P (𝒢) Y
    hYsmall hYC hNull 0
  have hξG : StronglyMeasurable[(𝒢) 0] ξ := by
    let : MeasurableSpace Ω := (𝒢) 0
    exact (reflectedRowCompletedFiltration_initial_measurable P ℱ ξ D Y hξ.measurable hD hY).stronglyMeasurable
  have hEach (i : ι) :
      ∃ F : ReflectedRowHistory (ι → ℝ) (ι → ℝ) (Fin (n+1) → ℝ) T → ℝ × ℝ × ℝ,
        Measurable F ∧ ∀ᵐ ω ∂P,
          (X T ω i,(U.equation i).lowerPush ω T,(U.equation i).upperPush ω T) =
            F (reflectedRowHistory ξ D Y T ω) := by
    let : MeasurableSpace Ω := (𝒢) T
    let f (t : ℝ≥0) (ω : Ω) : ℝ := X t ω i
    have hfA : StronglyAdapted ℱ̄ f := fun t =>
      (continuous_apply i).comp_stronglyMeasurable ((hXA t).mono (le_relativeFiltration P ℱ t))
    have hfC : ∀ᵐ ω ∂P, Continuous (fun t => f t ω) :=
      hXC.mono fun _ h => (continuous_apply i).comp h
    let V := (U.equation i).monotoneFiltrationLift (hBg := hBA i) (hindg := hIA i) (le_relativeFiltration P ℱ)
    let δ (j : ℕ) : ℝ := min (E.lower j-E'.lower j) (min (E'.upper j-E.upper j) (1/(j+1 : ℝ)))
    have hδ (j : ℕ) : 0 < δ j :=
      lt_min (sub_pos.mpr (hp j).1) (lt_min (sub_pos.mpr (hp j).2) (by positivity))
    have hδL (j : ℕ) : δ j ≤ E.lower j-E'.lower j := min_le_left _ _
    have hδU (j : ℕ) : δ j ≤ E'.upper j-E.upper j := (min_le_right _ _).trans (min_le_left _ _)
    have hδ0 : Tendsto δ atTop (𝓝 0) := by
      refine squeeze_zero (fun j => (hδ j).le) (fun j => (min_le_right _ _).trans (min_le_right _ _)) ?_
      have hT := tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop :
          Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop)
      change Tendsto (fun j : ℕ => ((j : ℝ)+1)⁻¹) atTop (𝓝 0) at hT
      simpa only [one_div] using hT
    let low (j : ℕ) (z : Fin (n+1) → ℝ) := (w.lower i).elim (E'.lower j) z
    let high (j : ℕ) (z : Fin (n+1) → ℝ) := (w.upper i).elim (E'.upper j) z
    have hLow (j : ℕ) : Continuous (low j) := by
      cases h : w.lower i <;> simp [low,h,continuous_const,continuous_apply]
    have hHigh (j : ℕ) : Continuous (high j) := by
      cases h : w.upper i <;> simp [high,h,continuous_const,continuous_apply]
    let p (j : ℕ) (r : ℝ) (z : Fin (n+1) → ℝ) : ℝ :=
      min (min (r-E.lower j) (E.upper j-r))
        (min (compactVectorSensor (E.lower j) (E.upper j) z) (high j z-low j z-δ j))
    have hP (j : ℕ) : Continuous (fun q : ℝ × (Fin (n+1) → ℝ) => p j q.1 q.2) :=
      ((continuous_fst.sub continuous_const).min (continuous_const.sub continuous_fst)).min
        (((compactVectorSensor_continuous _ _).comp continuous_snd).min
          (((hHigh j).comp continuous_snd).sub ((hLow j).comp continuous_snd) |>.sub continuous_const))
    let A (j : ℕ) := {ω | 0 ≤ p j (ξ ω i) (Z 0 ω)}
    have hA (j : ℕ) : MeasurableSet[ℱ̄ 0] (A j) := by
      let : MeasurableSpace Ω := ℱ̄ 0
      have hm := (hP j).measurable.comp
        (((continuous_apply i).comp_stronglyMeasurable (hξG.mono (hGle 0))).measurable.prodMk
          ((hZA 0).mono (hGle 0)).measurable)
      exact measurableSet_le measurable_const hm
    let q (j : ℕ) (s : ℝ≥0) (ω : Ω) := p j (f s ω) (Z s ω)
    have hqA (j : ℕ) : StronglyAdapted ℱ̄ (q j) := fun s =>
      (hP j).comp_stronglyMeasurable ((hfA s).prodMk ((hZA s).mono (hGle s)))
    have hqC (j : ℕ) : ∀ᵐ ω ∂P, Continuous (fun s => q j s ω) :=
      hfC.mono fun ω h => (hP j).comp (h.prodMk (hZC ω))
    let τ (j : ℕ) := boundedClosedExitTime (q j) T
    have hThrough (j : ℕ) : ∀ᵐ ω ∂P, ω ∈ A j → ∀ s ≤ τ j ω,
        f s ω ∈ Icc (E.lower j) (E.upper j) ∧
        (∀ k, Z s ω k ∈ Icc (E.lower j) (E.upper j)) ∧ δ j ≤ high j (Z s ω)-low j (Z s ω) := by
      filter_upwards [hqC j,hx] with ω hc h0 hω s hs
      have hIni : 0 ≤ q j 0 ω := by
        change 0 ≤ p j (X 0 ω i) (Z 0 ω)
        rw [h0]
        exact hω
      have h := boundedClosedExitTime_nonneg_through (q j) T ω hc hIni s hs
      change 0 ≤ min (_ : ℝ) _ at h
      have h1 := (le_min_iff.mp h).1
      have h2 := (le_min_iff.mp h).2
      exact ⟨⟨sub_nonneg.mp (le_min_iff.mp h1).1,sub_nonneg.mp (le_min_iff.mp h1).2⟩,
        compactVectorSensor_nonneg_iff.mp (le_min_iff.mp h2).1,sub_nonneg.mp (le_min_iff.mp h2).2⟩
    let l (j : ℕ) (ω : Ω) : C(ℝ≥0,ℝ) :=
      ⟨fun s => clipCausalChart (E'.lower j) (E'.upper j-δ j) (low j (Z s ω)),
        continuous_const.max (continuous_const.min ((hLow j).comp (hZC ω)))⟩
    let u (j : ℕ) (ω : Ω) : C(ℝ≥0,ℝ) :=
      ⟨fun s => max (l j ω s+δ j) (clipCausalChart (E'.lower j) (E'.upper j) (high j (Z s ω))),
        ((l j ω).continuous.add continuous_const).max
          (continuous_const.max (continuous_const.min ((hHigh j).comp (hZC ω))))⟩
    have hpc (j : ℕ) : E'.lower j ≤ E'.upper j :=
      ((E'.lower_initial j).trans (E'.upper_initial j)).le
    have hpcδ (j : ℕ) : E'.lower j ≤ E'.upper j - δ j := by
      have h := hδU j
      linarith only [h,(hp j).1,E.lower_initial j,E.upper_initial j]
    have hSep (j : ℕ) (ω : Ω) (s : ℝ≥0) : l j ω s < u j ω s :=
      (lt_add_of_pos_right _ (hδ j)).trans_le (le_max_left _ _)
    have hBounds (j : ℕ) (ω : Ω) (s : ℝ≥0) : E'.lower j ≤ l j ω s ∧ u j ω s ≤ E'.upper j := by
      have hl := clipCausalChart_mem (hpcδ j) (low j (Z s ω))
      have hu := clipCausalChart_mem (hpc j) (high j (Z s ω))
      have hL : l j ω s ≤ E'.upper j - δ j := hl.2
      exact ⟨hl.1,max_le (by linarith only [hL]) hu.2⟩
    have hLA (j : ℕ) : StronglyAdapted 𝒢 (fun s ω => l j ω s) := fun s =>
      (continuous_const.max (continuous_const.min (hLow j))).comp_stronglyMeasurable (hZA s)
    have hUA (j : ℕ) : StronglyAdapted 𝒢 (fun s ω => u j ω s) := fun s =>
      (continuous_fst.max continuous_snd).comp_stronglyMeasurable
        (((hLA j s).add stronglyMeasurable_const).prodMk
          ((continuous_const.max (continuous_const.min (hHigh j))).comp_stronglyMeasurable (hZA s)))
    have hWall (j : ℕ) : ∀ᵐ ω ∂P, ω ∈ A j → ∀ s ≤ τ j ω,
        l j ω s = low j (Z s ω) ∧ u j ω s = high j (Z s ω) := by
      filter_upwards [hThrough j] with ω h hω s hs
      have hZ := (h hω s hs).2.1
      have hGap := (h hω s hs).2.2
      have hLL : low j (Z s ω) ∈ Icc (E'.lower j) (E'.upper j-δ j) := by
        cases hk : w.lower i with
        | none => simpa [low,hk] using hpcδ j
        | some k =>
          simp only [low,hk,Option.elim_some]
          exact ⟨(hp j).1.le.trans (hZ k).1,by linarith only [(hZ k).2,hδU j]⟩
      have hUU : high j (Z s ω) ∈ Icc (E'.lower j) (E'.upper j) := by
        cases hk : w.upper i with
        | none => simpa [high,hk] using hpc j
        | some k =>
          simp only [high,hk,Option.elim_some]
          exact ⟨(hp j).1.le.trans (hZ k).1,(hZ k).2.trans (hp j).2.le⟩
      have hL : l j ω s = low j (Z s ω) := clipCausalChart_eq hLL
      refine ⟨hL,?_⟩
      change max (l j ω s+δ j) (clipCausalChart (E'.lower j) (E'.upper j) (high j (Z s ω))) = _
      rw [hL,clipCausalChart_eq hUU,max_eq_right]
      linarith only [hGap]
    let v (j : ℕ) (ω : Ω) := clipCausalChart (l j ω 0) (u j ω 0) (ξ ω i)
    have hvA (j : ℕ) : StronglyMeasurable[(𝒢) 0] (v j) := by
      let : MeasurableSpace Ω := (𝒢) 0
      exact ((hLA j 0).measurable.max ((hUA j 0).measurable.min
        ((continuous_apply i).comp_stronglyMeasurable hξG).measurable)).stronglyMeasurable
    have hv (j : ℕ) (ω : Ω) : v j ω ∈ Icc (l j ω 0) (u j ω 0) := clipCausalChart_mem (hSep j ω 0).le _
    have hCons (j : ℕ) := exists_compact_reflected_prefix_equation (hB i) (𝒢) (hBG i) (hIG i) hNull
      b σ (E'.lower j) (E'.upper j) (hpc j) L (hb.mono (E'.inside j)) (hσ.mono (E'.inside j))
      hρ K (fun x hx y hy => hnoise x (E'.inside j hx) y (E'.inside j hy))
      (v j) (hvA j) (l j) (u j) (fun s => (hLA j s).measurable) (fun s => (hUA j s).measurable)
      T (fun ω s _ => hSep j ω s) (fun ω => (hv j ω).1) (fun ω => (hv j ω).2)
      (fun ω s _ => hBounds j ω s)
    choose G S hPath hLower hUpper hWalls hStart hDom using hCons
    have hPushA (j : ℕ) : StronglyAdapted 𝒢 (fun t ω => (S j).lowerPush ω t) ∧
        StronglyAdapted 𝒢 (fun t ω => (S j).upperPush ω t) := by
      have hXData : StronglyAdapted 𝒢 (additiveReflectedPath (G j)) := hPath j ▸ (S j).adapted
      have hNet : StronglyAdapted 𝒢 (fun t ω =>
          additiveReflectedLower (G j) ω t - additiveReflectedUpper (G j) ω t) := by
        rw [← hLower j, ← hUpper j]
        exact (S j).regulator_adapted
      rw [hLower j,hUpper j]
      exact stronglyAdapted_frozen_reflectedData_regulators (𝒢) (l j) (u j) T (G j)
        (hWalls j) (hLA j).adapted (hUA j).adapted hXData hNet
    have hAgree (j : ℕ) : ∀ᵐ ω ∂P, ω ∈ A j → ∀ s ≤ τ j ω,
        ((S j).path s ω,(S j).lowerPush ω s,(S j).upperPush ω s) =
          (f s ω,(U.equation i).lowerPush ω s,(U.equation i).upperPush ω s) := by
      let Sj := (S j).monotoneFiltrationLift (hBg := hBA i) (hindg := hIA i) hGle
      have hCap : ∀ᵐ ω ∂P, τ j ω ≤ T := Eventually.of_forall (boundedClosedExitTime_le (q j) T)
      let Rj := Sj.restrictPrefix (τ j) hCap (l j) (u j)
        (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
      have hVF : ∀ᵐ ω ∂P, ∀ s ≤ τ j ω, V.path s ω = f s ω := by
        filter_upwards [U.path_eq] with ω hp s hs
        exact hp s ((hs.trans (boundedClosedExitTime_le (q j) T ω)).trans hT₀) i
      have hLV : ∀ᵐ ω ∂P, ω ∈ A j → ∀ s ≤ τ j ω, l j ω s ≤ V.path s ω := by
        filter_upwards [hVF,hInc,hZY,hWall j,hThrough j] with ω hf hinc hz hw hh hω s hs
        rw [hf s hs,(hw hω s hs).1,hz s]
        cases hk : w.lower i with
        | none =>
          simpa only [low,hk,Option.elim_none] using (hp j).1.le.trans (hh hω s hs).1.1
        | some k => simpa only [low,hk,Option.elim_some,f] using (hinc s).1 i k hk
      have hUV : ∀ᵐ ω ∂P, ω ∈ A j → ∀ s ≤ τ j ω, V.path s ω ≤ u j ω s := by
        filter_upwards [hVF,hInc,hZY,hWall j,hThrough j] with ω hf hinc hz hw hh hω s hs
        rw [hf s hs,(hw hω s hs).2,hz s]
        cases hk : w.upper i with
        | none =>
          simpa only [high,hk,Option.elim_none] using (hh hω s hs).1.2.trans (hp j).2.le
        | some k => simpa only [high,hk,Option.elim_some,f] using (hinc s).2 i k hk
      have hLC : ∀ᵐ ω ∂P, ω ∈ A j →
          ∀ᵐ s ∂(V.lowerPush ω).measure.restrict (Iic (τ j ω)), V.path s ω = l j ω s := by
        filter_upwards [U.lower_rank i,hVF,hWall j,hZY] with ω h hf hw hz hω
        have he := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr
          ((boundedClosedExitTime_le (q j) T ω).trans hT₀)) h
        filter_upwards [he,ae_restrict_mem measurableSet_Iic] with s hs hτ
        obtain ⟨k,hk,hk'⟩ := hs
        rw [hf s hτ,(hw hω s hτ).1,hz s]
        simpa only [low,hk,Option.elim_some] using hk'
      have hUC : ∀ᵐ ω ∂P, ω ∈ A j →
          ∀ᵐ s ∂(V.upperPush ω).measure.restrict (Iic (τ j ω)), V.path s ω = u j ω s := by
        filter_upwards [U.upper_rank i,hVF,hWall j,hZY] with ω h hf hw hz hω
        have he := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr
          ((boundedClosedExitTime_le (q j) T ω).trans hT₀)) h
        filter_upwards [he,ae_restrict_mem measurableSet_Iic] with s hs hτ
        obtain ⟨k,hk,hk'⟩ := hs
        rw [hf s hτ,(hw hω s hτ).2,hz s]
        simpa only [high,hk,Option.elim_some] using hk'
      classical
      let Wj := initialEventReflectedPrefix V Rj (A j) (hA j)
        (hCap.mono fun _ h _ => h.trans hT₀) hLV hUV hLC hUC
      have hWDom : ∀ᵐ ω ∂P, ∀ s ≤ τ j ω, Wj.path s ω ∈ Icc (E'.lower j) (E'.upper j) := by
        filter_upwards [hLV,hUV] with ω hl hu s hs
        by_cases he : ω ∈ A j
        · change (A j).piecewise (V.path s) (Rj.path s) ω ∈ _
          rw [piecewise_eq_of_mem _ _ _ he]
          exact ⟨(hBounds j ω s).1.trans (hl he s hs),(hu he s hs).trans (hBounds j ω s).2⟩
        · change (A j).piecewise (V.path s) (Rj.path s) ω ∈ _
          rw [piecewise_eq_of_notMem _ _ _ he]
          exact hDom j ω s
      have hRDom : ∀ᵐ ω ∂P, ∀ s ≤ τ j ω, Rj.path s ω ∈ Icc (E'.lower j) (E'.upper j) :=
        Eventually.of_forall fun ω s _ => hDom j ω s
      have hInit : Wj.path 0 =ᵐ[P] Rj.path 0 := by
        filter_upwards [hLV,hUV,hVF,hx] with ω hl hu hf h0
        by_cases he : ω ∈ A j
        · change (A j).piecewise (V.path 0) (Rj.path 0) ω = (S j).path 0 ω
          rw [piecewise_eq_of_mem _ _ _ he,hStart j ω]
          have hξ' : V.path 0 ω = ξ ω i := (hf 0 bot_le).trans (congrFun h0 i)
          rw [hξ']
          change ξ ω i = clipCausalChart (l j ω 0) (u j ω 0) (ξ ω i)
          exact (clipCausalChart_eq ⟨hξ' ▸ hl he 0 bot_le,hξ' ▸ hu he 0 bot_le⟩).symm
        · exact piecewise_eq_of_notMem _ _ _ he
      have hUnique := Wj.path_push_unique_of_contact Rj (q := q j) (T := T) (hqA j) (hqC j)
        hρ K (fun x hx y hy => hnoise x (E'.inside j hx) y (E'.inside j hy))
        hWDom hRDom L (hb.mono (E'.inside j)) hInit
        (Eventually.of_forall fun ω s _ => hSep j ω s)
      filter_upwards [hUnique,hVF] with ω hu hf he s hs
      obtain ⟨h1,h2,h3⟩ := hu s hs
      change (A j).piecewise (V.path s) (Rj.path s) ω = (S j).path s ω at h1
      change (A j).piecewise V.lowerPush Rj.lowerPush ω s = (S j).lowerPush ω s at h2
      change (A j).piecewise V.upperPush Rj.upperPush ω s = (S j).upperPush ω s at h3
      rw [piecewise_eq_of_mem _ _ _ he] at h1 h2 h3
      exact Prod.ext (h1.symm.trans (hf s hs)) (Prod.ext h2.symm h3.symm)
    have hLim : ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop,
        ((S j).path T ω,(S j).lowerPush ω T,(S j).upperPush ω T) =
          (X T ω i,(U.equation i).lowerPush ω T,(U.equation i).upperPush ω T) := by
      filter_upwards [ae_all_iff.mpr hAgree,hXC,hXI,hZY,hYI,hx] with ω hag hxc hxi hz hy h0
      have hGap : ∀ᶠ j : ℕ in atTop, ∀ s ≤ T, δ j < high j (Z s ω)-low j (Z s ω) := by
        cases hL : w.lower i <;> cases hU : w.upper i
        · exact Eventually.of_forall fun j s _ => by
            simp only [low,high,hL,hU,Option.elim_none]
            linarith only [hδU j,(hp j).1,E.lower_initial j,E.upper_initial j]
        · rename_i k
          filter_upwards [eventually_compactCausalChart E T (fun s => Z s ω) (hZC ω)
            (fun s _ => (hz s).symm ▸ (hy s).2)] with j hj s hs
          simp only [high,low,hL,hU,Option.elim_none,Option.elim_some]
          linarith only [hδL j,(hj s hs k).1]
        · rename_i k
          filter_upwards [eventually_compactCausalChart E T (fun s => Z s ω) (hZC ω)
            (fun s _ => (hz s).symm ▸ (hy s).2)] with j hj s hs
          simp only [high,low,hL,hU,Option.elim_none,Option.elim_some]
          linarith only [hδU j,(hj s hs k).2]
        · rename_i k m
          let g (s : ℝ≥0) := Z s ω m-Z s ω k
          have hg : Continuous g := ((continuous_apply m).comp (hZC ω)).sub
            ((continuous_apply k).comp (hZC ω))
          obtain ⟨s,hs,hMin⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ≥0) T)).exists_isMinOn
            ⟨0,bot_le,bot_le⟩ hg.continuousOn
          have hPos : 0 < g s := by
            change 0 < Z s ω m - Z s ω k
            rw [hz s]
            exact sub_pos.mpr ((hy s).1 (w.ordered i k m hL hU))
          filter_upwards [hδ0.eventually (Iio_mem_nhds hPos)] with j hj r hr
          simpa only [high,low,hL,hU,Option.elim_some] using
            hj.trans_le (isMinOn_iff.mp hMin r ⟨bot_le,hr⟩)
      filter_upwards [eventually_compactCausalChart E T (fun s => X s ω) hxc (fun s _ => hxi s),
        eventually_compactCausalChart E T (fun s => Z s ω) (hZC ω) (fun s _ => (hz s).symm ▸ (hy s).2),hGap]
        with j hX hZ hG
      have hPos (s : ℝ≥0) (hs : s ≤ T) : 0 < q j s ω :=
        lt_min (lt_min (sub_pos.mpr (hX s hs i).1) (sub_pos.mpr (hX s hs i).2))
          (lt_min (compactVectorSensor_pos_iff.mpr (hZ s hs)) (sub_pos.mpr (hG s hs)))
      have hAω : ω ∈ A j := by
        change 0 ≤ p j (ξ ω i) (Z 0 ω)
        rw [← h0]
        exact (hPos 0 bot_le).le
      have hT : T ≤ τ j ω := by
        by_contra! hh
        have hC : Continuous (fun s => q j s ω) := (hP j).comp
          (((continuous_apply i).comp hxc).prodMk (hZC ω))
        exact (hPos (τ j ω) hh.le).not_ge (boundedClosedExitTime_touch (q j) T ω hC hh)
      exact hag j hAω T hT
    let g (ω : Ω) := limUnder atTop (fun j => ((S j).path T ω,(S j).lowerPush ω T,(S j).upperPush ω T))
    have hg : StronglyMeasurable[(𝒢) T] g := StronglyMeasurable.limUnder fun j =>
      ((S j).adapted T).prodMk (((hPushA j).1 T).prodMk ((hPushA j).2 T))
    have he : (fun ω => (X T ω i,(U.equation i).lowerPush ω T,(U.equation i).upperPush ω T)) =ᵐ[P] g := by
      filter_upwards [hLim] with ω h
      have hEq : (fun _ : ℕ => (X T ω i,(U.equation i).lowerPush ω T,(U.equation i).upperPush ω T)) =ᶠ[atTop]
          (fun j => ((S j).path T ω,(S j).lowerPush ω T,(S j).upperPush ω T)) := EventuallyEq.symm h
      exact (tendsto_const_nhds.congr' hEq).limUnder_eq.symm
    obtain ⟨F,hFm,hF⟩ := exists_measurable_factor_of_relativeCompletion P (reflectedRowHistory ξ D Y T) g hg
    exact ⟨F,hFm,he.trans hF⟩
  choose F hF hEq using hEach
  refine ⟨fun p i => F i p,Measurable.of_eval hF,?_⟩
  filter_upwards [ae_all_iff.mpr hEq] with ω hw
  exact funext hw

include E hB hind hξ hXA hYA hXC hYC L K hb hσ hρ hnoise hx hXI hYI hInc hPref in
/-- The supplied globally live reflected upper row is adapted to the
completed filtration of its own finite inputs. -/
theorem suppliedRandomLiveReflectedRow_completedAdapted : StronglyAdapted 𝒢 X := by
  intro t
  obtain ⟨U⟩ := hPref t
  obtain ⟨F,hF,hEq⟩ := suppliedRandomLiveReflectedRow_fixedTimeDataFactor ℱ B hB hBa hind
    E w ξ hξ X Y hXA hYA hXC hYC L K hb hσ hρ hnoise hx hXI hYI hInc t U t le_rfl
  let project (p : ι → ℝ × ℝ × ℝ) (i : ι) : ℝ := (p i).1
  have hm : Measurable project := Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  have hXf : X t =ᵐ[P] project ∘ F ∘ reflectedRowHistory ξ D Y t :=
    hEq.mono fun ω h => congrArg project h
  exact (measurable_of_ae_eq P _ ((hXA t).mono (ℱ.le t)).measurable
    ((hm.comp hF).comp (Measurable.of_comap_le le_rfl)) hXf).stronglyMeasurable

include E hB hind hξ hXA hYA hXC hYC L K hb hσ hρ hnoise hx hXI hYI hInc hPref in
/-- Simultaneous factorization on the entire closed deterministic horizon
of the actual supplied row with a random initial row. -/
theorem suppliedRandomLiveReflectedRow_factorsThrough_inputPrefix (T : ℝ≥0) :
    ∃ F : ReflectedRowHistory (ι → ℝ) (ι → ℝ) (Fin (n+1) → ℝ) T → Iic T → (ι → ℝ),
      Measurable F ∧ ∀ᵐ ω ∂P, ∀ t : Iic T, X t.val ω =
        F (reflectedRowHistory ξ D Y T ω) t := by
  have hA := suppliedRandomLiveReflectedRow_completedAdapted ℱ B hB hBa hind E w ξ hξ X Y hXA hYA
    hXC hYC L K hb hσ hρ hnoise hx hXI hYI hInc hPref
  exact exists_measurable_reflectedRow_historyFactor P ℱ ξ D Y hξ.measurable hD hY X T
    (fun t ht => (hA t).mono ((𝒢).mono ht))
    (hXC.mono fun _ h => h.comp continuous_subtype_val)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
