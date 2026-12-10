module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactLampertiRankMeasureComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularKMMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector

/-! A prescribed local chart of the actual regular lifetime source paths. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions.Analysis
open scoped NNReal ENNReal BigOperators ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions

/-- An interior exhaustion can start at any prescribed compact chart
whose interior contains the starting point. -/
def ScalarInteriorExhaustion.withFirst {I : Set ℝ}
    (hconn : OrdConnected I) {x l u : ℝ} (D : ScalarInteriorExhaustion I x)
    (hx : x ∈ Ioo l u) (hJ : Icc l u ⊆ I) : ScalarInteriorExhaustion I x := by
  let lower : ℕ → ℝ
    | 0 => l
    | n + 1 => min l (D.lower n)
  let upper : ℕ → ℝ
    | 0 => u
    | n + 1 => max u (D.upper n)
  have hEndpoints : ∀ n, lower n ∈ I ∧ upper n ∈ I := by
    have hle := (hx.1.trans hx.2).le
    have hl := hJ ⟨le_rfl, hle⟩
    have hu := hJ ⟨hle, le_rfl⟩
    intro n
    cases n with
    | zero => exact ⟨hl, hu⟩
    | succ n =>
        have hd := ((D.lower_initial n).trans (D.upper_initial n)).le
        exact ⟨min_rec' (· ∈ I) hl (D.inside n ⟨le_rfl,hd⟩),
          max_rec' (· ∈ I) hu (D.inside n ⟨hd,le_rfl⟩)⟩
  refine {
    lower := lower
    upper := upper
    lower_antitone := antitone_nat_of_succ_le (fun n => ?_)
    upper_monotone := monotone_nat_of_le_succ (fun n => ?_)
    lower_initial := fun n => ?_
    upper_initial := fun n => ?_
    inside := fun n => hconn.out (hEndpoints n).1 (hEndpoints n).2
    covers := ?_ }
  · cases n with
    | zero => exact min_le_left _ _
    | succ n => exact min_le_min le_rfl (D.lower_antitone (Nat.le_succ n))
  · cases n with
    | zero => exact le_max_left _ _
    | succ n => exact max_le_max le_rfl (D.upper_monotone (Nat.le_succ n))
  · cases n with
    | zero => exact hx.1
    | succ n => exact (min_le_left _ _).trans_lt hx.1
  · cases n with
    | zero => exact hx.2
    | succ n => exact hx.2.trans_le (le_max_left _ _)
  · intro y hy
    obtain ⟨n, hn⟩ := D.covers y hy
    exact ⟨n+1, (min_le_right _ _).trans_lt hn.1, hn.2.trans_le (le_max_right _ _)⟩

end InterlacingDiffusions

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Chart survivors are still alive and uncollided for the actual glued
lifetime process. Their endpoints agree in the original coordinates. -/
theorem openSurvival_firstChart_le_lifetimeCollisionKilledLaw
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] [Q.IsComplete]
    {n : ℕ} {B : Fin n → ℝ≥0 → Ω → ℝ} {𝒢 : Filtration ℝ≥0 mΩ}
    {hB : ∀ i, IsBrownianReal (B i) Q} {hBa : ∀ i, StronglyAdapted 𝒢 (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (𝒢 s) Q}
    {a b : ℝ → ℝ} {I : Set ℝ} {x : Fin n → ℝ} {l u : ℝ}
    (E : ∀ i, ScalarInteriorExhaustion I (x i))
    (hl : ∀ i, (E i).lower 0 = l) (hu : ∀ i, (E i).upper 0 = u)
    (K : ∀ i, ScalarInteriorFamily Q (B i) (hB i) 𝒢 (hBa i) (hind i) a b (E i))
    {T : ℝ≥0} (hT : T < scalarInteriorHorizon 0) :
    openSurvivalTerminalMeasure Q (fun t ω i => ((K i).prefix_data 0).path t ω)
        (interiorStrictChamber (Ioo l u) n) T (fun _ => 1) ≤
      lifetimeCollisionKilledLaw Q (fun t ω i => (K i).path t ω) (fun i => (K i).lifetime) T := by
  let Y (t : ℝ≥0) (ω : Ω) (i : Fin n) := ((K i).prefix_data 0).path t ω
  let X (t : ℝ≥0) (ω : Ω) (i : Fin n) := (K i).path t ω
  let V := interiorStrictChamber (Ioo l u) n
  let A : Set Ω := {ω | ∀ t ≤ T, Y t ω ∈ V}
  let D : Set Ω := (collisionEvent X T)ᶜ ∩ {ω | ∀ i, (T : WithTop ℝ≥0) < (K i).lifetime ω}
  have hYm (t) : Measurable (Y t) := Measurable.of_eval fun i =>
    ((((K i).prefix_data 0).adapted t).mono (𝒢.le t)).measurable
  have hXm : Measurable (X T) := Measurable.of_eval fun i =>
    (((K i).path_adapted T).mono (𝒢.le T)).measurable
  have hYc (ω) : Continuous (fun t => Y t ω) :=
    continuous_pi fun i => ((K i).prefix_data 0).continuous_path ω
  obtain ⟨g,hg,hgu⟩ := exists_lipschitz_positive_iff_mem_open
    (show IsOpen V from isOpen_interiorStrictChamber isOpen_Ioo n)
  have hA : MeasurableSet A := by
    have hm := aemeasurable_iff_measurable.mp
      (aemeasurable_uniformEulerPathMinimum (P := Q) hg.continuous T Y
        (fun t => (hYm t).aemeasurable) (ae_of_all _ hYc))
    have he : A = (fun ω => uniformEulerPathMinimum g T (fun t => Y t ω)) ⁻¹' Ioi 0 := by
      ext ω
      change (∀ t ≤ T, Y t ω ∈ V) ↔ 0 < uniformEulerPathMinimum g T (fun t => Y t ω)
      rw [uniformEulerPathMinimum_pos_iff (T := T) hg.continuous (hYc ω)]
      exact forall_congr' fun t => forall_congr' fun _ => (hgu _).symm
    rw [he]
    exact hm measurableSet_Ioi
  have hEvent : ∀ᵐ ω ∂Q, ω ∈ A → ω ∈ D ∧ Y T ω = X T ω := by
    filter_upwards [ae_all_iff.mpr fun i => (K i).path_prefix] with ω hPrefix hω
    have hAlive (i : Fin n) : T < (K i).clock 0 ω := by
      let W : ℝ≥0 → Ω → ℝ := ((K i).prefix_data 0).path
      change T < scalarInteriorExit W _ _ (scalarInteriorHorizon 0) ω
      rw [hl i, hu i]
      exact (scalarInteriorExit_survives_iff W l u hT ω
        (((K i).prefix_data 0).continuous_path ω)).mpr (fun s hs => (hω s hs).2 i)
    have hPath (s) (hs : s ≤ T) : X s ω = Y s ω :=
      funext fun i => hPrefix i 0 s (hs.trans (hAlive i).le)
    refine ⟨⟨?_, fun i => ((K i).clock_lt_lifetime_coverage ω T).mpr ⟨0,hAlive i⟩⟩,
      (hPath T le_rfl).symm⟩
    rintro ⟨s,hs,hCollide⟩
    rw [hPath s hs] at hCollide
    exact hCollide (hω s hs).1.injective
  change (Q.withDensity (A.indicator (1 : Ω → ℝ≥0∞))).map (Y T) ≤ (Q.restrict D).map (X T)
  rw [withDensity_indicator_one hA, Measure.map_congr
    ((ae_restrict_iff' hA).mpr (hEvent.mono fun _ h hω => (h hω).2))]
  exact Measure.map_mono (Measure.restrict_mono_ae (hEvent.mono fun _ h hω => (h hω).1)) hXm

/-- The chart Brownian reference, with its explicit lower likelihood, is
dominated by the Lamperti readout of the actual lifetime-killed determinant. -/
theorem compactLamperti_reference_le_actualLifetimeRegularKMMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    {n : ℕ} {l u : ℝ} (hlu : l ≤ u) (hseg : Icc l u ⊆ I)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ z, |β z| ≤ (M : ℝ))
    (hβeq : ∀ z ∈ Icc l u, β (scalarLampertiPrimitive a c z) =
      scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) z)
    (x : Fin n → ℝ) (hx : StrictMono x) (hxChart : ∀ i, x i ∈ Ioo l u)
    {T : ℝ≥0} (hT : 0 < T) (hTC : T < 1) :
    let Q := constructedBrownianDriverMeasure (Fin n)
    let D := constructedBrownianDriver (Fin n)
    let φ := scalarLampertiPrimitive a c
    let Z (t : ℝ≥0) (ω : ConstructedBrownianDriverSpace (Fin n)) (i : Fin n) :=
      φ (x i) + D i t ω - D i 0 ω
    let Φ (z : Fin n → ℝ) (i : Fin n) := retractCoefficient φ l u hlu (z i)
    openSurvivalTerminalMeasure Q Z (interiorStrictChamber (Ioo (φ l) (φ u)) n) T
      (fun ω => ∏ i, brownianReferenceLikelihood L M T (D i) ω) ≤
        (actualLifetimeRegularKMMeasure F R hNull hc hk T x).map Φ := by
  let Q := constructedBrownianDriverMeasure (Fin n)
  let D := constructedBrownianDriver (Fin n)
  let 𝒢 := constructedBrownianDriverFiltration (Fin n)
  let : IsProbabilityMeasure Q := constructedBrownianDriverMeasure_probability _
  let : Q.IsComplete := constructedBrownianDriverMeasure_complete _
  obtain ⟨hD,hDa,hindD,_,_,hNullQ⟩ := constructedBrownianDrivers_contract (Fin n)
  have hPaths := constructedBrownianDrivers_iIndepFun_paths (Fin n)
  have hVector := constructedBrownianDrivers_vector_increment_indep (Fin n)
  have hxI (i) : x i ∈ I := hseg (Ioo_subset_Icc_self (hxChart i))
  let A (i : Fin n) := (exists_scalarInteriorExhaustion R.isOpen R.ordConnected (hxI i)).some
  let J (i : Fin n) := (A i).withFirst R.ordConnected (hxChart i) hseg
  let K (i : Fin n) := (exists_regular_family_for_exhaustion (hD i) 𝒢 (hDa i) (hindD i)
    (fun _ _ hN => hNullQ _ hN) R (J i)).some
  let Tcap := scalarInteriorHorizon 0
  have hCap : T < Tcap := by simpa [Tcap, scalarInteriorHorizon] using hTC
  let S (i : Fin n) : ScalarStoppedPrefixSDE Q (D i) (hD i) 𝒢 (hDa i) (hindD i)
      (fun z => Real.sqrt (2 * a z)) b l u (x i) Tcap := (K i).prefix_data 0
  let C := Finset.univ.sup (fun i : Fin n => (K i).noise_cap 0)
  have hC (i : Fin n) : ∀ᵐ ω ∂Q, ∀ t, ‖(S i).noise t ω‖ ≤ (C : ℝ) :=
    ((K i).noise_bound 0).mono fun _ hw t => (hw t).trans
      (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i => (K i).noise_cap 0) (Finset.mem_univ i)))
  let φ := scalarLampertiPrimitive a c
  let Z (t : ℝ≥0) (ω : ConstructedBrownianDriverSpace (Fin n)) (i : Fin n) :=
    φ (x i) + D i t ω - D i 0 ω
  let Φ (z : Fin n → ℝ) (i : Fin n) := retractCoefficient φ l u hlu (z i)
  have hΦ : Continuous Φ := continuous_pi fun i =>
    (retractCoefficient_uniformContinuous hlu ((R.lampertiPrimitive_contDiffOn hc).continuousOn.mono hseg)).continuous.comp
      (continuous_apply i)
  change openSurvivalTerminalMeasure Q Z (interiorStrictChamber (Ioo (φ l) (φ u)) n) T
      (fun ω => ∏ i, brownianReferenceLikelihood L M T (D i) ω) ≤
    (actualLifetimeRegularKMMeasure F R hNull hc hk T x).map Φ
  have hChart := compactLamperti_rank_killed_terminalMeasure_le hD 𝒢 hDa hindD hPaths R hc hlu
    hseg hβ hM hβeq x hxChart hT hCap S C hC
  have hLife := openSurvival_firstChart_le_lifetimeCollisionKilledLaw
    (Q := Q) (B := D) (𝒢 := 𝒢) (hB := hD) (hBa := hDa) (hind := hindD) J
    (fun _ => rfl) (fun _ => rfl) K hCap
  let xI (i : Fin n) : I := ⟨x i,hxI i⟩
  have hEq := actualLifetimeRegularKMMeasure_eq_collisionKilled F R hNull hc hk (D := D)
    (𝒢 := 𝒢) (hD := hD) (hDa := hDa) (hindD := hindD)
    hNullQ hPaths hVector xI hx.monotone T hT J K
  exact hChart.trans ((Measure.map_mono hLife hΦ.measurable).trans_eq
    (congrArg (fun μ : Measure (Fin n → ℝ) => μ.map Φ) hEq.symm))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
