module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularKillingFaces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCompactSolution
public import InterlacingDiffusions.Stochastic.TwoLevelInteriorConstruction

/-! Assemble the genuine regular reflecting two-level stages from the
original Brownian coordinates and the physical boundary assumptions. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (isLower : Bool) (wall : ℝ) (x : ι → ℝ)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}

/-- The checked compact realization retains the literal joint clocks and
both original regulators through all predeath observations. -/
structure StageConstruction where
  charts : Charts isLower wall E x
  delta : ℕ → ℝ
  prefixes : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
    (fun r => Real.sqrt (2*a r)) b (charts.outer.lower j) (charts.outer.upper j)
    (scalarInteriorHorizon j) (lower F w delta charts j) (upper F w delta charts j) (fun i _ => x i)
  delta_pos : ∀ j, 0 < delta j
  delta_antitone : Antitone delta
  delta_zero : Tendsto delta atTop (𝓝 0)
  gap : ∀ j (i : Fin n), 2*delta j ≤ y i.succ-y i.castSucc
  clock_mono : ∀ᵐ ω ∂P, Monotone (fun j => clock F w delta charts prefixes j ω)
  patch : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock F w delta charts prefixes j ω → ∀ i,
    rawX F w delta charts prefixes j t ω i = path F w delta charts prefixes t ω i ∧
      ((prefixes j).equation i).lowerPush ω t = lowerPush F w delta charts prefixes t ω i ∧
      ((prefixes j).equation i).upperPush ω t = upperPush F w delta charts prefixes t ω i
  lifetime_eq : lifetime F w delta charts prefixes =ᵐ[P] DualInterlacingClock.lifetime F delta

/-- Build the compatible regular stages on the supplied genuine autonomous
lower family, using only the original coefficients and the opposing Feller
inaccessibility condition. -/
theorem exists_stageConstruction
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hwall : wall ∈ closure I)
    (hside : ∀ z ∈ I, if isLower then wall < z else z < wall)
    {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k v = ⊤
      else scalarFellerLowerSigma a b I c k v = ⊤)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r → (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (hy : StrictMono y) (hx : ∀ i, x i ∈ insert wall I)
    (hInitL : ∀ i j, w.lower i = some j → y j ≤ x i)
    (hInitU : ∀ i j, w.upper i = some j → x i ≤ y j) :
    Nonempty (StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) F w isLower wall x) := by
  obtain ⟨δ,hδ,hm,hzero,hGap⟩ := DualInterlacingClock.exists_gapSequence hy
  obtain ⟨C⟩ := exists_charts E x R.ordConnected hwall hside hx
  obtain ⟨S⟩ := exists_prefixes F w δ C R D L hb hρ hnoise hδ hGap
    XB hXB hXBa hindX (fun N _ hN => hNull N hN) hInitL hInitU
  have hAgree := stages_agree F w δ C S hδ hGap R D L hb hρ hnoise
  have hMono := clock_ae_monotone F w δ C S hδ hGap hm
    (hAgree.mono fun _ h j k t ht => funext fun i => (h j k t ht i).1)
  exact ⟨⟨C,δ,S,hδ,hm,hzero,hGap,hMono,patches_agree F w δ C S hMono hAgree,
    lifetime_eq_dual_of_opposite_feller F w δ C S hδ hm hGap R D hc hk hv hSigma⟩⟩

omit F in
/-- All autonomous lower and reflected upper equations are constructed on
the supplied coordinate Brownian basis. The lower start is strictly ordered,
while upper incidence is weak and allows a start at the reflecting wall. -/
theorem exists_source_stageConstruction
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hwall : wall ∈ closure I)
    (hside : ∀ z ∈ I, if isLower then wall < z else z < wall)
    {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k v = ⊤
      else scalarFellerLowerSigma a b I c k v = ⊤)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r → (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (hy : StrictMono y) (hyI : ∀ i, y i ∈ I) (hx : ∀ i, x i ∈ insert wall I)
    (hInitL : ∀ i j, w.lower i = some j → y j ≤ x i)
    (hInitU : ∀ i j, w.upper i = some j → x i ≤ y j) :
    ∃ ER : ∀ j, ScalarInteriorExhaustion I (y j),
      ∃ FR : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
        a (fun r => deriv a r-b r) (ER j),
      Nonempty (StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) FR w isLower wall x) := by
  obtain ⟨ER,⟨FR⟩⟩ := TwoLevelCompactStage.exists_autonomous_dual_prefixes
    (YB := YB) (hYB := hYB) (hYBa := hYBa) (hindY := hindY) R hNull hyI
  exact ⟨ER,FR,exists_stageConstruction FR w isLower wall x R D hNull hwall hside
    hc hk hv hSigma L hb hρ hnoise hy hx hInitL hInitU⟩

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
