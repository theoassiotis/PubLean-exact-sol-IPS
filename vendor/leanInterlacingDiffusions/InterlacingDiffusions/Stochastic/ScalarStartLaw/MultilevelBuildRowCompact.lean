module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowGeometry

/-! The genuine compact upper construction on the supplied Brownian
basis. At a physical side the exit sensor is omitted, while the
fixed or moving wall at every coordinate is enforced by its SDER. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {I D : Set ℝ} {c : ℝ}
  {eL eU : Option ℝ}
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ}
  {w : InterlacingWallIndices ι (Fin (n+1))} {ξ : Ω → ι → ℝ}
  {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ}

namespace MultilevelBuildRowGeometry

variable (G : MultilevelBuildRowGeometry I D c n eL eU)
  (Z : ℝ≥0 → Ω → Fin (n+1) → ℝ)
  (hZC : ∀ ω, Continuous (fun t => Z t ω))

def lowerWall (w : InterlacingWallIndices ι (Fin (n+1))) (j : ℕ) : ι → Ω → C(ℝ≥0,ℝ) :=
  multilevelStageWall (G.lower.frozen Z j) (G.lower.frozen_continuous Z hZC j) (G.outerLower j) w.lower

def upperWall (w : InterlacingWallIndices ι (Fin (n+1))) (j : ℕ) : ι → Ω → C(ℝ≥0,ℝ) :=
  multilevelStageWall (G.lower.frozen Z j) (G.lower.frozen_continuous Z hZC j) (G.outerUpper j) w.upper

end MultilevelBuildRowGeometry

/-- Compact original-coefficient equations before the common cutoff.
The lower path used by every stage is a stopped version of one
everywhere continuous modification of the prescribed path. -/
structure MultilevelBuildRowCompact
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ι → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (G : MultilevelBuildRowGeometry I D c n eL eU)
    (w : InterlacingWallIndices ι (Fin (n+1))) (ξ : Ω → ι → ℝ)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) where
  Z : ℝ≥0 → Ω → Fin (n+1) → ℝ
  Z_adapted : StronglyAdapted ℱ Z
  Z_continuous : ∀ ω, Continuous (fun t => Z t ω)
  Z_order : ∀ ω t, StrictMono (Z t ω)
  Z_mem : ∀ ω t k, Z t ω k ∈ I
  Z_eq : ∀ᵐ ω ∂P, ∀ t, Z t ω = Y t ω
  initial_valid : ∀ᵐ ω ∂P, (∀ i, ξ ω i ∈ D) ∧
    (∀ i k, w.lower i = some k → Y 0 ω k ≤ ξ ω i) ∧
    (∀ i k, w.upper i = some k → ξ ω i ≤ Y 0 ω k)
  family : ∀ j, CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b
    (G.outerLower j) (G.outerUpper j) (scalarInteriorHorizon j)
    (G.lowerWall Z Z_continuous w j) (G.upperWall Z Z_continuous w j)
    (multilevelClipStart ξ (G.lowerWall Z Z_continuous w j) (G.upperWall Z Z_continuous w j))

/-- Actual compact stages in every mixture of regular and nonregular
sides. The coefficient hypotheses are local on the exact compact
carrier, with the original coefficient functions. -/
theorem exists_multilevelBuildRowCompact
    (G : MultilevelBuildRowGeometry I D c n eL eU)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hYA : StronglyAdapted ℱ Y)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧
      ∀ t, StrictMono (Y t ω) ∧ ∀ k, Y t ω k ∈ I)
    (hξ : StronglyMeasurable[ℱ 0] ξ)
    (hInit : ∀ᵐ ω ∂P, (∀ i, ξ ω i ∈ D) ∧
      (∀ i k, w.lower i = some k → Y 0 ω k ≤ ξ ω i) ∧
      (∀ i k, w.upper i = some k → ξ ω i ≤ Y 0 ω k))
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ) (L : ℝ≥0) (K : ℕ → ℝ≥0)
    (hb : ∀ j, LipschitzOnWith L b (Icc (G.outerLower j) (G.outerUpper j)))
    (hσ : ∀ j, ContinuousOn σ (Icc (G.outerLower j) (G.outerUpper j)))
    (hN : ∀ j, ∀ x ∈ Icc (G.outerLower j) (G.outerUpper j),
      ∀ y ∈ Icc (G.outerLower j) (G.outerUpper j), x ≠ y → (σ x-σ y)^2 ≤ (K j : ℝ)*ρ |x-y|) :
    Nonempty (MultilevelBuildRowCompact P B hB ℱ hBa hind σ b G w ξ Y) := by
  have hF : ∀ k, G.lower.fallback k ∈ I := fun k =>
    G.lower.charts.inside 0 (Ioo_subset_Icc_self (G.lower.fallback_mem k))
  obtain ⟨Z,hZA,hZ,hZY⟩ := exists_everywhere_liveLowerVersion P ℱ Y hYA hNull hY
    G.lower.fallback G.lower.fallback_order hF
  let hZC ω := (hZ ω).1
  have hZS (ω) (t) := ((hZ ω).2 t).1
  have hZI (ω) (t) := ((hZ ω).2 t).2
  refine ⟨⟨Z,hZA,hZC,hZS,hZI,hZY,hInit,fun j => ?_⟩⟩
  exact (exists_multilevelCompactStage (P := P) (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    hNull (G.outer_order j) w _ _ (G.lower.frozen_adapted Z ℱ hZA hZC j)
    (fun ω t => ⟨(G.lower.frozen_mem Z hZC hZS j ω t).1,fun k =>
      G.lower_strip_mem_outer j ((G.lower.frozen_mem Z hZC hZS j ω t).2 k)⟩)
    ξ hξ L (K j) (hb j) (hσ j) hρ (hN j) (scalarInteriorHorizon j)).some

namespace MultilevelBuildRowCompact

variable {G : MultilevelBuildRowGeometry I D c n eL eU}
  (F : MultilevelBuildRowCompact P B hB ℱ hBa hind σ b G w ξ Y)

abbrev lower (j : ℕ) := G.lowerWall F.Z F.Z_continuous w j
abbrev upper (j : ℕ) := G.upperWall F.Z F.Z_continuous w j
abbrev initial (j : ℕ) := multilevelClipStart ξ (F.lower j) (F.upper j)

def q (j : ℕ) := G.lower.q F.Z j

def lowerClock (j : ℕ) := G.lower.clock F.Z j

def path (j : ℕ) (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ((F.family j).equation i).path t ω

theorem path_adapted (j : ℕ) : StronglyAdapted ℱ (F.path j) := (F.family j).adapted

theorem path_continuous (j : ℕ) (ω : Ω) : Continuous (fun t => F.path j t ω) :=
  (F.family j).continuous ω

theorem path_initial (j : ℕ) (i : ι) (ω : Ω) : F.path j 0 ω i = F.initial j i ω :=
  (F.family j).initial i ω

theorem q_adapted (j : ℕ) : StronglyAdapted ℱ (F.q j) :=
  G.lower.q_adapted F.Z ℱ F.Z_adapted j

theorem q_continuous (j : ℕ) (ω : Ω) : Continuous (fun t => F.q j t ω) :=
  G.lower.q_continuous F.Z F.Z_continuous j ω

theorem lowerClock_monotone (ω : Ω) : Monotone (fun j => F.lowerClock j ω) :=
  G.lower.clock_monotone F.Z F.Z_continuous ω

theorem lowerClock_cofinal (ω : Ω) (T : ℝ≥0) :
    ∀ᶠ j : ℕ in atTop, T < F.lowerClock j ω :=
  G.lower.eventually_lt_clock F.Z F.Z_continuous F.Z_mem ω T

theorem lower_adapted (j : ℕ) (i : ι) : Adapted ℱ (fun t ω => F.lower j i ω t) :=
  multilevelStageWall_adapted _ _ (G.lower.frozen_adapted F.Z ℱ F.Z_adapted F.Z_continuous j) _ _ i

theorem upper_adapted (j : ℕ) (i : ι) : Adapted ℱ (fun t ω => F.upper j i ω t) :=
  multilevelStageWall_adapted _ _ (G.lower.frozen_adapted F.Z ℱ F.Z_adapted F.Z_continuous j) _ _ i

theorem lower_lt_upper (j : ℕ) (i : ι) (ω : Ω) (t : ℝ≥0) :
    F.lower j i ω t < F.upper j i ω t :=
  multilevelStageWalls_ordered (G.outer_order j) w _ _
    (fun v s =>
      ⟨(G.lower.frozen_mem F.Z F.Z_continuous F.Z_order j v s).1,fun k =>
        G.lower_strip_mem_outer j ((G.lower.frozen_mem F.Z F.Z_continuous F.Z_order j v s).2 k)⟩)
    i ω t

theorem lowerWall_eq (j : ℕ) (i : ι) (ω : Ω) (t : ℝ≥0)
    (h : 0 < F.lowerClock j ω) (ht : t ≤ F.lowerClock j ω) :
    F.lower j i ω t = (w.lower i).elim (G.outerLower j) (F.Z t ω) := by
  simp only [MultilevelBuildRowGeometry.lowerWall,multilevelStageWall_apply,
    G.lower.frozen_eq F.Z j ω h ht]

theorem upperWall_eq (j : ℕ) (i : ι) (ω : Ω) (t : ℝ≥0)
    (h : 0 < F.lowerClock j ω) (ht : t ≤ F.lowerClock j ω) :
    F.upper j i ω t = (w.upper i).elim (G.outerUpper j) (F.Z t ω) := by
  simp only [MultilevelBuildRowGeometry.upperWall,multilevelStageWall_apply,
    G.lower.frozen_eq F.Z j ω h ht]

theorem initial_eq_of_mem_outer (j : ℕ) (i : ι) (ω : Ω)
    (h : 0 < F.lowerClock j ω) (hξ : ξ ω i ∈ Icc (G.outerLower j) (G.outerUpper j))
    (hl : ∀ k, w.lower i = some k → F.Z 0 ω k ≤ ξ ω i)
    (hu : ∀ k, w.upper i = some k → ξ ω i ≤ F.Z 0 ω k) :
    F.path j 0 ω i = ξ ω i := by
  rw [F.path_initial j i ω]
  apply multilevelClipStart_eq
  · rw [F.lowerWall_eq j i ω 0 h bot_le]
    cases hk : w.lower i
    · exact hξ.1
    · exact hl _ hk
  · rw [F.upperWall_eq j i ω 0 h bot_le]
    cases hk : w.upper i
    · exact hξ.2
    · exact hu _ hk

variable [Nonempty ι]

def jointSensor (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  min (F.q j t ω)
    (regularWallVectorSensor (fun _ => eL.isSome) (fun _ => eU.isSome)
      (G.innerLower j) (G.innerUpper j) (F.path j t ω))

def clock (j : ℕ) : Ω → ℝ≥0 :=
  regularWallCompactClock (fun _ => eL.isSome) (fun _ => eU.isSome) (F.q j)
    (scalarInteriorHorizon j) (G.innerLower j) (G.innerUpper j) (F.path j)

theorem clock_eq (j : ℕ) : F.clock j = boundedClosedExitTime (F.jointSensor j) (scalarInteriorHorizon j) :=
  rfl

theorem jointSensor_adapted (j : ℕ) : StronglyAdapted ℱ (F.jointSensor j) := fun t =>
  (continuous_fst.min continuous_snd).comp_stronglyMeasurable
    ((F.q_adapted j t).prodMk ((regularWallVectorSensor_continuous _ _ _ _).comp_stronglyMeasurable
      (F.path_adapted j t)))

theorem jointSensor_continuous (j : ℕ) (ω : Ω) : Continuous (fun t => F.jointSensor j t ω) :=
  (F.q_continuous j ω).min ((regularWallVectorSensor_continuous _ _ _ _).comp (F.path_continuous j ω))

theorem clock_stopping (j : ℕ) : IsStoppingTime ℱ (fun ω => (F.clock j ω : WithTop ℝ≥0)) :=
  boundedClosedExitTime_isStoppingTime_of_continuous ℱ _ (F.jointSensor_adapted j)
    (F.jointSensor_continuous j) _

theorem clock_le_lower (j : ℕ) (ω : Ω) : F.clock j ω ≤ F.lowerClock j ω :=
  regularWallCompactClock_le_wall _ _ _ _ _ _ _ _

theorem clock_le_cap (j : ℕ) (ω : Ω) : F.clock j ω ≤ scalarInteriorHorizon j :=
  regularWallCompactClock_le_cap _ _ _ _ _ _ _ _

theorem clock_pos_event (j : ℕ) : MeasurableSet[ℱ 0] {ω | 0 < F.clock j ω} := by
  have h := (F.clock_stopping j 0).compl
  simpa only [compl_ofPred,not_le,← WithTop.coe_zero,WithTop.coe_lt_coe] using h

theorem path_mem_inner (j : ℕ) (ω : Ω) (h : 0 < F.clock j ω) (t : ℝ≥0)
    (ht : t ≤ F.clock j ω) (i : ι) :
    F.path j t ω i ∈ Icc (G.innerLower j) (G.innerUpper j) := by
  have hLow := h.trans_le (F.clock_le_lower j ω)
  have hq := boundedClosedExitTime_before (F.q j) _ ω 0 hLow
  have hStart := regularWallCompactClock_strict_before h
  have hArt := regularWallCompactClock_within_artificial (F.q_continuous j ω)
    (F.path_continuous j ω) hq.le (fun k => ⟨fun hk => ((hStart k).1 hk).le,fun hk => ((hStart k).2 hk).le⟩)
    t ht i
  have hDom : F.path j t ω i ∈ Icc (G.outerLower j) (G.outerUpper j) :=
    (F.family j).domain i ω t
  constructor
  · rcases eL.eq_none_or_eq_some with hL | ⟨e,hL⟩
    · exact hArt.1 (by simp only [hL,Option.isSome_none])
    · simpa only [MultilevelBuildRowGeometry.innerLower,MultilevelBuildRowGeometry.outerLower,
        hL,Option.getD_some] using hDom.1
  · rcases eU.eq_none_or_eq_some with hU | ⟨e,hU⟩
    · exact hArt.2 (by simp only [hU,Option.isSome_none])
    · simpa only [MultilevelBuildRowGeometry.innerUpper,MultilevelBuildRowGeometry.outerUpper,
        hU,Option.getD_some] using hDom.2

end MultilevelBuildRowCompact

end InterlacingDiffusions.Stochastic.ScalarStartLaw
