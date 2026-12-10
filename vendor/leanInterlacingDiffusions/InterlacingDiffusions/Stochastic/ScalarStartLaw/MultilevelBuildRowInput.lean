module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowData

/-! Everywhere continuous lower paths, exact on a common full event,
and compact coordinate producers with clipped initial data. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Ordinarily null samples can be normalized at time zero to any fixed
ordered interior lower row. -/
theorem exists_everywhere_liveLowerVersion
    {Ω κ : Type*} [Preorder κ] [Fintype κ] {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → κ → ℝ)
    (hYA : StronglyAdapted ℱ Y)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {I : Set ℝ} (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧
      ∀ t, StrictMono (Y t ω) ∧ ∀ k, Y t ω k ∈ I)
    (z₀ : κ → ℝ) (hz : StrictMono z₀) (hzI : ∀ k, z₀ k ∈ I) :
    ∃ Z : ℝ≥0 → Ω → κ → ℝ, StronglyAdapted ℱ Z ∧
      (∀ ω, Continuous (fun t => Z t ω) ∧ ∀ t, StrictMono (Z t ω) ∧ ∀ k, Z t ω k ∈ I) ∧
      ∀ᵐ ω ∂P, ∀ t, Z t ω = Y t ω := by
  classical
  obtain ⟨N,hSub,hN,hN₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hY)
  let Z := fun t ω => if ω ∈ N then z₀ else Y t ω
  refine ⟨Z,?_,?_,?_⟩
  · intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.ite (ℱ.mono bot_le N (hNull N hN hN₀)) measurable_const (hYA t).measurable).stronglyMeasurable
  · intro ω
    by_cases h : ω ∈ N
    · simpa only [Z,ite_eq_left h] using And.intro
        (continuous_const : Continuous (fun _ : ℝ≥0 => z₀)) (fun _ : ℝ≥0 => ⟨hz,hzI⟩)
    · have hYω : Continuous (fun t => Y t ω) ∧ ∀ t, StrictMono (Y t ω) ∧ ∀ k, Y t ω k ∈ I := by
        by_contra hn
        exact h (hSub hn)
      simpa only [Z,ite_eq_right h] using hYω
  · have hGood : ∀ᵐ ω ∂P, ω ∉ N := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using hN₀
    exact hGood.mono fun _ h _ => ite_eq_right h

/-- A fixed strictly increasing finite row in an open compact chart. -/
theorem exists_orderedLower_in_Ioo {l u : ℝ} (hlu : l < u) (n : ℕ) :
    ∃ z : Fin n → ℝ, StrictMono z ∧ ∀ k, z k ∈ Ioo l u := by
  let z (i : Fin n) := l + (u-l) * ((i.val : ℝ)+1) / ((n : ℝ)+1)
  have hspan : 0 < u-l := sub_pos.mpr hlu
  have hden : 0 < (n : ℝ)+1 := by positivity
  refine ⟨z,?_,?_⟩
  · intro i j hij
    have h : (i.val : ℝ) < j.val := by exact_mod_cast hij
    dsimp only [z]
    gcongr
  · intro i
    have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    have hpos : 0 < (u-l)*((i.val : ℝ)+1)/((n : ℝ)+1) := by positivity
    have hlt : (u-l)*((i.val : ℝ)+1)/((n : ℝ)+1) < u-l :=
      (div_lt_iff₀ hden).mpr (mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hi le_rfl) hspan)
    exact ⟨by dsimp only [z]; linarith only [hpos],by dsimp only [z]; linarith only [hlt]⟩

/-- Continuous-path presentation of an adapted finite lower row. -/
def multilevelLowerWallPaths {Ω κ : Type*} (Z : ℝ≥0 → Ω → κ → ℝ)
    (hZC : ∀ ω, Continuous (fun t => Z t ω)) (j : κ) (ω : Ω) : C(ℝ≥0,ℝ) :=
  ⟨fun t => Z t ω j, (continuous_apply j).comp (hZC ω)⟩

@[simp] theorem multilevelLowerWallPaths_apply {Ω κ : Type*}
    (Z : ℝ≥0 → Ω → κ → ℝ) (hZC : ∀ ω, Continuous (fun t => Z t ω))
    (j : κ) (ω : Ω) (t : ℝ≥0) :
    multilevelLowerWallPaths Z hZC j ω t = Z t ω j := rfl

/-- At a stage an exterior wall has the value of the corresponding
compact chart endpoint. -/
def multilevelStageWall {Ω ι κ : Type*} [Preorder κ]
    (Z : ℝ≥0 → Ω → κ → ℝ) (hZC : ∀ ω, Continuous (fun t => Z t ω))
    (edge : ℝ) (index : ι → Option κ) (i : ι) (ω : Ω) : C(ℝ≥0,ℝ) :=
  InterlacingWallIndices.wall (multilevelLowerWallPaths Z hZC) edge index i ω

@[simp] theorem multilevelStageWall_apply {Ω ι κ : Type*} [Preorder κ]
    (Z : ℝ≥0 → Ω → κ → ℝ) (hZC : ∀ ω, Continuous (fun t => Z t ω))
    (edge : ℝ) (index : ι → Option κ) (i : ι) (ω : Ω) (t : ℝ≥0) :
    multilevelStageWall Z hZC edge index i ω t = (index i).elim edge (Z t ω) := by
  cases e : index i <;> simp [multilevelStageWall,InterlacingWallIndices.wall,e]

/-- Initial projection involves only the time-zero data. On a valid chart
it is literally the supplied initial coordinate. -/
def multilevelClipStart {Ω ι : Type*}
    (ξ : Ω → ι → ℝ) (lo hi : ι → Ω → C(ℝ≥0,ℝ)) (i : ι) (ω : Ω) : ℝ :=
  max (lo i ω 0) (min (hi i ω 0) (ξ ω i))

theorem multilevelClipStart_apply {Ω ι : Type*}
    (ξ : Ω → ι → ℝ) (lo hi : ι → Ω → C(ℝ≥0,ℝ)) (i : ι) (ω : Ω) :
    multilevelClipStart ξ lo hi i ω = max (lo i ω 0) (min (hi i ω 0) (ξ ω i)) := rfl

theorem multilevelClipStart_eq {Ω ι : Type*}
    (ξ : Ω → ι → ℝ) (lo hi : ι → Ω → C(ℝ≥0,ℝ)) {i : ι} {ω : Ω}
    (hl : lo i ω 0 ≤ ξ ω i) (hu : ξ ω i ≤ hi i ω 0) :
    multilevelClipStart ξ lo hi i ω = ξ ω i := by
  rw [multilevelClipStart,min_eq_right hu,max_eq_right hl]

section CompactStage

variable {Ω ι κ : Type*} [Fintype ι] [Preorder κ] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
  {σ b : ℝ → ℝ} {l u : ℝ} (hlu : l < u) (w : InterlacingWallIndices ι κ)
  (Z : ℝ≥0 → Ω → κ → ℝ) (hZC : ∀ ω, Continuous (fun t => Z t ω))
  (hZA : StronglyAdapted ℱ Z)
  (hZ : ∀ ω t, StrictMono (Z t ω) ∧ ∀ k, Z t ω k ∈ Ioo l u)
  (ξ : Ω → ι → ℝ) (hξ : StronglyMeasurable[ℱ 0] ξ)

local notation "lo" => multilevelStageWall Z hZC l w.lower
local notation "hi" => multilevelStageWall Z hZC u w.upper

include hlu hZ in
theorem multilevelStageWalls_ordered (i : ι) (ω : Ω) (t : ℝ≥0) :
    lo i ω t < hi i ω t := by
  simp only [multilevelStageWall_apply]
  cases hl : w.lower i with
  | none =>
    cases hu : w.upper i with
    | none => exact hlu
    | some k => exact ((hZ ω t).2 k).1
  | some k =>
    cases hu : w.upper i with
    | none => exact ((hZ ω t).2 k).2
    | some j => exact (hZ ω t).1 (w.ordered i k j hl hu)

include hZ in
theorem multilevelStageWalls_in_chart (i : ι) (ω : Ω) (t : ℝ≥0) :
    l ≤ lo i ω t ∧ hi i ω t ≤ u := by
  simp only [multilevelStageWall_apply]
  constructor
  · cases h : w.lower i with
    | none => exact le_rfl
    | some k => exact ((hZ ω t).2 k).1.le
  · cases h : w.upper i with
    | none => exact le_rfl
    | some k => exact ((hZ ω t).2 k).2.le

include hZA in
theorem multilevelStageWall_adapted (edge : ℝ) (index : ι → Option κ) (i : ι) :
    Adapted ℱ (fun t ω => multilevelStageWall Z hZC edge index i ω t) := by
  exact InterlacingWallIndices.wall_adapted ℱ _ edge index i
    (fun k t => ((continuous_apply k).comp_stronglyMeasurable (hZA t)).measurable)

include hNull hlu hZ hZA hξ in
/-- The actual finite coordinate producer on a shared deterministic
cap, with the original drivers and original compact coefficients. -/
theorem exists_multilevelCompactStage
    (L K : ℝ≥0) (hb : LipschitzOnWith L b (Icc l u)) (hσ : ContinuousOn σ (Icc l u))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, x ≠ y → (σ x-σ y)^2 ≤ (K : ℝ)*ρ |x-y|)
    (T : ℝ≥0) :
    Nonempty (CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b l u T lo hi
      (multilevelClipStart ξ lo hi)) := by
  have hla := multilevelStageWall_adapted Z hZC hZA l w.lower
  have hua := multilevelStageWall_adapted Z hZC hZA u w.upper
  have hX (i : ι) : StronglyMeasurable[ℱ 0] (multilevelClipStart ξ lo hi i) := by
    let : MeasurableSpace Ω := ℱ 0
    exact ((hla i 0).max ((hua i 0).min
      ((continuous_apply i).comp_stronglyMeasurable hξ).measurable)).stronglyMeasurable
  exact exists_compact_coordinate_prefix_family B hB ℱ hBa hind hNull b σ l u hlu.le L hb hσ
    hρ K hnoise _ hX lo hi hla hua T
    (fun i ω t _ => multilevelStageWalls_ordered hlu w Z hZC hZ i ω t)
    (fun _ _ => le_max_left _ _)
    (fun i ω => max_le (multilevelStageWalls_ordered hlu w Z hZC hZ i ω 0).le (min_le_left _ _))
    (fun i ω t _ => multilevelStageWalls_in_chart w Z hZC hZ i ω t)

end CompactStage

end InterlacingDiffusions.Stochastic.ScalarStartLaw
