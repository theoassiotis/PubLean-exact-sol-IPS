module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularIntegratedBlockJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointRandomStages
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJoinedPrefixActualBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockSignLimit

/-! Actual compact terminal block means for the two finite regular reflecting
primal walls. On the stopped physical trace the even jet extensions give
exactly the original determinant. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 4
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage

open ScalarStartLaw
open ScalarTwoRegularSiegmundFamily

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {mΩ₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E₀ : ScalarTwoRegularExtension a b l u}
  (L : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ E₀) (hlu : l < u)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E₀.diffusion E₀.dualDrift D hB₀ ℱ₀ hB₀a hind₀)
  (hc : c ∈ Ioo l u)
  {nx n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {cy : ℝ} {y : Ω → Fin (n+1) → ℝ} {E : ScalarInteriorExhaustion (Ioo l u) cy}
  (Rlow : ∀ i : Fin (n+1), RandomInitialInteriorFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    a (fun r => deriv a r-b r) E (fun ω => y ω i))
  (w : InterlacingWallIndices (Fin nx) (Fin (n+1))) (x : Fin nx → ℝ)
  {XB : Fin nx → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX (fun z => Real.sqrt (2*a z)) b
    l u (scalarInteriorHorizon j) (lower Rlow w j) (upper Rlow w j) (fun i _ => x i))

set_option quotPrecheck false
local notation "Idx" => (Fin nx ⊕ Fin (n+1))
local notation "I" => Ioo l u
local notation "F" => RandomInitialDualClock.prefixes Rlow
local notation "κ" => RandomInitialDualClock.stageClock F

/-- Combined unpatched rows before each actual lower clock. -/
def rawState (j : ℕ) (t : ℝ≥0) (ω : Ω) : Idx → ℝ :=
  Sum.elim (rawX Rlow w x S j t ω) (fun k => (RandomInitialDualClock.equations F j k).path t ω)

local notation "Z" => (_root_.InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage.rawState Rlow w x S)

theorem rawState_mem (hy : ∀ ω, StrictMono (y ω)) (j : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ κ j ω) :
    (∀ i : Fin nx, Z j t ω (.inl i) ∈ Icc l u) ∧
    ∀ k : Fin (n+1), Z j t ω (.inr k) ∈ Icc (E.lower j) (E.upper j) := by
  refine ⟨fun i => (S j).domain i ω t, fun k => ?_⟩
  have hp := RandomInitialDualClock.walls_bounds F j ω t (hy ω)
    (fun i => (Rlow i).initial_mem j ω) k
  rw [RandomInitialDualClock.walls_eq_raw F j ω ht] at hp
  change (RandomInitialDualClock.equations F j k).path t ω ∈ _
  rw [RandomInitialDualClock.equations_path]
  exact hp

private theorem contacts_are_ranked_or_physical
    (j : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ κ j ω) (i : Fin nx) :
    (Z j t ω (.inl i) = lower Rlow w j i ω t →
      Z j t ω (.inl i) = l ∨ ∃ k, Z j t ω (.inl i) = Z j t ω (.inr k)) ∧
    (Z j t ω (.inl i) = upper Rlow w j i ω t →
      Z j t ω (.inl i) = u ∨ ∃ k, Z j t ω (.inl i) = Z j t ω (.inr k)) := by
  have hY := RandomInitialDualClock.walls_eq_raw F j ω ht
  constructor
  · intro he
    cases h : w.lower i with
    | none => exact Or.inl (by simpa only [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using he)
    | some k =>
        refine Or.inr ⟨k,?_⟩
        change _ = (RandomInitialDualClock.equations F j k).path t ω
        rw [RandomInitialDualClock.equations_path]
        simpa only [lower,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply,hY] using he
  · intro he
    cases h : w.upper i with
    | none => exact Or.inl (by simpa only [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using he)
    | some k =>
        refine Or.inr ⟨k,?_⟩
        change _ = (RandomInitialDualClock.equations F j k).path t ω
        rw [RandomInitialDualClock.equations_path]
        simpa only [upper,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply,hY] using he

/-- The tested value of the actual unpatched rows at a capped lower clock. -/
def cutoffTest (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T : ℝ≥0) (j : ℕ) (ω : Ω) : ℝ :=
  Q (min T (κ j ω)) (Z j (min T (κ j ω)) ω)

/-- The actual tested determinant, with no extensions of the scalar entries,
has zero stopped mean increment on each earlier event. -/
theorem actualProductBlockCutoff_setIntegral_increment_zero
    (hy : ∀ ω, StrictMono (y ω))
    (hcross : ∀ i k : Idx, i ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω - (Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB k) t ω - (Sum.elim XB YB k) s ω) P)
    (hjoint : ∀ i k : Idx, i ≠ k → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω - (Sum.elim XB YB i) s ω,
         (Sum.elim XB YB k) t ω - (Sum.elim XB YB k) s ω)) inferInstance) (ℱ s) P)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (Idx → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx (n+1) KX KY))
    (rank : Matrix (Fin nx) (Fin (n+1)) ℝ) (f : (Idx → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) (j : ℕ) :
    let Q (r : ℝ≥0) := L.actualTwoRegularProductBlockTest hlu hNull₀ Lb hb R G hc μ rank f (θ-(r : ℝ))
    let Δ (ω : Ω) := cutoffTest Rlow w x S Q t j ω - cutoffTest Rlow w x S Q s j ω
    Integrable Δ P ∧ (∫ω in A₀, Δ ω ∂P) = 0  := by
  let C₀ : Idx → Set ℝ := Sum.elim (fun _ => Icc l u) (fun _ => Icc (E.lower j) (E.upper j))
  let C : Set (ℝ × (Idx → ℝ)) := Icc 0 (t : ℝ) ×ˢ univ.pi C₀
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_univ_pi fun i => by cases i <;> exact isCompact_Icc)
  have hGeom (v : ℝ × (Idx → ℝ)) (hv : v ∈ C) :
      0 < θ-v.1 ∧ (∀ i : Fin nx, v.2 (.inl i) ∈ Icc l u) ∧ ∀ k : Fin (n+1), v.2 (.inr k) ∈ I := by
    exact ⟨sub_pos.mpr (hv.1.2.trans_lt htθ),
      fun i => mem_univ_pi.mp hv.2 (.inl i),fun k => E.inside j (mem_univ_pi.mp hv.2 (.inr k))⟩
  let d (ω : Ω) := min t (κ j ω)
  have hTrace (ω : Ω) (r : ℝ≥0) (hr : r ≤ d ω) : ((r : ℝ),Z j r ω) ∈ C := by
    have hm := rawState_mem Rlow w x S hy j ω r (hr.trans (min_le_right _ _))
    refine ⟨⟨r.coe_nonneg,NNReal.coe_le_coe.mpr (hr.trans (min_le_left _ _))⟩,mem_univ_pi.mpr ?_⟩
    intro i
    cases i with
    | inl i => exact hm.1 i
    | inr k => exact hm.2 k
  let B : Idx → ℝ≥0 → Ω → ℝ := Sum.elim XB YB
  have hB (i : Idx) : IsBrownianReal (B i) P := by
    cases i
    · exact hXB _
    · exact hYB _
  have hBa (i : Idx) : StronglyAdapted ℱ (B i) := by
    cases i
    · exact hXBa _
    · exact hYBa _
  have hind (i : Idx) (s t : ℝ≥0) (h : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P := by
    cases i
    · exact hindX _ s t h
    · exact hindY _ s t h
  exact L.actualTwoRegular_joinedPrefix_product_block_closed_exit_setIntegral_increment_zero
    hlu hNull₀ Lb hb R G hc B hB ℱ hBa hind hcross hjoint (lower Rlow w j) (upper Rlow w j)
    (fun _ _ => scalarInteriorHorizon j) (fun _ => κ j)
    (fun i => (S j).equation i) (RandomInitialDualClock.equations F j) d
    (fun _ => ae_of_all _ fun ω => (min_le_right _ _).trans (RandomInitialDualClock.stageClock_le_horizon F j ω))
    (fun _ => ae_of_all _ fun _ => min_le_right _ _)
    hKX hKXI hKY hKYI μ hμ rank f hf θ C hC hGeom (ae_of_all _ hTrace)
    (ae_of_all _ fun ω r hr i h => by
      rcases (contacts_are_ranked_or_physical Rlow w x S j ω r (hr.trans (min_le_right _ _)) i).1 h with hw | hY
      · exact Or.inr (Or.inl hw)
      · exact Or.inl hY)
    (ae_of_all _ fun ω r hr i h => by
      rcases (contacts_are_ranked_or_physical Rlow w x S j ω r (hr.trans (min_le_right _ _)) i).2 h with hw | hY
      · exact Or.inr (Or.inr hw)
      · exact Or.inl hY)
    (RandomInitialDualClock.stageSensor F j) (RandomInitialDualClock.stageSensor_adapted F j)
    (ae_of_all _ (RandomInitialDualClock.stageSensor_continuous F j)) (scalarInteriorHorizon j)
    s t hst (ae_of_all _ fun _ => le_rfl) A₀ hA₀

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
