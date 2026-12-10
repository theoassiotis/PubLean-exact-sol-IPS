module

public import InterlacingDiffusions.Analysis.ScalarTwoRegularExtension
public import InterlacingDiffusions.Stochastic.TwoLevelInteriorConstruction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallStability
public import InterlacingDiffusions.Stochastic.ReflectedYWContactConsistency

/-! Compact upper equations for the unequal-size system with two physical
reflecting ends. Both ends stay in the same closed interval at every stage. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

variable {Ω ι : Type*} [Fintype ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion (Ioo l u) (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (δ : ℕ → ℝ)

omit [Fintype ι] in
/-- Exterior lower slots use the actual left endpoint. All other slots
use the ranked stopped autonomous coordinate. -/
def lower (j : ℕ) : ι → Ω → C(ℝ≥0,ℝ) :=
  InterlacingWallIndices.wall (DualInterlacingClock.wallPath F (δ j) j) l w.lower

omit [Fintype ι] in
/-- Exterior upper slots use the actual right endpoint. All other slots
use the ranked stopped autonomous coordinate. -/
def upper (j : ℕ) : ι → Ω → C(ℝ≥0,ℝ) :=
  InterlacingWallIndices.wall (DualInterlacingClock.wallPath F (δ j) j) u w.upper

set_option quotPrecheck false
local notation "lo" => lower F w δ
local notation "hi" => upper F w δ
local notation "σ" => (fun r => Real.sqrt (2*a r))

omit [Fintype ι] in
theorem wall_mem_open (j : ℕ) (ω : Ω) (t : ℝ≥0) (k : Fin (n+1)) :
    DualInterlacingClock.walls F (δ j) j t ω k ∈ Ioo l u :=
  (E k).inside j (DualInterlacingClock.walls_bounds F (δ j) j ω t k)

omit [Fintype ι] in
theorem lower_lt_upper (hlu : l < u) (hδ : ∀ j, 0 < δ j)
    (hGap : ∀ j (k : Fin n), 2*δ j ≤ y k.succ-y k.castSucc)
    (j : ℕ) (ω : Ω) (t : ℝ≥0) (i : ι) : lo j i ω t < hi j i ω t := by
  cases hl : w.lower i <;> cases hu : w.upper i
  · simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply] using hlu
  · rename_i k
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply,
      DualInterlacingClock.wallPath_apply] using (wall_mem_open F δ j ω t k).1
  · rename_i k
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply,
      DualInterlacingClock.wallPath_apply] using (wall_mem_open F δ j ω t k).2
  · rename_i k k'
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,DualInterlacingClock.wallPath_apply]
      using DualInterlacingClock.walls_strictMono F (hδ j) (hGap j) j ω t (w.ordered i k k' hl hu)

/-- Nondegenerate regular endpoint traces let the original upper noise
and Lipschitz drift be used on the entire physical interval. -/
theorem exists_closed_coefficients
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) :
    ∃ K : ℝ≥0, LipschitzOnWith L b (Icc l u) ∧ ContinuousOn σ (Icc l u) ∧
      ∀ x ∈ Icc l u, ∀ z ∈ Icc l u, (σ x-σ z)^2 ≤ (K : ℝ)*|x-z| := by
  obtain ⟨G⟩ := exists_scalarTwoRegularExtension_of_bcPlus R hlu Dₗ Dᵤ
  let g (r : ℝ) := Real.sqrt (2 * G.diffusion r)
  have hg : ContDiffOn ℝ 1 g univ :=
    (contDiffOn_const.mul G.regular.diffusion).sqrt (fun z hz =>
      (mul_pos (by norm_num) (G.regular.positive z hz)).ne')
  have hgc := (hg.continuousOn_deriv_of_isOpen isOpen_univ le_rfl).mono
    (subset_univ (Icc l u))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hLip : LipschitzOnWith C.toNNReal g (Icc l u) :=
    Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun z _ => (hg.differentiableOn_one z (mem_univ _)).differentiableAt univ_mem)
      (fun z hz => NNReal.coe_le_coe.mp ((hC z hz).trans (Real.le_coe_toNNReal C)))
      (convex_Icc l u)
  have hbc : ContinuousOn b (Icc l u) :=
    (G.regular.drift.mono (subset_univ _)).congr (fun _ hz => (G.drift_eq hz).symm)
  have heq : EqOn g σ (Icc l u) := fun _ hz =>
    congrArg (fun r => Real.sqrt (2*r)) (G.diffusion_eq hz)
  have hσ : LipschitzOnWith C.toNNReal σ (Icc l u) := fun x hx z hz => by
    rw [← heq hx,← heq hz]
    exact hLip hx hz
  refine ⟨C.toNNReal^2*(u-l).toNNReal,?_,hσ.continuousOn,
    ScalarStartLaw.fixedWall_noise_linearModulus hlu.le C.toNNReal hσ⟩
  rw [← closure_Ioo hlu.ne] at hbc ⊢
  exact hb.closure hbc

variable (x : ι → ℝ)
  (XB : ι → ℝ≥0 → Ω → ℝ) (hXB : ∀ i, IsBrownianReal (XB i) P)
  (hXBa : ∀ i, StronglyAdapted ℱ (XB i))
  (hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P)

/-- At each lower clock, all upper equations use the original
coefficients and the same two physical walls. -/
theorem exists_prefixes
    (hlu : l < u) (L K : ℝ≥0) (hb : LipschitzOnWith L b (Icc l u))
    (hσ : ContinuousOn σ (Icc l u))
    (hN : ∀ z ∈ Icc l u, ∀ v ∈ Icc l u, (σ z-σ v)^2 ≤ (K : ℝ)*|z-v|)
    (hδ : ∀ j, 0 < δ j) (hGap : ∀ j (k : Fin n), 2*δ j ≤ y k.succ-y k.castSucc)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hx : ∀ i, x i ∈ Icc l u)
    (hInitL : ∀ i k, w.lower i = some k → y k ≤ x i)
    (hInitU : ∀ i k, w.upper i = some k → x i ≤ y k) :
    Nonempty (∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b
      l u (scalarInteriorHorizon j) (lo j) (hi j) (fun i _ => x i)) := by
  have hExists (j : ℕ) := by
    have hYa (k : Fin (n+1)) : Adapted ℱ (fun t ω => DualInterlacingClock.wallPath F (δ j) j k ω t) :=
      fun t => (DualInterlacingClock.wallPath_adapted F (δ j) j k t).measurable
    have hInitLo (i : ι) (ω : Ω) : lo j i ω 0 ≤ x i := by
      cases h : w.lower i with
      | none => simpa only [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using (hx i).1
      | some k =>
          simpa only [lower,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply,
            DualInterlacingClock.walls_initial] using hInitL i k h
    have hInitHi (i : ι) (ω : Ω) : x i ≤ hi j i ω 0 := by
      cases h : w.upper i with
      | none => simpa only [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using (hx i).2
      | some k =>
          simpa only [upper,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply,
            DualInterlacingClock.walls_initial] using hInitU i k h
    have hDomain (i : ι) (ω : Ω) (t : ℝ≥0) : l ≤ lo j i ω t ∧ hi j i ω t ≤ u := by
      constructor
      · cases h : w.lower i with
        | none => simp only [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply,le_refl]
        | some k =>
            simpa only [lower,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply] using
              (wall_mem_open F δ j ω t k).1.le
      · cases h : w.upper i with
        | none => simp only [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply,le_refl]
        | some k =>
            simpa only [upper,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply] using
              (wall_mem_open F δ j ω t k).2.le
    exact exists_compact_coordinate_prefix_family XB hXB ℱ hXBa hindX hNull b σ l u hlu.le L hb hσ
      scalarLinearYWModulus K (fun z hz v hv _ => hN z hz v hv) (fun i _ => x i)
      (fun _ => stronglyMeasurable_const) (lo j) (hi j)
      (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i hYa)
      (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i hYa) (scalarInteriorHorizon j)
      (fun i ω t _ => lower_lt_upper F w δ hlu hδ hGap j ω t i)
      hInitLo hInitHi (fun i ω t _ => hDomain i ω t)
  exact ⟨fun j => Classical.choice (hExists j)⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
