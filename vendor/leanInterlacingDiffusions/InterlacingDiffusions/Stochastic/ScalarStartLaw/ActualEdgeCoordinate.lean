module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelFellerLiveRow
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowAgreement
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowGlobal
public import InterlacingDiffusions.Analysis.ScalarDiffusionLipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! One actual edge coordinate on an open state interval with inaccessible
endpoints. The compact moving-wall construction and its Feller exhaustion
are reused with a singleton row and at most one physical predecessor. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {I : Set ℝ} {a b : ℝ → ℝ}

/-- A free coordinate (`none`), or a coordinate pushed from below (`false`)
or above (`true`) by the specified predecessor. A missing wall is a unit
away from the path in every finite-prefix equation. -/
structure ActualEdgeCoordinate (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (I : Set ℝ) (a b : ℝ → ℝ) (side : Option Bool) (Y : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) where
  path : ℝ≥0 → Ω → ℝ
  adapted : StronglyAdapted ℱ path
  continuous : ∀ᵐ ω ∂P, Continuous (fun t => path t ω)
  initial : ∀ᵐ ω ∂P, path 0 ω = ξ ω
  interior : ∀ᵐ ω ∂P, ∀ t, path t ω ∈ I
  lowerPush : ℝ≥0 → Ω → ℝ
  upperPush : ℝ≥0 → Ω → ℝ
  lowerPush_adapted : StronglyAdapted ℱ lowerPush
  upperPush_adapted : StronglyAdapted ℱ upperPush
  push_regular : ∀ᵐ ω ∂P,
    (Continuous (lowerPush · ω) ∧ Monotone (lowerPush · ω) ∧ lowerPush 0 ω = 0) ∧
    (Continuous (upperPush · ω) ∧ Monotone (upperPush · ω) ∧ upperPush 0 ω = 0)
  equation : ∀ r : Ω → ℝ≥0,
    ∃ l u : Ω → C(ℝ≥0, ℝ),
      ∃ S : ReflectedPrefixEquation P B hB ℱ hBa hind
          (fun z => Real.sqrt (2 * a z)) b l u r,
        (∀ᵐ ω ∂P, ∀ t ≤ r ω, S.path t ω = path t ω ∧
          l ω t = (if side = some false then Y t ω else path t ω - 1) ∧
          u ω t = (if side = some true then Y t ω else path t ω + 1) ∧
          S.lowerPush ω t = lowerPush t ω ∧ S.upperPush ω t = upperPush t ω) ∧
        StronglyAdapted ℱ (fun t ω => S.lowerPush ω t) ∧
        StronglyAdapted ℱ (fun t ω => S.upperPush ω t)

private def singletonEdgeWalls (side : Option Bool) : InterlacingWallIndices (Fin 1) (Fin 1) where
  lower := fun _ => if side = some false then some 0 else none
  upper := fun _ => if side = some true then some 0 else none
  ordered := by
    intro i j k hl hu
    cases side with
    | none => simp at hl
    | some s => cases s <;> simp at hl hu

/-- Interior regularity gives a linear Yamada–Watanabe modulus on each compact chart. -/
theorem compact_sqrt_two_yw (R : ScalarDiffusionRegularOn a b I)
    {l u : ℝ} (hlu : l ≤ u) (hI : Icc l u ⊆ I) :
    ∃ K : ℝ≥0, ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, x ≠ y →
      (Real.sqrt (2 * a x) - Real.sqrt (2 * a y)) ^ 2 ≤ (K : ℝ) * |x - y| := by
  let σ (x : ℝ) := Real.sqrt (2 * a x)
  have hσ : ContDiffOn ℝ 1 σ I :=
    (contDiffOn_const.mul R.diffusion).sqrt (fun x hx => (mul_pos (by norm_num) (R.positive x hx)).ne')
  obtain ⟨L,hL⟩ := (hσ.mono hI).exists_lipschitzOnWith (by norm_num) (convex_Icc l u) isCompact_Icc
  refine ⟨L^2 * (u-l).toNNReal, fun x hx y hy _ => ?_⟩
  have hxy : |x-y| ≤ u-l := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have hL' : |σ x-σ y| ≤ (L : ℝ)*|x-y| := by
    simpa only [Real.dist_eq] using hL.dist_le_mul x hx y hy
  have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg L.coe_nonneg (abs_nonneg _))).mpr hL'
  change (σ x - σ y)^2 ≤ _
  calc
    _ ≤ (L : ℝ)^2 * |x-y|^2 := by simpa only [sq_abs,mul_pow] using hsq
    _ ≤ (L : ℝ)^2 * ((u-l)*|x-y|) := by
      exact mul_le_mul_of_nonneg_left
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hxy (abs_nonneg _)) (sq_nonneg _)
    _ = _ := by rw [NNReal.coe_mul,NNReal.coe_pow,Real.coe_toNNReal _ (sub_nonneg.mpr hlu),mul_assoc]

set_option maxHeartbeats 1800000 in
/-- Produce the actual coordinate and original Brownian equations. The two
Feller divergence assumptions are on its own diffusion, and the preceding
path only needs continuity, adaptedness and interior survival. -/
theorem exists_actualEdgeCoordinate
    (R : ScalarDiffusionRegularOn a b I) {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hSigmaL : scalarFellerLowerSigma a b I c k v = ⊤)
    (hSigmaU : scalarFellerUpperSigma a b I c k v = ⊤)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (side : Option Bool) (Y : ℝ≥0 → Ω → ℝ) (hYA : StronglyAdapted ℱ Y)
    (hYC : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hYI : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ I)
    (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ 0] ξ)
    (hInit : ∀ᵐ ω ∂P, ξ ω ∈ I ∧ (side = some false → Y 0 ω ≤ ξ ω) ∧
      (side = some true → ξ ω ≤ Y 0 ω)) :
    Nonempty (ActualEdgeCoordinate hB hBa hind I a b side Y ξ) := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc
  obtain ⟨G⟩ := MultilevelBuildRowGeometry.exists_of_exhaustion (n := 0)
    (D := I) (eL := none) (eU := none) E (by simp) (by simp)
    (fun _ hl _ hu _ => R.ordConnected.out hl hu) (fun _ hz => Or.inl hz)
  let σ (x : ℝ) := Real.sqrt (2 * a x)
  let Z (t : ℝ≥0) (ω : Ω) (_ : Fin 1) := Y t ω
  let x (ω : Ω) (_ : Fin 1) := ξ ω
  let w := singletonEdgeWalls side
  have hZ : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) ∧
      ∀ t, StrictMono (Z t ω) ∧ ∀ i, Z t ω i ∈ I := by
    filter_upwards [hYC,hYI] with ω hC hI
    exact ⟨continuous_pi fun _ => hC,fun t => ⟨fun i j hij => (hij.ne (Subsingleton.elim i j)).elim,
      fun _ => hI t⟩⟩
  have hZA : StronglyAdapted ℱ Z := fun t =>
    (continuous_pi fun _ => continuous_id).comp_stronglyMeasurable (hYA t)
  have hxA : StronglyMeasurable[ℱ 0] x :=
    (continuous_pi fun _ => continuous_id).comp_stronglyMeasurable hξ
  have hx : ∀ᵐ ω ∂P, (∀ i, x ω i ∈ I) ∧
      (∀ i j, w.lower i = some j → Z 0 ω j ≤ x ω i) ∧
      (∀ i j, w.upper i = some j → x ω i ≤ Z 0 ω j) := by
    filter_upwards [hInit] with ω h
    refine ⟨fun _ => h.1,fun i j hj => h.2.1 ?_,fun i j hj => h.2.2 ?_⟩
    · by_contra hs
      simp [w,singletonEdgeWalls,hs] at hj
    · by_contra hs
      simp [w,singletonEdgeWalls,hs] at hj
  have hbG (j : ℕ) : LipschitzOnWith L b (Icc (G.outerLower j) (G.outerUpper j)) :=
    hb.mono (G.outer_mem j)
  have hσG (j : ℕ) : ContinuousOn σ (Icc (G.outerLower j) (G.outerUpper j)) :=
    (continuousOn_const.mul R.diffusion.continuousOn).sqrt.mono (G.outer_mem j)
  choose K hK using fun j => compact_sqrt_two_yw R (G.outer_order j).le (G.outer_mem j)
  obtain ⟨F⟩ := exists_multilevelBuildRowCompact (P := P) (B := fun _ => B) (hB := fun _ => hB)
    (hBa := fun _ => hBa) (hind := fun _ => hind) (σ := σ) (b := b) (w := w) (ξ := x)
    G hNull hZA hZ hxA hx scalarLinearYWModulus L K hbG hσG hK
  let S := F.toStages scalarLinearYWModulus L K hbG hK
  have hLife : ∀ᵐ ω ∂P, S.lifetime ω = ⊤ :=
    F.ae_lifetime_eq_top_of_feller R hc hk hv (by simp) (by simp) (fun _ => hSigmaL) (fun _ => hSigmaU)
  have hReg := S.ae_global_regular hLife
  have hC := hReg.mono (fun _ h => h.1)
  have hi := S.path_initial (hLife.mono fun _ h => h.symm ▸ WithTop.coe_lt_top 0)
  refine ⟨⟨fun t ω => S.path t ω 0,fun t => (continuous_apply 0).comp_stronglyMeasurable
    (S.path_adapted t),hC.mono (fun _ h => (continuous_apply 0).comp h),
    hi.mono (fun _ h => congrFun h 0),(S.ae_global_domain hLife).mono (fun _ h t => h t 0),
    fun t ω => S.lowerPush t ω 0,fun t ω => S.upperPush t ω 0,
    fun t => (continuous_apply 0).comp_stronglyMeasurable (S.lowerPush_adapted t),
    fun t => (continuous_apply 0).comp_stronglyMeasurable (S.upperPush_adapted t),
    hReg.mono (fun _ h => h.2 0),?_⟩⟩
  intro r
  obtain ⟨W,hWa,_,hW⟩ := S.exists_originalRowPrefix_with_wall_readout hLife hNull
    (hZ.mono fun _ h => h.1) G.domain_lower G.domain_upper r
  refine ⟨W.lower 0,W.upper 0,W.equation 0,?_,(hWa 0).1,(hWa 0).2⟩
  filter_upwards [hW,W.readout] with ω hwall hread t ht
  have he := hread t ht 0
  refine ⟨he.1,?_,?_,he.2⟩
  · by_cases hs : side = some false <;> simpa [w,singletonEdgeWalls,hs,Z] using (hwall t 0).1
  · by_cases hs : side = some true <;> simpa [w,singletonEdgeWalls,hs,Z] using (hwall t 0).2

end InterlacingDiffusions.Stochastic.ScalarStartLaw
