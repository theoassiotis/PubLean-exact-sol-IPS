module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointClosedBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularActualStoppedBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSmallTimeRankedAction

/-! The two-wall compact stopped determinant identifies the conditional
positive-delay tests on the strictly surviving joint process. -/

@[expose] public section
noncomputable section

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

open ScalarStartLaw ScalarTwoRegularSiegmundFamily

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
  {y : Fin (n+1) → ℝ} {E : ∀ j, ScalarInteriorExhaustion (Ioo l u) (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices (Fin nx) (Fin (n+1))) (x : Fin nx → ℝ)
  {XB : Fin nx → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (A : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) F w x)
  (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)

local notation "Idx" => (Fin nx ⊕ Fin (n+1))
local notation "I" => Ioo l u
local notation "κ" => (fun j => DualInterlacingClock.stageClock F (A.delta j) j)
local notation "τ" => DualInterlacingClock.lifetime F A.delta
local notation "Z" => state F w A.delta x A.prefixes
local notation "Zraw" => rawState F w A.delta x A.prefixes
local notation "cut" => cutoffTest F w A.delta x A.prefixes
local notation "kill" => killedTest F w A.delta x A.prefixes
local notation "Q" => L.actualTwoRegularProductBlockTest hlu hNull₀ Lb hb R G hc
local notation "Qc" => L.actualTwoRegularClosedProductBlockTest hlu hNull₀ Lb hb R G hc

variable
    (hcross : ∀ i k : Fin nx ⊕ Fin (n+1), i ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω - (Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB k) t ω - (Sum.elim XB YB k) s ω) P)
    (hjoint : ∀ i k : Fin nx ⊕ Fin (n+1), i ≠ k → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω - (Sum.elim XB YB i) s ω,
         (Sum.elim XB YB k) t ω - (Sum.elim XB YB k) s ω)) inferInstance) (ℱ s) P)

include hNull hcross hjoint

/-- The literal product block has zero conditional increment at positive
delay, on the strict survival event of the lower pair clock. -/
theorem actualProductBlockKilled_setIntegral_increment_zero
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (Idx → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx (n+1) KX KY))
    (rank : Matrix (Fin nx) (Fin (n+1)) ℝ) (f : (Idx → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let V := kill (fun v z => Q μ rank f (θ-(v : ℝ)) z)
    Integrable (fun ω => V t ω-V s ω) P ∧
      (∫ ω in A₀, V t ω-V s ω ∂P) = 0 := by
  let q (v : ℝ≥0) (z : Idx → ℝ) := Q μ rank f (θ-(v : ℝ)) z
  let qc := Qc μ rank f θ
  have hQ := L.actualTwoRegularClosedProductBlockTest_continuousOn hlu hNull₀ Lb hb R G hc
    hKX hKXI hKY hKYI μ hμ rank f hf θ t htθ
  have hZero (v : ℝ≥0 × (Idx → ℝ)) (_ : v ∈ observationBox l u t)
      (hd : (¬ Injective (fun k : Fin (n+1) => v.2 (.inr k))) ∨
        ∃ k : Fin (n+1), v.2 (.inr k) = l ∨ v.2 (.inr k) = u) : uncurry qc v = 0 :=
    L.actualTwoRegularClosedProductBlockTest_eq_zero_of_lower_death hlu hNull₀ Lb hb R G hc
      μ rank f θ v.1 v.2 hd
  have hEq (v : ℝ≥0) (hv : v ≤ t) (z : Idx → ℝ) (hz : ∀ k : Fin (n+1), z (.inr k) ∈ I) :
      qc v z = q v z :=
    L.actualTwoRegularClosedProductBlockTest_eq hlu hNull₀ Lb hb R G hc
      hKX hKXI hKY μ hμ rank f θ v ((NNReal.coe_le_coe.mpr hv).trans_lt htθ) z hz
  have hCut (j : ℕ) (v : ℝ≥0) (hv : v ≤ t) : cut qc v j = cut q v j := by
    funext ω
    let e := min v (κ j ω)
    have hLower := (rawState_mem F w A.delta x A.prefixes j ω e (min_le_right _ _)).2
    exact hEq e ((min_le_left _ _).trans hv) (Zraw j e ω) (fun k => (E k).inside j (hLower k))
  have hMean (j : ℕ) : Integrable (fun ω => cut qc t j ω-cut qc s j ω) P ∧
      (∫ ω in A₀, cut qc t j ω-cut qc s j ω ∂P) = 0 := by
    rw [hCut j t le_rfl,hCut j s hst]
    exact actualProductBlockCutoff_setIntegral_increment_zero L hlu hNull₀ Lb hb R G hc
      F w A.delta x A.prefixes hcross hjoint hKX hKXI hKY hKYI μ hμ rank f hf θ s t hst htθ A₀ hA₀ j
  have h := killedTest_setIntegral_increment_zero F w A.delta x A.prefixes
    A.delta_pos A.delta_antitone A.delta_zero A.gap A.patch hlu R hNull qc s t hst A₀ hQ hZero hMean
  have hKill (v : ℝ≥0) (hv : v ≤ t) : kill qc v =ᵐ[P] kill q v := by
    filter_upwards [rawState_eq_state F w A.delta x A.prefixes A.patch] with ω hPatch
    by_cases hLive : (v : WithTop ℝ≥0) < τ ω
    · obtain ⟨j,hj⟩ := (DualInterlacingClock.lt_lifetime_iff F A.delta ω v).mp hLive
      have hLower := (rawState_mem F w A.delta x A.prefixes j ω v hj.le).2
      simp only [killedTest,ite_eq_left hLive,← hPatch j v hj.le]
      exact hEq v hv _ (fun k => (E k).inside j (hLower k))
    · simp only [killedTest,ite_eq_right hLive]
  have ha := (hKill t le_rfl).sub (hKill s hst)
  exact ⟨h.1.congr ha, (integral_congr_ae (ae_restrict_of_ae ha.symm)).trans h.2⟩

/-- The same strictly killed positive-delay identity in the merged terminal
rank order. -/
theorem actualRankedBlockKilled_setIntegral_increment_zero
    {m : ℕ} (r : Fin m ≃ Idx) {K : Set (Fin m → ℝ)}
    (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
    (f : (Fin m → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let V := kill (fun v z => L.actualTwoRegularRankedBlockTest hlu hNull₀ Lb hb R G hc r
      (K := K) f (θ-(v : ℝ)) z)
    Integrable (fun ω => V t ω-V s ω) P ∧
      (∫ ω in A₀, V t ω-V s ω ∂P) = 0 := by
  obtain ⟨H,hH,hHI,hμ⟩ := exists_rankedProductTerminalBox r hK hKI
  exact actualProductBlockKilled_setIntegral_increment_zero L hlu hNull₀ Lb hb R G hc F w x A
    hNull hcross hjoint hH hHI hH hHI (rankedProductTerminalMeasure r K) hμ
    (fun i j => flowRankShift (fun z => (r.symm z).val) (.inl i) (.inr j))
    (fun z => f ((rankedProductTerminalEquiv r).symm z))
    (hf.comp (continuous_rankedProductTerminalEquiv_symm r)) θ s t hst htθ A₀ hA₀

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
