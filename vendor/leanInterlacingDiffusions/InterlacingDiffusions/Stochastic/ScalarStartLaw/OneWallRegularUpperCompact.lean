module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedWallCompactCollision
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeCollision

/-! The compact alternating identity on the original one-wall source paths. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}

/-- Strict compact one-wall survival, including the closed collision
test and the original artificial coordinate clocks. -/
def oneWallCappedCollisionSurvival (X : ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (isLower : Bool) (l u : ℝ) (H T : ℝ≥0) : Set Ω :=
  (collisionEvent X T)ᶜ ∩
    {ω | ∀ i, T < compactScalarOneWallExit isLower l u (fun t ω => X t ω i) H ω}

theorem measurableSet_oneWallCappedCollisionSurvival (X : ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous (fun t => X t ω))
    (isLower : Bool) (l u : ℝ) (H T : ℝ≥0) :
    MeasurableSet[ℱ T] (oneWallCappedCollisionSurvival X isLower l u H T) := by
  apply (measurableSet_collisionEvent ℱ X hXa hXc T).compl.inter
  have hr : IsStoppingTime ℱ (fun _ : Ω => (T : WithTop ℝ≥0)) := isStoppingTime_const ℱ T
  rw [← IsStoppingTime.measurableSpace_const ℱ T]
  rw [show {ω | ∀ i, T < compactScalarOneWallExit isLower l u (fun t ω => X t ω i) H ω} =
    ⋂ i, {ω | T < compactScalarOneWallExit isLower l u (fun t ω => X t ω i) H ω} by
      ext; simp]
  apply MeasurableSet.iInter
  intro i
  have hi := compactScalarOneWallExit_isStoppingTime
    (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
    (fun ω => (continuous_apply i).comp (hXc ω)) isLower l u H
  simpa only [compl_ofPred, not_le, WithTop.coe_lt_coe] using
    (hi.measurableSet_stopping_time_le hr).compl

/-- Compact one-wall observations retain the true reflecting endpoint
and are killed at collision or the opposite artificial endpoint or cap. -/
def oneWallCappedCollisionKilledLaw (P : Measure Ω) (X : ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (isLower : Bool) (l u : ℝ) (H T : ℝ≥0) : Measure (Fin (n+1) → ℝ) :=
  Measure.map (X T) (P.restrict (oneWallCappedCollisionSurvival X isLower l u H T))

instance {Q : Measure Ω} [IsFiniteMeasure Q] (X : ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (isLower : Bool) (l u : ℝ) (H T : ℝ≥0) :
    IsFiniteMeasure (oneWallCappedCollisionKilledLaw Q X isLower l u H T) := by
  unfold oneWallCappedCollisionKilledLaw
  infer_instance

variable {σ b : ℝ → ℝ} {isLower : Bool} {l u : ℝ}

variable {σe be : ℝ → ℝ} {hσe : Continuous σe}

/-- The original and auxiliary reflected paths agree before the strict
compact survival gate. The guard keeps the physical wall in its interior. -/
theorem ae_oneWallCappedCollisionSurvival_eq_guarded
    (x : Fin (n+1) → Icc l u)
    (F : ∀ i, CompactScalarOneWallSolution P (B i) (hB i) ℱ (hBa i) (hind i)
      σ b isLower l u (fun _ => (x i).1))
    {U : ℝ≥0} (Z : ∀ i, FixedWallPicardPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
      σe be hσe l u U (fun _ => (x i).1))
    (hlu : l ≤ u) (Lσ Lb : ℝ≥0)
    (hσ : LipschitzOnWith Lσ σ (Icc l u)) (hb : LipschitzOnWith Lb b (Icc l u))
    (hσeq : ∀ z ∈ Icc l u, σe z = σ z) (hbeq : ∀ z ∈ Icc l u, be z = b z)
    {H T : ℝ≥0} (hTH : T < H) (hU : T < U) :
    let V := fun t ω i => (F i).path ω t
    let X := fun t ω i => (Z i).solution.path t ω
    let Dv := oneWallCappedCollisionSurvival V isLower l u H T
    let Dx := (collisionEvent X T)ᶜ ∩ compactVectorSurvival X
      (oneWallGuardLower isLower l) (oneWallGuardUpper isLower u) H (fun _ => T)
    ∀ᵐ ω ∂P, (ω ∈ Dv ↔ ω ∈ Dx) ∧
      ∀ s ≤ T, ω ∈ Dv → V s ω = X s ω := by
  intro V X Dv Dx
  let gl := oneWallGuardLower isLower l
  let gu := oneWallGuardUpper isLower u
  have hCmp := ae_all_iff.mpr fun i =>
    compactScalarOneWall_agrees_fixedWallPicardPrefix (F i) (Z i)
      (fun _ => (x i).property) hlu Lσ Lb hσ hb hσeq hbeq
  filter_upwards [hCmp] with ω hc
  have hGate (i : Fin (n+1)) :
      T < compactScalarOneWallExit isLower l u (fun t ω => V t ω i) H ω ↔
        T < scalarInteriorExit (fun t ω => X t ω i) gl gu H ω := by
    let Vi := fun t ω => V t ω i
    let Xi := fun t ω => X t ω i
    have hF := compactScalarOneWallExit_lt_iff_lifetime isLower l u Vi H T ω hTH
    have hFU := compactScalarOneWallExit_lt_iff_lifetime isLower l u Vi U T ω hU
    have hX := compactScalarOneWallExit_lt_iff_lifetime isLower l u Xi H T ω hTH
    have hXU := compactScalarOneWallExit_lt_iff_lifetime isLower l u Xi U T ω hU
    have hGuard := compactScalarOneWallExit_eq_guarded isLower l u Xi H ω
      ((Z i).continuous_path ω) (fun t _ => (Z i).path_mem ω t)
    rw [← hGuard, hF, ← hFU, (hc i).1, hXU, ← hX]
  have hPath (hAlive : ∀ i, T < compactScalarOneWallExit isLower l u (fun t ω => V t ω i) H ω)
      (s : ℝ≥0) (hs : s ≤ T) : V s ω = X s ω := by
    funext i
    have hF := compactScalarOneWallExit_lt_iff_lifetime isLower l u (fun t ω => V t ω i) H T ω hTH
    have hFU := compactScalarOneWallExit_lt_iff_lifetime isLower l u (fun t ω => V t ω i) U T ω hU
    exact (hc i).2 s (hs.trans ((hFU.mpr (hF.mp (hAlive i))).le))
  have hColl (hAlive : ∀ i, T < compactScalarOneWallExit isLower l u (fun t ω => V t ω i) H ω) :
      ω ∈ collisionEvent V T ↔ ω ∈ collisionEvent X T :=
    ⟨fun ⟨s,hs,h⟩ => ⟨s,hs,hPath hAlive s hs ▸ h⟩,
      fun ⟨s,hs,h⟩ => ⟨s,hs,(hPath hAlive s hs).symm ▸ h⟩⟩
  refine ⟨⟨?_,?_⟩,fun s hs h => hPath h.2 s hs⟩
  · intro h
    exact ⟨fun hx => h.1 ((hColl h.2).mpr hx), fun i => (hGate i).mp (h.2 i)⟩
  · intro h
    have ha := fun i => (hGate i).mpr (h.2 i)
    exact ⟨fun hv => h.1 ((hColl ha).mp hv),ha⟩

/-- The exact compact identity, transferred to the original one-wall
paths through their common pre-exit prefix. -/
theorem integral_oneWallCappedCollisionKilledLaw_eq
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hlu : l < u) (Lσ Lb : ℝ≥0)
    (hσ : LipschitzOnWith Lσ σ (Icc l u)) (hb : LipschitzOnWith Lb b (Icc l u))
    (F : ∀ i (y : Icc l u), CompactScalarOneWallSolution P (B i) (hB i) ℱ (hBa i) (hind i)
      σ b isLower l u (fun _ => y.1))
    (x : Fin (n+1) → Icc l u) (hx : StrictMono (fun i => (x i).1))
    (H T : ℝ≥0) (hTH : T < H)
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hBnd : ∀ y, ‖f y‖ ≤ C) :
    (∫ y, f y ∂oneWallCappedCollisionKilledLaw P (fun t ω i => (F i (x i)).path ω t)
      isLower l u H T) =
      ∫ y, chamberAlternatingExtension f y ∂Measure.pi (fun i =>
        compactScalarOneWallKernel (F i) (x i) T) := by
  let σe := retractCoefficient σ l u hlu.le
  let be := retractCoefficient b l u hlu.le
  obtain ⟨Cσ,hσe,hσeq,hσb⟩ := bounded_lipschitz_drift_extension_Icc σ l u hlu.le Lσ hσ
  obtain ⟨Cb,hbe,hbeq,hbb⟩ := bounded_lipschitz_drift_extension_Icc b l u hlu.le Lb hb
  let Z (i : Fin (n+1)) (y : Icc l u) (S : ℝ≥0) :
      FixedWallPicardPrefix P (B i) (hB i) ℱ (hBa i) (hind i) σe be hσe.continuous l u S
        (fun _ => y.1) :=
    (exists_fixedWallPicardPrefix (hB := hB i) (hBa := hBa i) (hind := hind i)
      (fun N _ hN => hNull N hN) σe be Lσ Lb Cσ Cb hσe hbe hσb hbb l u hlu S
      (fun _ => y.1) stronglyMeasurable_const (fun _ => y.property)).some
  let U := T+H
  let V (s : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (F i (x i)).path ω s
  let X (s : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (Z i (x i) U).solution.path s ω
  let gl := oneWallGuardLower isLower l
  let gu := oneWallGuardUpper isLower u
  have hU : T < U := lt_add_of_pos_right T (zero_le.trans_lt hTH)
  let Dv := oneWallCappedCollisionSurvival V isLower l u H T
  let Dx := (collisionEvent X T)ᶜ ∩ compactVectorSurvival X gl gu H (fun _ => T)
  have hEvent := ae_oneWallCappedCollisionSurvival_eq_guarded x (fun i => F i (x i))
    (fun i => Z i (x i) U) hlu.le Lσ Lb hσ hb hσeq hbeq hTH hU
  have hXa : StronglyAdapted ℱ X := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => ((Z i (x i) U).solution.adapted t).measurable).stronglyMeasurable
  have hXc (ω : Ω) : Continuous (fun t => X t ω) :=
    continuous_pi fun i => (Z i (x i) U).continuous_path ω
  have hDx : MeasurableSet Dx := by
    have hr : IsStoppingTime ℱ (fun _ : Ω => (T : WithTop ℝ≥0)) := isStoppingTime_const ℱ T
    exact (ℱ.le T _ (measurableSet_collisionEvent ℱ X hXa hXc T)).compl.inter
      (hr.measurableSpace_le _ (measurableSet_compactVectorSurvival_stopped X hXa hXc gl gu H hr))
  have hSets : Dv =ᵐ[P] Dx := hEvent.mono fun _ h => propext h.1
  have hMap : oneWallCappedCollisionKilledLaw P V isLower l u H T =
      compactCollisionKilledLaw P X gl gu H T id := by
    change Measure.map (V T) (P.restrict Dv) = Measure.map (X T) (P.restrict Dx)
    rw [Measure.restrict_congr_set hSets]
    exact Measure.map_congr ((ae_restrict_iff' hDx).mpr
      (hEvent.mono fun _ h hmem => h.2 T le_rfl (h.1.mpr hmem)))
  change (∫ y, f y ∂oneWallCappedCollisionKilledLaw P V isLower l u H T) = _
  rw [hMap]
  exact integral_fixedWall_guardedCollisionKilledLaw_eq_actualScalarRows hσe hbe hσb hbb hlu
    (fun i y => Z i y H) hNull hPaths hVector x hx (fun i => Z i (x i) U) 0 isLower F
    hσ hb hσeq hbeq T hTH le_rfl f hf C hC hBnd

end InterlacingDiffusions.Stochastic.ScalarStartLaw
