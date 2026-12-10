module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperCompact

/-! Increasing common charts recover the actual reflected
collision-killed joint observation. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall}
  (F : ∀ i, OneWallLifetimeKernelFamily a b W (hB i) ℱ (hBa i) (hind i))
  (x : Fin (n+1) → ↑(insert wall I : Set ℝ))

/-- The actual componentwise paths on the common chart. -/
abbrev oneWallChartVectorPath (j : ℕ) (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ :=
  oneWallLifetimeChartPath (F i).charts j (x i).val t ω

/-- The paths of the original maximal one-wall coordinate solutions. -/
abbrev oneWallUpperVectorPath (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ :=
  ((F i).actual (x i)).path t ω

/-- The compact closed-prefix collision gate and strict scalar clocks. -/
def oneWallChartSurvival (j : ℕ) (T : ℝ≥0) : Set Ω :=
  (collisionEvent (oneWallChartVectorPath F x j) T)ᶜ ∩
    {ω | ∀ i, T < oneWallLifetimeChartClock (F i).charts j (x i).val ω}

/-- The collision gate through the observation and strict scalar
survival on every coordinate. -/
def oneWallUpperSurvival (T : ℝ≥0) : Set Ω :=
  (collisionEvent (oneWallUpperVectorPath F x) T)ᶜ ∩
    {ω | ∀ i, (T : WithTop ℝ≥0) < ((F i).actual (x i)).lifetime ω}

theorem measurableSet_oneWallChartSurvival (j : ℕ) (T : ℝ≥0) :
    MeasurableSet (oneWallChartSurvival F x j T) := by
  have hYa : StronglyAdapted ℱ (oneWallChartVectorPath F x j) := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i =>
      ((oneWallLifetimeChartPath_adapted (F i).charts j (x i).val) t).measurable).stronglyMeasurable
  have hYc (ω : Ω) : Continuous (fun t => oneWallChartVectorPath F x j t ω) :=
    continuous_pi fun i => oneWallLifetimeChartPath_continuous (F i).charts j (x i).val ω
  apply (ℱ.le T _ (measurableSet_collisionEvent ℱ _ hYa hYc T)).compl.inter
  rw [show {ω | ∀ i, T < oneWallLifetimeChartClock (F i).charts j (x i).val ω} =
    ⋂ i, {ω | T < oneWallLifetimeChartClock (F i).charts j (x i).val ω} by ext; simp]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
    (stopping_time_nnreal_measurable
      (oneWallLifetimeChartClock_isStoppingTime (F i).charts j (x i).val))

/-- The simultaneous compact observations from a common exhaustion. -/
def oneWallChartCollisionKilledLaw (j : ℕ) (T : ℝ≥0) : Measure (Fin (n+1) → ℝ) :=
  Measure.map (oneWallChartVectorPath F x j T) (P.restrict (oneWallChartSurvival F x j T))

instance (j : ℕ) (T : ℝ≥0) : IsFiniteMeasure (oneWallChartCollisionKilledLaw F x j T) := by
  unfold oneWallChartCollisionKilledLaw
  infer_instance

/-- The actual once-reflected upper coordinates, with strict survival
before collision and every coordinate lifetime. -/
def oneWallUpperCollisionKilledLaw (T : ℝ≥0) : Measure (Fin (n+1) → ℝ) :=
  lifetimeCollisionKilledLaw P (fun t ω i => ((F i).actual (x i)).path t ω)
    (fun i => ((F i).actual (x i)).lifetime) T

instance (T : ℝ≥0) : IsFiniteMeasure (oneWallUpperCollisionKilledLaw F x T) := by
  unfold oneWallUpperCollisionKilledLaw
  infer_instance

variable (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I)
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hnoise : ∀ u ∈ I, ∀ v ∈ I, u ≠ v →
    (Real.sqrt (a u)-Real.sqrt (a v))^2 ≤ ρ |u-v|)

include R D hb hρ hnoise in
/-- Countably many actual common charts exhaust the precise survival
event, and their paths agree on the whole selected prefix. -/
theorem ae_oneWallUpperSurvival_eq_iUnion_chart (N : ℕ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P,
      (ω ∈ oneWallUpperSurvival F x T ↔ ∃ j, ω ∈ oneWallChartSurvival F x (N+j) T) ∧
      Monotone (fun j => ω ∈ oneWallChartSurvival F x (N+j) T) ∧
      ∀ j s, s ≤ T → ω ∈ oneWallChartSurvival F x (N+j) T →
        oneWallChartVectorPath F x (N+j) s ω = oneWallUpperVectorPath F x s ω := by
  let X := fun t ω i => ((F i).actual (x i)).path t ω
  let ζ := fun i => ((F i).actual (x i)).lifetime
  let κ := fun j (i : Fin (n+1)) ω => oneWallLifetimeChartClock (F i).charts j (x i).val ω
  let Y := fun j t ω i => oneWallLifetimeChartPath (F i).charts j (x i).val t ω
  let A := fun j => {ω | ∀ i, T < κ (N+j) i ω}
  let V := fun j => (collisionEvent (Y (N+j)) T)ᶜ ∩ A j
  let E := (collisionEvent X T)ᶜ ∩ {ω | ∀ i, (T : WithTop ℝ≥0) < ζ i ω}
  have hRec := ae_all_iff.mpr fun i =>
    oneWallLifetimeChart_recovers_source (F i).charts R D L hb hρ hnoise ((F i).actual (x i))
  have hMono : ∀ᵐ ω ∂P, ∀ i : Fin (n+1), Monotone (fun j => κ j i ω) := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro k
    by_cases h : j ≤ k
    · exact (oneWallLifetimeChart_consistent (F i).charts R D L hb hρ hnoise (x i).val h).mono
        fun _ hω _ => hω.1
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hRec,hMono] with ω hr hm
  have hLife (i : Fin (n+1)) :
      (T : WithTop ℝ≥0) < ζ i ω ↔ ∃ j, T < κ j i ω := by
    change (T : WithTop ℝ≥0) < ((F i).actual (x i)).lifetime ω ↔ _
    rw [← (hr i).1,lt_iSup_iff]
    exact exists_congr fun _ => WithTop.coe_lt_coe
  have hPath (j : ℕ) (hj : ω ∈ A j) (s : ℝ≥0) (hs : s ≤ T) : Y (N+j) s ω = X s ω :=
    funext fun i => (hr i).2 (N+j) s (hs.trans ((hj i).le))
  have hCollision (j : ℕ) (hj : ω ∈ A j) :
      ω ∈ collisionEvent (Y (N+j)) T ↔ ω ∈ collisionEvent X T :=
    ⟨fun ⟨s,hs,h⟩ => ⟨s,hs,hPath j hj s hs ▸ h⟩,
      fun ⟨s,hs,h⟩ => ⟨s,hs,(hPath j hj s hs).symm ▸ h⟩⟩
  refine ⟨?_,?_,fun j s hs hj => hPath j hj.2 s hs⟩
  · constructor
    · rintro ⟨hNC,hz⟩
      choose m hs using fun i => (hLife i).mp (hz i)
      let j := Finset.univ.sup m
      have hj : ω ∈ A j := fun i => (hs i).trans_le (hm i
        ((Finset.le_sup (f := m) (Finset.mem_univ i)).trans (Nat.le_add_left j N)))
      exact ⟨j,fun h => hNC ((hCollision j hj).mp h),hj⟩
    · rintro ⟨j,hj⟩
      exact ⟨fun h => hj.1 ((hCollision j hj.2).mpr h),
        fun i => (hLife i).mpr ⟨N+j,hj.2 i⟩⟩
  · intro j k hjk hj
    have hk : ω ∈ A k := fun i => (hj.2 i).trans_le (hm i (Nat.add_le_add_left hjk N))
    exact ⟨fun h => hj.1 ((hCollision j hj.2).mpr ((hCollision k hk).mp h)),hk⟩

include R D hb hρ hnoise in
/-- Every cofinal sequence of common chart observations increases to
the genuine collision- and lifetime-killed law. -/
theorem oneWallUpperCollisionKilledLaw_eq_iSup_chart (N : ℕ) (T : ℝ≥0) :
    Monotone (fun j => oneWallChartCollisionKilledLaw F x (N+j) T) ∧
    ∀ S : Set (Fin (n+1) → ℝ), MeasurableSet S →
      oneWallUpperCollisionKilledLaw F x T S = ⨆ j, oneWallChartCollisionKilledLaw F x (N+j) T S := by
  let X := oneWallUpperVectorPath F x
  let Y := fun j => oneWallChartVectorPath F x (N+j)
  let V := fun j => oneWallChartSurvival F x (N+j) T
  let E := oneWallUpperSurvival F x T
  have hEvent := ae_oneWallUpperSurvival_eq_iUnion_chart F x R D L hb hρ hnoise N T
  have hV (j : ℕ) : MeasurableSet (V j) := measurableSet_oneWallChartSurvival F x (N+j) T
  have hXm : Measurable (X T) := Measurable.of_eval fun i =>
    ((((F i).actual (x i)).path_adapted T).mono (ℱ.le T)).measurable
  have hMap (j : ℕ) : oneWallChartCollisionKilledLaw F x (N+j) T =
      Measure.map (X T) (P.restrict (V j)) := by
    change Measure.map (Y j T) (P.restrict (V j)) = _
    exact Measure.map_congr ((ae_restrict_iff' (hV j)).mpr
      (hEvent.mono fun _ h => h.2.2 j T le_rfl))
  refine ⟨?_,?_⟩
  · intro j k hjk
    change oneWallChartCollisionKilledLaw F x (N+j) T ≤ oneWallChartCollisionKilledLaw F x (N+k) T
    rw [hMap j,hMap k]
    exact Measure.map_mono (Measure.restrict_mono_ae (hEvent.mono fun _ h => h.2.1 hjk)) hXm
  · intro S hS
    change Measure.map (X T) (P.restrict E) S = _
    have hUnion : E =ᵐ[P] ⋃ j, V j := hEvent.mono fun _ h => propext (h.1.trans mem_iUnion.symm)
    rw [Measure.restrict_congr_set hUnion,Measure.map_apply hXm hS,Measure.restrict_apply (hXm hS),
      inter_iUnion,measure_iUnion_eq_iSup_accumulate]
    apply iSup_congr
    intro j
    rw [hMap j,Measure.map_apply hXm hS,Measure.restrict_apply (hXm hS)]
    apply measure_congr
    filter_upwards [hEvent] with ω hω
    simp only [mem_accumulate,mem_inter_iff]
    exact propext ⟨fun ⟨k,hkj,hS,hVk⟩ => ⟨hS,hω.2.1 hkj hVk⟩,
      fun h => ⟨j,le_rfl,h.1,h.2⟩⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
