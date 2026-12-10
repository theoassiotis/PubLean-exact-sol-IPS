module

public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltReferencePhysical
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerKMKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeLimit

/-! Exhaust the compact conditional Karlin–McGregor reference on the same
Brownian basis as the original independent upper coordinates. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private def compactReferenceEvent {Ω : Type*} {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (l u : ℝ) (V t : ℝ≥0) : Set Ω :=
  (collisionEvent X t)ᶜ ∩ compactVectorSurvival X l u V (fun _ => t)

private theorem measurableSet_compactReferenceEvent {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hX : ∀ t, Measurable (X t))
    (hC : ∀ ω, Continuous (fun t => X t ω)) (h₀ : ∀ ω, StrictMono (X 0 ω))
    (l u : ℝ) {V t : ℝ≥0} (ht : t < V) :
    MeasurableSet (compactReferenceEvent X l u V t) := by
  unfold compactReferenceEvent
  rw [compactKilledEvent_eq_openPathSurvival X hC h₀ l u ht]
  exact measurableSet_openPathSurvival
    (isOpen_interiorStrictChamber (I := Ioo l u) isOpen_Ioo n) X t (fun r _ => hX r) hC

private theorem compactReferenceEvent_mono_of_consistency {Ω : Type*} {n : ℕ}
    (X Y : ℝ≥0 → Ω → Fin n → ℝ) (l u l' u' : ℝ) (V V' t : ℝ≥0)
    (ω : Ω)
    (h : ∀ i : Fin n,
      scalarInteriorExit (fun r ω => X r ω i) l u V ω ≤
        scalarInteriorExit (fun r ω => Y r ω i) l' u' V' ω ∧
      ∀ r ≤ scalarInteriorExit (fun r ω => X r ω i) l u V ω, X r ω i = Y r ω i)
    (hω : ω ∈ compactReferenceEvent X l u V t) :
    ω ∈ compactReferenceEvent Y l' u' V' t ∧ X t ω = Y t ω := by
  have hp (r : ℝ≥0) (hr : r ≤ t) : X r ω = Y r ω :=
    funext fun i => (h i).2 r (hr.trans (hω.2 i).le)
  refine ⟨⟨?_,fun i => (hω.2 i).trans_le (h i).1⟩,hp t le_rfl⟩
  rintro ⟨r,hr,hc⟩
  exact hω.1 ⟨r,hr,(hp r hr).symm ▸ hc⟩

private theorem compactCollisionKilledLaw_mono_of_consistency {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ) (l u l' u' : ℝ) (V V' t : ℝ≥0)
    (hX : Measurable (X t)) (hY : Measurable (Y t))
    (h : ∀ᵐ ω ∂P, ∀ i : Fin n,
      scalarInteriorExit (fun r ω => X r ω i) l u V ω ≤
        scalarInteriorExit (fun r ω => Y r ω i) l' u' V' ω ∧
      ∀ r ≤ scalarInteriorExit (fun r ω => X r ω i) l u V ω, X r ω i = Y r ω i) :
    compactCollisionKilledLaw P X l u V t id ≤ compactCollisionKilledLaw P Y l' u' V' t id := by
  apply Measure.le_iff.mpr
  intro A hA
  change ((P.restrict (compactReferenceEvent X l u V t)).map (X t)) A ≤
    ((P.restrict (compactReferenceEvent Y l' u' V' t)).map (Y t)) A
  rw [Measure.map_apply hX hA, Measure.map_apply hY hA,
    Measure.restrict_apply (hX hA), Measure.restrict_apply (hY hA)]
  apply measure_mono_ae
  filter_upwards [h] with ω hω hmem
  obtain ⟨hS,he⟩ := compactReferenceEvent_mono_of_consistency X Y l u l' u' V V' t ω hω hmem.2
  refine ⟨?_,hS⟩
  change Y t ω ∈ A
  rw [← he]
  exact hmem.1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

private theorem compactReference_path_eq_lifetimeChart (R : ScalarDiffusionRegularOn a b I)
    (x : I) (i : Fin (n+1)) (j : ℕ) (hj : startingStage E x ≤ j)
    (F : ScalarInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i) a b
      (exhaustionAtStart E (startingStage E x) (mem_startingStage E x)))
    (U : ScalarStoppedPrefixSDE P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2*a z)) b (E.lower j) (E.upper j) x.val (scalarInteriorHorizon j))
    (d : ℝ≥0) (hNoise : ∀ᵐ ω ∂P, ∀ r, ‖U.noise r ω‖ ≤ (d : ℝ)) :
    ∀ᵐ ω ∂P, scalarInteriorExit U.path (E.lower j) (E.upper j) (scalarInteriorHorizon j) ω =
      F.clock j ω ∧ ∀ r ≤ F.clock j ω, U.path r ω = F.path r ω := by
  let D := exhaustionAtStart E (startingStage E x) (mem_startingStage E x)
  have hl : D.lower j = E.lower j := by simp [D,exhaustionAtStart,max_eq_left hj]
  have hu : D.upper j = E.upper j := by simp [D,exhaustionAtStart,max_eq_left hj]
  have hIn := stage_inside hj (mem_startingStage E x)
  have hUF := ScalarStoppedPrefixSDE.nested_consistent_of_regular (hB i) ℱ (hBa i) (hind i)
    R hl.le hIn.2 hIn.1 hu.ge (D.inside j) (scalarInteriorHorizon_pos j)
    (scalarInteriorHorizon_pos j) le_rfl U (F.prefix_data j) d (F.noise_cap j) hNoise (F.noise_bound j)
  have hFU := ScalarStoppedPrefixSDE.nested_consistent_of_regular (hB i) ℱ (hBa i) (hind i)
    R hl.ge (D.upper_initial j) (D.lower_initial j) hu.le (E.inside j) (scalarInteriorHorizon_pos j)
    (scalarInteriorHorizon_pos j) le_rfl (F.prefix_data j) U (F.noise_cap j) d (F.noise_bound j) hNoise
  filter_upwards [hUF,hFU,F.path_prefix] with ω h₁ h₂ hp
  exact ⟨le_antisymm h₁.1 h₂.1, fun r hr => (h₂.2 r hr).symm.trans (hp j r hr).symm⟩

private theorem compactReference_cast_observations (x : ℝ) (i : Fin (n+1)) {j k : ℕ} (he : j = k)
    (U : ScalarStoppedPrefixSDE P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2*a z)) b (E.lower j) (E.upper j) x (scalarInteriorHorizon j)) :
    let V : ScalarStoppedPrefixSDE P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2*a z)) b (E.lower k) (E.upper k) x (scalarInteriorHorizon k) := he ▸ U
    V.path = U.path ∧ V.noise = U.noise := by
  subst k
  exact ⟨rfl,rfl⟩

private theorem compactReferenceEvents_exhaust_lifetime {N : ℕ}
    (R : ScalarDiffusionRegularOn a b I) (x : interiorStrictChamber I (n+1))
    (hN : ∀ i, startingStage E (⟨x.val i,x.property.2 i⟩ : I) ≤ N)
    (F : ∀ i, ScalarInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i) a b
      (exhaustionAtStart E (startingStage E (⟨x.val i,x.property.2 i⟩ : I))
        (mem_startingStage E (⟨x.val i,x.property.2 i⟩ : I))))
    (S : ∀ j i, ScalarStoppedPrefixSDE P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2*a z)) b (E.lower (N+j)) (E.upper (N+j))
      (x.val i) (scalarInteriorHorizon (N+j)))
    (d : ℕ → Fin (n+1) → ℝ≥0)
    (hD : ∀ j i, ∀ᵐ ω ∂P, ∀ r, ‖(S j i).noise r ω‖ ≤ (d j i : ℝ))
    (t : ℝ≥0) :
    let X (r : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (F i).path r ω
    let Y (j : ℕ) (r : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (S j i).path r ω
    let V (j : ℕ) := compactReferenceEvent (Y j) (E.lower (N+j)) (E.upper (N+j))
      (scalarInteriorHorizon (N+j)) t
    let D := (collisionEvent X t)ᶜ ∩ {ω | ∀ i, (t : WithTop ℝ≥0) < (F i).lifetime ω}
    ∀ᵐ ω ∂P, (ω ∈ D ↔ ∃ j, ω ∈ V j) ∧ Monotone (fun j => ω ∈ V j) ∧
      ∀ j, ω ∈ V j → Y j t ω = X t ω := by
  intro X Y V D
  have hClock := ae_all_iff.mpr fun j => ae_all_iff.mpr fun i =>
    compactReference_path_eq_lifetimeChart R ⟨x.val i,x.property.2 i⟩ i (N+j)
      ((hN i).trans (Nat.le_add_right _ _)) (F i) (S j i) (d j i) (hD j i)
  filter_upwards [hClock, ae_all_iff.mpr fun i => (F i).consistency_event] with ω hCl hCo
  have hV (j : ℕ) : ω ∈ compactVectorSurvival (Y j) (E.lower (N+j)) (E.upper (N+j))
      (scalarInteriorHorizon (N+j)) (fun _ => t) ↔ ∀ i, t < (F i).clock (N+j) ω := by
    change (∀ i, t < scalarInteriorExit (S j i).path (E.lower (N+j)) (E.upper (N+j))
      (scalarInteriorHorizon (N+j)) ω) ↔ _
    exact forall_congr' fun i => by rw [(hCl j i).1]
  have hY (j : ℕ) (hj : ∀ i, t < (F i).clock (N+j) ω) (r : ℝ≥0) (hr : r ≤ t) :
      Y j r ω = X r ω :=
    funext fun i => (hCl j i).2 r (hr.trans (hj i).le)
  have hColl (j : ℕ) (hj : ∀ i, t < (F i).clock (N+j) ω) :
      ω ∈ collisionEvent (Y j) t ↔ ω ∈ collisionEvent X t := by
    constructor
    · rintro ⟨r,hr,hc⟩
      exact ⟨r,hr,hY j hj r hr ▸ hc⟩
    · rintro ⟨r,hr,hc⟩
      exact ⟨r,hr,(hY j hj r hr).symm ▸ hc⟩
  have hAlive (j : ℕ) :
      ω ∈ V j ↔ ω ∉ collisionEvent X t ∧ ∀ i, t < (F i).clock (N+j) ω := by
    constructor
    · intro hj
      have hs := (hV j).mp hj.2
      exact ⟨(hColl j hs).not.mp hj.1, hs⟩
    · rintro ⟨hnc,hs⟩
      exact ⟨(hColl j hs).not.mpr hnc,(hV j).mpr hs⟩
  refine ⟨?_,?_,fun j hj => hY j ((hAlive j).mp hj).2 t le_rfl⟩
  · constructor
    · rintro ⟨hnc,ht⟩
      choose m hm using fun i => ((F i).clock_lt_lifetime_coverage ω t).mp (ht i)
      let j := Finset.univ.sup m
      exact ⟨j,(hAlive j).mpr ⟨hnc,fun i => (hm i).trans_le
        (hCo i (m i) (N+j) ((Finset.le_sup (f := m) (Finset.mem_univ i)).trans
          (Nat.le_add_left j N))).1⟩⟩
    · rintro ⟨j,hj⟩
      obtain ⟨hnc,hs⟩ := (hAlive j).mp hj
      exact ⟨hnc,fun i => ((F i).clock_lt_lifetime_coverage ω t).mpr ⟨N+j,hs i⟩⟩
  · intro j k hjk hj
    obtain ⟨hnc,hs⟩ := (hAlive j).mp hj
    exact (hAlive k).mpr ⟨hnc,fun i => (hs i).trans_le
      (hCo i (N+j) (N+k) (Nat.add_le_add_left hjk N)).1⟩

/-- Read out the strict chamber kernel in the ambient state space and set
its row to zero at starting points outside its strict carrier. -/
def strictChamberAmbientKernel {X : Type*} [MeasurableSpace X] {S : Set X}
    (hS : MeasurableSet S) (K : Kernel S S) : Kernel X X := by
  classical
  let F := K.map (Subtype.val : S → X)
  exact ⟨fun x => if h : x ∈ S then F ⟨x,h⟩ else 0,
    F.measurable.dite (g := fun _ => (0 : Measure X)) measurable_const hS⟩

theorem strictChamberAmbientKernel_apply {X : Type*} [MeasurableSpace X] {S : Set X}
    (hS : MeasurableSet S) (K : Kernel S S) (x : S) :
    strictChamberAmbientKernel hS K x.val = (K x).map Subtype.val := by
  simp only [strictChamberAmbientKernel,Kernel.coe_mk,dite_eq_left x.property,
    Kernel.map_apply _ measurable_subtype_coe]

theorem strictChamberAmbientKernel_apply_of_notMem {X : Type*} [MeasurableSpace X] {S : Set X}
    (hS : MeasurableSet S) (K : Kernel S S) (x : X) (hx : x ∉ S) :
    strictChamberAmbientKernel hS K x = 0 := by
  simp only [strictChamberAmbientKernel,Kernel.coe_mk,dite_eq_right hx]

set_option maxHeartbeats 1200000 in
/-- The actual independent-coordinate reference, killed at first collision
or an interior lifetime, has the Karlin–McGregor transition against every
original earlier-filtration event. -/
theorem lifetimeCollisionKilledLaw_earlier_event_actualKM
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
    {hBa₀ : StronglyAdapted ℱ₀ B₀}
    {hind₀ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
    (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
    (R : ScalarDiffusionRegularOn a b I) (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) [P.IsComplete]
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (x : interiorStrictChamber I (n+1))
    (F : ∀ i, ScalarInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i) a b
      (exhaustionAtStart E (startingStage E (⟨x.val i,x.property.2 i⟩ : I))
        (mem_startingStage E (⟨x.val i,x.property.2 i⟩ : I))))
    {s t : ℝ≥0} (hst : s < t) (U : Set Ω) (hU : MeasurableSet[ℱ s] U) :
    let X (r : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (F i).path r ω
    let ζ := fun i => (F i).lifetime
    let mS := (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
    lifetimeCollisionKilledLaw (P.restrict U) X ζ t =
      strictChamberAmbientKernel mS (actualFellerKMKernel F₀ R hNull₀ hc hk (t-s)) ∘ₘ
        lifetimeCollisionKilledLaw (P.restrict U) X ζ s := by
  classical
  intro X ζ mS
  let ξ (i : Fin (n+1)) : I := ⟨x.val i,x.property.2 i⟩
  let N := max (Finset.univ.sup (fun i : Fin (n+1) => startingStage E (ξ i))) (Nat.ceil t)
  have hN (i : Fin (n+1)) : startingStage E (ξ i) ≤ N :=
    (Finset.le_sup (f := fun i : Fin (n+1) => startingStage E (ξ i)) (Finset.mem_univ i)).trans
      (le_max_left _ _)
  have hV (j : ℕ) : t < scalarInteriorHorizon (N+j) := by
    have hn : t ≤ ((N+j : ℕ) : ℝ≥0) := (Nat.le_ceil t).trans
      (by exact_mod_cast (le_max_right _ _).trans (Nat.le_add_right N j))
    exact hn.trans_lt (lt_add_one _)
  let S (j : ℕ) := interiorStrictChamber (Ioo (E.lower (N+j)) (E.upper (N+j))) (n+1)
  have hS (j : ℕ) : S j ⊆ interiorStrictChamber I (n+1) :=
    fun _ hy => ⟨hy.1,fun i => E.inside _ ⟨(hy.2 i).1.le,(hy.2 i).2.le⟩⟩
  have hStage (j : ℕ) := E.outer_margin R.isOpen R.ordConnected (N+j)
  choose L R' hL hR hI using hStage
  have hChart (j : ℕ) := exists_regularCompact_strictReference hB ℱ hBa hind hPaths hVector hNull R
    (L j) (E.lower (N+j)) (E.upper (N+j)) (R' j) c (hL j)
    ((E.lower_initial _).trans (E.upper_initial _)) (hR j) hc (hI j)
    (scalarInteriorHorizon (N+j)) (scalarInteriorHorizon_pos _)
  choose J C K hC hKZero hKRow hKStep using hChart
  let xj (j : ℕ) : S j := ⟨x.val,x.property.1,fun i =>
    stage_inside ((hN i).trans (Nat.le_add_right N j)) (mem_startingStage E (ξ i))⟩
  let Y (j : ℕ) (r : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (J j (xj j) i).path r ω
  let V (r : ℝ≥0) (j : ℕ) := compactReferenceEvent (Y j)
    (E.lower (N+j)) (E.upper (N+j)) (scalarInteriorHorizon (N+j)) r
  let D (r : ℝ≥0) := (collisionEvent X r)ᶜ ∩ {ω | ∀ i, (r : WithTop ℝ≥0) < ζ i ω}
  have hEv (r : ℝ≥0) := compactReferenceEvents_exhaust_lifetime R x hN F
    (fun j i => J j (xj j) i) (fun j i => C j (xj j) i) (fun j i => hC j (xj j) i) r
  have hVm (r : ℝ≥0) (hr : r ≤ t) (j : ℕ) : MeasurableSet (V r j) :=
    measurableSet_compactReferenceEvent (Y j)
      (fun q => Measurable.of_eval fun i => (((J j (xj j) i).adapted q).mono (ℱ.le q)).measurable)
      (fun ω => continuous_pi fun i => (J j (xj j) i).continuous_path ω)
      (fun ω => (show Y j 0 ω = x.val from funext fun i => (J j (xj j) i).initial ω) ▸ x.property.1)
      _ _ (hr.trans_lt (hV j))
  have hDm (r : ℝ≥0) (hr : r ≤ t) : MeasurableSet (D r) := by
    have hD : D r =ᵐ[P] ⋃ j, V r j :=
      (hEv r).mono fun ω hω => propext (hω.1.trans mem_iUnion.symm)
    exact ((MeasurableSet.iUnion (hVm r hr)).nullMeasurableSet.congr hD.symm).measurable_of_complete
  let d := t-s
  have hd : 0 < d := tsub_pos_of_lt hst
  have hdV (j : ℕ) : d < scalarInteriorHorizon (N+j) := tsub_le_self.trans_lt (hV j)
  let κ (j : ℕ) := K j d
  let Klimit := strictChamberAmbientKernel mS (actualFellerKMKernel F₀ R hNull₀ hc hk d)
  have hMon : Monotone (fun j z => κ j z) := by
    intro j l hjl y
    by_cases hy : y ∈ S j
    · have hnl : N+j ≤ N+l := Nat.add_le_add_left hjl N
      have hyl : y ∈ S l := ⟨hy.1,fun i => stage_inside hnl (hy.2 i)⟩
      let yj : S j := ⟨y,hy⟩
      let yl : S l := ⟨y,hyl⟩
      change K j d y ≤ K l d y
      rw [show K j d y = _ from hKRow j yj d (hdV j),
        show K l d y = _ from hKRow l yl d (hdV l)]
      apply compactCollisionKilledLaw_mono_of_consistency P
      · exact Measurable.of_eval fun i => (((J j yj i).adapted d).mono (ℱ.le d)).measurable
      · exact Measurable.of_eval fun i => (((J l yl i).adapted d).mono (ℱ.le d)).measurable
      · exact ae_all_iff.mpr fun i =>
          ScalarStoppedPrefixSDE.nested_consistent_of_regular (hB i) ℱ (hBa i) (hind i) R
            (E.lower_antitone hnl) (hy.2 i).2 (hy.2 i).1 (E.upper_monotone hnl)
            (E.inside (N+l)) (scalarInteriorHorizon_pos _) (scalarInteriorHorizon_pos _)
            (scalarInteriorHorizon_monotone hnl) (J j yj i) (J l yl i)
            (C j yj i) (C l yl i) (hC j yj i) (hC l yl i)
    · change K j d y ≤ K l d y
      rw [hKZero j d y hy]
      exact Measure.zero_le _
  have hLim (y : Fin (n+1) → ℝ) (Aout : Set (Fin (n+1) → ℝ)) (hB' : MeasurableSet Aout) :
      Klimit y Aout = ⨆ j, κ j y Aout := by
    by_cases hy : y ∈ interiorStrictChamber I (n+1)
    · let y₀ : interiorStrictChamber I (n+1) := ⟨y,hy⟩
      let v (i : Fin (n+1)) : I := ⟨y i,hy.2 i⟩
      let M := Finset.univ.sup (fun i : Fin (n+1) => startingStage E (v i))
      have hM (i : Fin (n+1)) : startingStage E (v i) ≤ N+M :=
        (Finset.le_sup (f := fun i : Fin (n+1) => startingStage E (v i)) (Finset.mem_univ i)).trans
          (Nat.le_add_left M N)
      let yj (j : ℕ) : S (M+j) := ⟨y,hy.1,fun i =>
        stage_inside (by simpa only [Nat.add_assoc] using (hM i).trans (Nat.le_add_right (N+M) j))
          (mem_startingStage E (v i))⟩
      let F' (i : Fin (n+1)) :=
        (exists_regular_family_for_exhaustion (hB i) ℱ (hBa i) (hind i)
          (fun N _ => hNull N) R (exhaustionAtStart E (startingStage E (v i)) (mem_startingStage E (v i)))).some
      let J' (j : ℕ) (i : Fin (n+1)) : ScalarStoppedPrefixSDE P (B i) (hB i) ℱ (hBa i) (hind i)
          (fun z => Real.sqrt (2*a z)) b (E.lower (N+M+j)) (E.upper (N+M+j))
          (v i).val (scalarInteriorHorizon (N+M+j)) :=
        (Nat.add_assoc N M j).symm ▸ J (M+j) (yj j) i
      have hObs' (j : ℕ) (i : Fin (n+1)) :
          (J' j i).path = (J (M+j) (yj j) i).path ∧ (J' j i).noise = (J (M+j) (yj j) i).noise :=
        compactReference_cast_observations (v i).val i (Nat.add_assoc N M j).symm (J (M+j) (yj j) i)
      have hC' (j : ℕ) (i : Fin (n+1)) :
          ∀ᵐ ω ∂P, ∀ r, ‖(J' j i).noise r ω‖ ≤ (C (M+j) (yj j) i : ℝ) := by
        rw [(hObs' j i).2]
        exact hC (M+j) (yj j) i
      have hTail := lifetimeCollisionKilledLaw_eq_iSup_of_regular R v (N+M) hM F' J'
        (fun j i => C (M+j) (yj j) i) hC' d
      have hLimTail : Klimit y Aout = ⨆ j, κ (M+j) y Aout := by
        change strictChamberAmbientKernel mS (actualFellerKMKernel F₀ R hNull₀ hc hk d) y₀.val Aout = _
        rw [strictChamberAmbientKernel_apply, actualFellerKMKernel_map F₀ R hNull₀ hc hk hd,
          actualLifetimeRegularKMMeasure_eq_collisionKilled F₀ R hNull₀ hc hk hNull hPaths hVector
            v hy.1.monotone d hd _ F']
        rw [hTail.2 Aout hB']
        apply iSup_congr
        intro j
        rw [show κ (M+j) y = _ from hKRow (M+j) (yj j) d (hdV (M+j))]
        simp only [Nat.add_assoc, (hObs' _ _).1]
      rw [hLimTail]
      refine le_antisymm (iSup_le fun j => le_iSup (fun j => κ j y Aout) (M+j)) (iSup_le fun j => ?_)
      exact le_iSup_of_le j (hMon (Nat.le_add_left j M) y Aout)
    · simp only [Klimit,strictChamberAmbientKernel_apply_of_notMem _ _ _ hy]
      have hZero (j : ℕ) : κ j y Aout = 0 := by
        rw [show κ j y = 0 from hKZero j d y (fun h => hy (hS j h))]
        simp
      simp only [hZero,iSup_const]
      rfl
  have hXm (r : ℝ≥0) : Measurable (X r) :=
    Measurable.of_eval fun i => (((F i).path_adapted r).mono (ℱ.le r)).measurable
  have hU' := ℱ.le s U hU
  have hSet (r : ℝ≥0) :
      ∀ᵐ ω ∂P, (ω ∈ U ∩ D r ↔ ∃ j, ω ∈ U ∩ V r j) ∧
        Monotone (fun j => ω ∈ U ∩ V r j) := by
    filter_upwards [hEv r] with ω hω
    exact ⟨⟨fun ⟨hU,hD⟩ => let ⟨j,hj⟩ := hω.1.mp hD; ⟨j,hU,hj⟩,
      fun ⟨j,hU,hj⟩ => ⟨hU,hω.1.mpr ⟨j,hj⟩⟩⟩, fun j l hjl h => ⟨h.1,hω.2.1 hjl h.2⟩⟩
  have hStageMap (r : ℝ≥0) (hr : r ≤ t) (j : ℕ) :
      (P.restrict (U ∩ V r j)).map (X r) =
        compactCollisionKilledLaw (P.restrict U) (Y j)
          (E.lower (N+j)) (E.upper (N+j)) (scalarInteriorHorizon (N+j)) r id := by
    change (P.restrict (U ∩ V r j)).map (X r) =
      ((P.restrict U).restrict (V r j)).map (Y j r)
    rw [Measure.restrict_restrict' hU', inter_comm (V r j) U]
    apply Measure.map_congr
    apply (ae_restrict_iff' (hU'.inter (hVm r hr j))).mpr
    exact (hEv r).mono fun _ h hω => (h.2.2 j hω.2).symm
  have hRest (j : ℕ) :
      (P.restrict (U ∩ V t j)).map (X t) =
        κ j ∘ₘ (P.restrict (U ∩ V s j)).map (X s) := by
    rw [hStageMap t le_rfl j,hStageMap s hst.le j]
    exact hKStep j (xj j) s t hst.le (hV j) U hU
  change ((P.restrict U).restrict (D t)).map (X t) =
    Klimit ∘ₘ ((P.restrict U).restrict (D s)).map (X s)
  rw [Measure.restrict_restrict' hU',Measure.restrict_restrict' hU',
    inter_comm (D t) U,inter_comm (D s) U]
  exact map_restrict_eq_bind_of_killed_exhaustion P (X s) (X t) (hXm s) (hXm t)
    (fun j => U ∩ V s j) (fun j => U ∩ V t j) (U ∩ D s) (U ∩ D t)
    (fun j => hU'.inter (hVm s hst.le j)) (fun j => hU'.inter (hVm t le_rfl j))
    (hU'.inter (hDm s hst.le)) (hU'.inter (hDm t le_rfl)) (hSet s) (hSet t)
    (fun j z => κ j z) Klimit (fun j => (κ j).measurable) Klimit.measurable hMon hLim hRest

end InterlacingDiffusions.Stochastic.ScalarStartLaw
