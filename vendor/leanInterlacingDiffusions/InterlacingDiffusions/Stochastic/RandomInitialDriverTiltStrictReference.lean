module

public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltReferenceExhaustion
public import InterlacingDiffusions.Stochastic.DualInterlacingLifetime
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedGap
public import InterlacingDiffusions.Stochastic.RandomInitialLowerMarkov
public import InterlacingDiffusions.Stochastic.RandomInitialJointMarkov
public import InterlacingDiffusions.Kernel.NNRealKilledCarrierIdentification

/-! The finite-horizon strict upper reference is the actual independent
original-coefficient row killed at collision, then Doob weighted. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

set_option maxHeartbeats 1500000 in
/-- The exact terminal tilt of the supplied independent interior families
realizes the actual strict Karlin–McGregor Doob transition, with the
underlying collision and lifetime event exposed on the original basis. -/
theorem fellerKMDoob_strictReference_of_interiorFamilies
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
    {hBa₀ : StronglyAdapted ℱ₀ B₀}
    {hind₀ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
    (R : ScalarDiffusionRegularOn a b I) (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    {n : ℕ} (B : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (x : interiorStrictChamber I (n+1))
    (F : ∀ i, ScalarInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i) a b
        (exhaustionAtStart E (startingStage E (⟨x.val i,x.property.2 i⟩ : I))
          (mem_startingStage E (⟨x.val i,x.property.2 i⟩ : I))))
    (H : interiorStrictChamber I (n+1) → ℝ≥0∞) (hH : Measurable H)
    (hPos : ∀ y, 0 < H y ∧ H y < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEig : ∀ t y, ∫⁻ z, H z ∂actualFellerKMKernel F₀ R hNull₀ hc hk t y = η t * H y)
    (T : ℝ≥0) :
    let X := DualInterlacingClock.path F
    ∃ τ : Ω → WithTop ℝ≥0,
      IsStoppingTime ℱ τ ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω ↔
        ω ∉ collisionEvent X t ∧ ∀ i, (t : WithTop ℝ≥0) < (F i).lifetime ω) ∧
      let Q := nnrealKilledRandomInitialDoobMeasure P x X τ H η T
      let Z (t : ℝ≥0) (ω : Ω) := liveCarrierPath x X (min t T : ℝ≥0) ω
      ∃ (M : MarkovTransitionFamily (interiorStrictChamber I (n+1)))
        (hZ : ∀ t, StronglyMeasurable (Z t)),
        IsProbabilityMeasure Q ∧ Q.map (Z 0) = Measure.dirac x ∧
        (∀ s t, M.kernel s t = actualFellerKMDoobKernel F₀ R hNull₀ hc hk
          (min t T-min s T) (η (min t T-min s T)) H) ∧
        HasNaturalMarkovProperty Q Z hZ M ∧
        ∀ᵐ ω ∂Q, Continuous (fun t => (Z t ω).val) := by
  intro X
  let S := interiorStrictChamber I (n+1)
  let δ (j : ℕ) := RandomInitialWalls.gapParameter (fun _ : Unit => x.val) j ()
  have hδ (j : ℕ) : 0 < δ j := RandomInitialWalls.gapParameter_pos x.property.1 j
  have hδ₀ : Tendsto δ atTop (𝓝 0) := RandomInitialWalls.gapParameter_tendsto (fun _ : Unit => x.val) ()
  have hGap (j : ℕ) (i : Fin n) : 2*δ j ≤ x.val i.succ - x.val i.castSucc :=
    RandomInitialWalls.two_mul_gapParameter_le_gap x.property.1 j i
  let τ := DualInterlacingClock.lifetime F δ
  have hτ₀ := DualInterlacingClock.lifetime_isStoppingTime F δ
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ℱ.le t _ (hτ₀.measurableSet_gt t)
  have hAlive : ∀ᵐ ω ∂P, 0 < τ ω :=
    ae_of_all _ (DualInterlacingClock.lifetime_pos F δ (hδ 0) (hGap 0))
  have hEv := DualInterlacingClock.lt_lifetime_iff_no_collision F δ hδ hδ₀ hGap
  have hGood : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      X t ω ∈ S ∧ ContinuousAt (fun r => X r ω) t := by
    filter_upwards [hEv, DualInterlacingClock.path_eq_raw_on_common_prefix F,
      ae_all_iff.mpr (fun i => (F i).path_mem_before_lifetime),
      ae_all_iff.mpr (fun i => (F i).path_continuousAt_before_lifetime)] with ω hω hp hI hC t ht
    have hAlive := (hω t).mp ht
    obtain ⟨j,hj⟩ := (DualInterlacingClock.lt_lifetime_iff F δ ω t).mp ht
    have hPhys := hj.le.trans (DualInterlacingClock.stageClock_le_physical F (δ j) j ω)
    have hStrict : StrictMono (X t ω) := by
      rw [show X t ω = DualInterlacingClock.path F t ω from rfl,hp j t hPhys,
        ← DualInterlacingClock.walls_eq_raw F (δ j) j ω hj.le]
      exact DualInterlacingClock.walls_strictMono F (hδ j) (hGap j) j ω t
    exact ⟨⟨hStrict,fun i => hI i t (hAlive.2 i)⟩,
      continuousAt_pi.mpr fun i => hC i t (hAlive.2 i)⟩
  have hLive := hGood.mono fun _ hω t ht => (hω t ht).1
  have hCont := hGood.mono fun _ hω t ht => (hω t ht).2
  have hS : MeasurableSet S := (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  have hXa := DualInterlacingClock.path_adapted F
  have hXm (t : ℝ≥0) : Measurable (X t) := ((hXa t).mono (ℱ.le t)).measurable
  have hAdapt (t : ℝ≥0) : Measurable[ℱ t] (liveCarrierPath x X t) :=
    @liveCarrierPath_measurable_at Ω _ (ℱ t) _ S hS x X t (hXa t).measurable
  let K := actualFellerKMKernel F₀ R hNull₀ hc hk (n := n+1)
  let (t : ℝ≥0) : IsFiniteKernel (K t) := actualFellerKMKernel_isFinite F₀ R hNull₀ hc hk t
  have hStartObs : liveCarrierPath x X 0 = fun _ => x := by
    funext ω
    apply Subtype.ext
    have he : X 0 ω = x.val := DualInterlacingClock.path_initial F ω
    rw [liveCarrierPath_coe_of_mem x X 0 ω (by
      simpa only [Real.toNNReal_zero,he] using x.property),Real.toNNReal_zero,he]
  have hCaught (U : Set Ω) (r : ℝ≥0) :
      (nnrealKilledCarrierMeasure (P.restrict U) x X τ r).map Subtype.val =
        lifetimeCollisionKilledLaw (P.restrict U) X (fun i => (F i).lifetime) r := by
    rw [nnrealKilledCarrierMeasure_map_subtypeVal hS x X τ hXm hτ (ae_restrict_of_ae hLive)]
    simp only [Real.toNNReal_coe, lifetimeCollisionKilledLaw]
    have hEvents : {ω | (r : WithTop ℝ≥0) < τ ω} =ᵐ[P.restrict U]
        (collisionEvent X r)ᶜ ∩ {ω | ∀ i, (r : WithTop ℝ≥0) < (F i).lifetime ω} :=
      (ae_restrict_of_ae hEv).mono fun ω h => propext (h r)
    rw [Measure.restrict_congr_set hEvents]
  have hKilled (s t : ℝ≥0) (hst : s < t) (U : Set Ω) (hU : MeasurableSet[ℱ s] U) :
      nnrealKilledCarrierMeasure (P.restrict U) x X τ t =
        (nnrealKilledCarrierMeasure (P.restrict U) x X τ s).bind (K (t-s)) := by
    apply (MeasurableEmbedding.subtype_coe hS).map_injective
    rw [hCaught U t, Measure.map_comp _ _ measurable_subtype_coe]
    have hA := lifetimeCollisionKilledLaw_earlier_event_actualKM F₀ R hNull₀ hc hk hNull hPaths hVector
      x F hst U hU
    change lifetimeCollisionKilledLaw (P.restrict U) X (fun i => (F i).lifetime) t =
      strictChamberAmbientKernel hS (K (t-s)) ∘ₘ
        lifetimeCollisionKilledLaw (P.restrict U) X (fun i => (F i).lifetime) s at hA
    rw [← hCaught U s] at hA
    rw [Measure.bind_map measurable_subtype_coe.aemeasurable (Kernel.aemeasurable _)] at hA
    rw [hA]
    apply Measure.bind_congr_right
    exact ae_of_all _ fun y => (strictChamberAmbientKernel_apply hS (K (t-s)) y).trans
      (Kernel.map_apply _ measurable_subtype_coe _).symm
  have hv := nnrealKilledRandomInitialDoobMeasure_joint_natural_markov P x X τ ℱ hτ hAdapt K
    (actualFellerKMKernel_zero F₀ R hNull₀ hc hk) (actualFellerKMKernel_add F₀ R hNull₀ hc hk)
    H hH hPos η hη₀ hη hηAdd hEig hKilled hAlive T
  obtain ⟨hq,hStart,M,hZ,hK,hMark⟩ := hv
  let Q := nnrealKilledRandomInitialDoobMeasure P x X τ H η T
  let Z (t : ℝ≥0) (ω : Ω) := liveCarrierPath x X (min t T : ℝ≥0) ω
  refine ⟨τ,hτ₀,hEv,M,hZ,hq,?_,hK,hMark,?_⟩
  · rw [show Q.map (Z 0) = P.map (liveCarrierPath x X 0) from hStart]
    simp only [hStartObs,Measure.map_const,measure_univ,one_smul]
  · exact (ae_nnrealKilledRandomInitialDoobMeasure_continuous_stopped_carrier P x X τ H η T
      (hτ T) hCont hLive).mono fun _ hω => continuous_subtype_val.comp hω

set_option maxHeartbeats 1500000 in
/-- The actual strict upper Karlin–McGregor Doob kernel has a continuous
strict-chamber reference on every finite horizon, on the original
independent-coordinate Brownian basis. -/
theorem exists_fellerKMDoob_strictReference
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
    {hBa₀ : StronglyAdapted ℱ₀ B₀}
    {hind₀ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
    (R : ScalarDiffusionRegularOn a b I) (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    {n : ℕ} (B : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (x : interiorStrictChamber I (n+1))
    (H : interiorStrictChamber I (n+1) → ℝ≥0∞) (hH : Measurable H)
    (hPos : ∀ y, 0 < H y ∧ H y < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEig : ∀ t y, ∫⁻ z, H z ∂actualFellerKMKernel F₀ R hNull₀ hc hk t y = η t * H y)
    (T : ℝ≥0) :
    ∃ (Q : Measure Ω) (Z : ℝ≥0 → Ω → interiorStrictChamber I (n+1))
      (M : MarkovTransitionFamily (interiorStrictChamber I (n+1)))
      (hZ : ∀ t, StronglyMeasurable (Z t)),
      IsProbabilityMeasure Q ∧ Q.map (Z 0) = Measure.dirac x ∧
      (∀ s t, M.kernel s t = actualFellerKMDoobKernel F₀ R hNull₀ hc hk
        (min t T-min s T) (η (min t T-min s T)) H) ∧
      HasNaturalMarkovProperty Q Z hZ M ∧
      ∀ᵐ ω ∂Q, Continuous (fun t => (Z t ω).val) := by
  let xi (i : Fin (n+1)) : I := ⟨x.val i,x.property.2 i⟩
  let F (i : Fin (n+1)) :=
    (exists_regular_family_for_exhaustion (hB i) ℱ (hBa i) (hind i)
      (fun N _ => hNull N) R (exhaustionAtStart E (startingStage E (xi i)) (mem_startingStage E (xi i)))).some
  obtain ⟨τ,_,_,M,hZ,hQ,hStart,hK,hMark,hCont⟩ := fellerKMDoob_strictReference_of_interiorFamilies
    F₀ R hNull₀ hc hk P B hB ℱ hBa hind hNull hPaths hVector x F H hH hPos η hη₀ hη hηAdd hEig T
  exact ⟨_,_,M,hZ,hQ,hStart,hK,hMark,hCont⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
