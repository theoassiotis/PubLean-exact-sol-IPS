module

public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltStrictReference
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobHorizon
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPathMixture
public import InterlacingDiffusions.Kernel.MarkovInitialMixture

/-! The genuine continuous deterministic-start position kernel of the
interior-lifetime Karlin–McGregor Doob row. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon

section ActualLifetime

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I) (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) {N : ℕ}

local notation "J" => interiorStrictChamber I (N+1)
local notation "K" => actualFellerKMKernel F₀ R hNull₀ hc hk (n := N+1)

/-- The all-time continuous law of the actual collision and lifetime
killed row after the indicated Doob transform. The law begins at the
given strict start and remains in the physical interior chamber. -/
theorem exists_actualLifetimeDoob_positionLaw
    (x : J) (H : J → ℝ≥0∞) (hH : Measurable H) (hPos : ∀ y, 0 < H y ∧ H y < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEig : ∀ t y, ∫⁻ z, H z ∂K t y = η t * H y) :
    ∃ (ν : Measure C(ℝ≥0,Fin (N+1) → ℝ)), IsProbabilityMeasure ν ∧
      (∀ᵐ p ∂ν, ∀ t, p t ∈ J) ∧
      ∃ M : MarkovTransitionFamily J,
        (∀ s t, M.kernel s t = actualFellerKMDoobKernel F₀ R hNull₀ hc hk (t-s) (η (t-s)) H) ∧
        HasMarkovFiniteDimensionalLaws ν (fun t p => observationIn x id (p t)) (Measure.dirac x) M := by
  let n := N+1
  let Ω := ConstructedBrownianDriverSpace (Fin n)
  let P := constructedBrownianDriverMeasure (Fin n)
  let B := constructedBrownianDriver (Fin n)
  let ℱ := constructedBrownianDriverFiltration (Fin n)
  let : IsProbabilityMeasure P := constructedBrownianDriverMeasure_probability _
  let : P.IsComplete := constructedBrownianDriverMeasure_complete _
  obtain ⟨hB,hBa,hInd,_,_,hNull⟩ := constructedBrownianDrivers_contract (Fin n)
  have hPaths := constructedBrownianDrivers_iIndepFun_paths (Fin n)
  have hVector := constructedBrownianDrivers_vector_increment_indep (Fin n)
  let A (i : Fin n) := exhaustionAtStart E (startingStage E (⟨x.val i,x.property.2 i⟩ : I))
    (mem_startingStage E (⟨x.val i,x.property.2 i⟩ : I))
  let F (i : Fin n) := (exists_regular_family_for_exhaustion (hB i) ℱ (hBa i) (hInd i)
    (fun _ _ hP => hNull _ hP) R (A i)).some
  let X := DualInterlacingClock.path F
  let δ (j : ℕ) := RandomInitialWalls.gapParameter (fun _ : Unit => x.val) j ()
  have hδ (j : ℕ) : 0 < δ j := RandomInitialWalls.gapParameter_pos x.property.1 j
  have hδ₀ : Tendsto δ atTop (𝓝 0) := RandomInitialWalls.gapParameter_tendsto (fun _ : Unit => x.val) ()
  have hGap (j : ℕ) (i : Fin N) : 2*δ j ≤ x.val i.succ - x.val i.castSucc :=
    RandomInitialWalls.two_mul_gapParameter_le_gap x.property.1 j i
  let τ := DualInterlacingClock.lifetime F δ
  have hτ : IsStoppingTime ℱ τ := DualInterlacingClock.lifetime_isStoppingTime F δ
  have hEv := DualInterlacingClock.lt_lifetime_iff_no_collision F δ hδ hδ₀ hGap
  have hAlive : ∀ᵐ ω ∂P, 0 < τ ω :=
    ae_of_all _ (DualInterlacingClock.lifetime_pos F δ (hδ 0) (hGap 0))
  have hGood : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      X t ω ∈ J ∧ ContinuousAt (fun r => X r ω) t := by
    filter_upwards [hEv,DualInterlacingClock.path_eq_raw_on_common_prefix F,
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
  have hS : IsOpen J := isOpen_interiorStrictChamber R.isOpen n
  have hXa := DualInterlacingClock.path_adapted F
  have hXm (t : ℝ≥0) : Measurable (X t) := ((hXa t).mono (ℱ.le t)).measurable
  have hT (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ℱ.le t _ (hτ.measurableSet_gt t)
  let (t : ℝ≥0) : IsFiniteKernel (K t) := actualFellerKMKernel_isFinite F₀ R hNull₀ hc hk t
  have hCaught (U : Set Ω) (r : ℝ≥0) :
      (nnrealKilledCarrierMeasure (P.restrict U) x X τ r).map Subtype.val =
        lifetimeCollisionKilledLaw (P.restrict U) X (fun i => (F i).lifetime) r := by
    rw [nnrealKilledCarrierMeasure_map_subtypeVal hS.measurableSet x X τ hXm hT (ae_restrict_of_ae hLive)]
    simp only [Real.toNNReal_coe, lifetimeCollisionKilledLaw]
    have he : {ω | (r : WithTop ℝ≥0) < τ ω} =ᵐ[P.restrict U]
        (collisionEvent X r)ᶜ ∩ {ω | ∀ i, (r : WithTop ℝ≥0) < (F i).lifetime ω} :=
      (ae_restrict_of_ae hEv).mono fun ω h => propext (h r)
    rw [Measure.restrict_congr_set he]
  have hKilled (s t : ℝ≥0) (hst : s < t) (U : Set Ω) (hU : MeasurableSet[ℱ s] U) :
      nnrealKilledCarrierMeasure (P.restrict U) x X τ t =
        (nnrealKilledCarrierMeasure (P.restrict U) x X τ s).bind (K (t-s)) := by
    apply (MeasurableEmbedding.subtype_coe hS.measurableSet).map_injective
    rw [hCaught U t,Measure.map_comp _ _ measurable_subtype_coe]
    have hA := lifetimeCollisionKilledLaw_earlier_event_actualKM F₀ R hNull₀ hc hk
      hNull hPaths hVector x F hst U hU
    change lifetimeCollisionKilledLaw (P.restrict U) X (fun i => (F i).lifetime) t =
      strictChamberAmbientKernel hS.measurableSet (K (t-s)) ∘ₘ
        lifetimeCollisionKilledLaw (P.restrict U) X (fun i => (F i).lifetime) s at hA
    rw [← hCaught U s,Measure.bind_map measurable_subtype_coe.aemeasurable (Kernel.aemeasurable _)] at hA
    rw [hA]
    apply Measure.bind_congr_right
    exact ae_of_all _ fun y => (strictChamberAmbientKernel_apply hS.measurableSet (K (t-s)) y).trans
      (Kernel.map_apply _ measurable_subtype_coe _).symm
  obtain ⟨ν,_,hν,_,_,_,hRead,hInit,M,hM,hK,hNat⟩ :=
    exists_continuousPositionLaw_of_killedDoob hS.isLocallyClosed x P ℱ X τ hτ
      (fun A _ hA => hNull A hA) hXa hCont hLive hAlive K
      (actualFellerKMKernel_zero F₀ R hNull₀ hc hk)
      (actualFellerKMKernel_add F₀ R hNull₀ hc hk)
      H hH hPos η hη₀ hη hηAdd hEig hKilled
  let : IsProbabilityMeasure ν := hν
  let J₀ (t : ℝ≥0) (p : C(ℝ≥0,Fin n → ℝ)) := observationIn x id (p t)
  have hFDD := markovFDD_of_natural_markov ν J₀ hM M hNat
  have hStart : liveCarrierPath x X 0 = fun _ => x := by
    funext ω
    apply Subtype.ext
    have he : X 0 ω = x.val := DualInterlacingClock.path_initial F ω
    rw [liveCarrierPath_coe_of_mem x X 0 ω (by simpa only [Real.toNNReal_zero,he] using x.property),
      Real.toNNReal_zero,he]
  rw [show ν.map (J₀ 0) = P.map (liveCarrierPath x X 0) from hInit,
    hStart,Measure.map_const,measure_univ,one_smul] at hFDD
  refine ⟨ν,hν,hRead.mono (fun p hp t => (hp t) ▸ (J₀ t p).property),M,?_,hFDD⟩
  exact hK

/-- These genuine all-time position laws form one Borel path kernel across
all deterministic strict starts. It applies equally when the input scalar
generator is the physical Siegmund dual. -/
theorem exists_actualLifetimeDoob_positionKernel
    (z₀ : J) (H : J → ℝ≥0∞) (hH : Measurable H) (hPos : ∀ y, 0 < H y ∧ H y < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEig : ∀ t y, ∫⁻ z, H z ∂K t y = η t * H y) :
    ∃ (κ : Kernel J C(ℝ≥0,Fin (N+1) → ℝ)), IsMarkovKernel κ ∧
      ∃ M : MarkovTransitionFamily J,
        (∀ s t, M.kernel s t = actualFellerKMDoobKernel F₀ R hNull₀ hc hk (t-s) (η (t-s)) H) ∧
        ∀ x : J, (∀ᵐ p ∂κ x, ∀ t, p t ∈ J) ∧
          HasMarkovFiniteDimensionalLaws (κ x) (fun t p => observationIn z₀ id (p t)) (Measure.dirac x) M := by
  choose ν hν hLive M hM hFDD using fun x : J =>
    exists_actualLifetimeDoob_positionLaw F₀ R hNull₀ hc hk x H hH hPos η hη₀ hη hηAdd hEig
  let (x : J) : IsProbabilityMeasure (ν x) := hν x
  let U := M z₀
  have he (L L' : MarkovTransitionFamily J) (h : ∀ s t, L.kernel s t = L'.kernel s t) : L = L' := by
    cases L with | mk K₁ _ _ _ =>
    cases L' with | mk K₂ _ _ _ =>
    have hK : K₁ = K₂ := funext fun s => funext fun t => h s t
    cases hK
    rfl
  have hF (x : J) : HasMarkovFiniteDimensionalLaws (ν x) (fun t p => observationIn z₀ id (p t))
      (Measure.dirac x) U := by
    have hEq : M x = U := he _ _ fun s t => (hM x s t).trans (hM z₀ s t).symm
    have hObs (t : ℝ≥0) : (fun p : C(ℝ≥0,Fin (N+1) → ℝ) => observationIn x id (p t)) =ᵐ[ν x]
        fun p => observationIn z₀ id (p t) :=
      (hLive x).mono fun p hp => Subtype.ext
        ((observationIn_coe_of_mem x id _ (hp t)).trans (observationIn_coe_of_mem z₀ id _ (hp t)).symm)
    have hX := hFDD x
    rw [hEq] at hX
    exact hX.congr_observations hObs
  let hJ := (isOpen_interiorStrictChamber R.isOpen (N+1)).measurableSet
  let κ : Kernel J C(ℝ≥0,Fin (N+1) → ℝ) :=
    ⟨ν,measurable_continuousPathLaw_of_markov hJ z₀ ν id measurable_id U hLive hF⟩
  have hκ : IsMarkovKernel κ := ⟨hν⟩
  exact ⟨κ,hκ,U,hM z₀,fun x => ⟨hLive x,hF x⟩⟩

end ActualLifetime

end InterlacingDiffusions.Stochastic.ScalarStartLaw
