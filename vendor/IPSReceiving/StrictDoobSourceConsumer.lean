import ActualScalarDynamicsConsumer
import ScalarFellerConsumer
import VandermondeStoppedTiltConsumer
import InterlacingDiffusions.Stochastic.CompleteFiltrationContinuousVersion
import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeDoobPositionKernel

/-! The original Brownian row underlying the strict-start Vandermonde
law. Retaining the original drivers and the horizon readouts links the
stopped tests to the same continuous Karlin–McGregor Doob law. -/

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open LaguerreGeneral.Internal MatrixBougerol.ContinuousLocalItoLocality
open InterlacingDiffusions.Stochastic.ScalarWeakLaw
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

namespace ExactSolIPS

private abbrev DriverSpace (n : ℕ) := ConstructedBrownianDriverSpace (Fin n)
private abbrev driverLaw (n : ℕ) := constructedBrownianDriverMeasure (Fin n)
private abbrev driverFiltration (n : ℕ) := constructedBrownianDriverFiltration (Fin n)
private abbrev driver (n : ℕ) := constructedBrownianDriver (Fin n)
private abbrev driverContract (n : ℕ) := constructedBrownianDrivers_contract (Fin n)

private local instance (n : ℕ) : IsProbabilityMeasure (driverLaw n) :=
  constructedBrownianDriverMeasure_probability _

/-- All data used by the stopped test are on the original independent
Brownian basis. The ambient row has an everywhere continuous version,
with its original collision time unchanged. -/
structure StrictVandermondeBrownianRow {I : Interval} {n : ℕ}
    (D : Coefficients) (x : interiorStrictChamber I.carrier n) where
  path : ℝ≥0 → DriverSpace n → Fin n → ℝ
  progressive : IsStronglyProgressive (driverFiltration n) path
  continuous : ∀ ω, Continuous (fun t => path t ω)
  initial : ∀ᵐ ω ∂driverLaw n, path 0 ω = x.val
  death : DriverSpace n → WithTop ℝ≥0
  death_stopping : IsStoppingTime (driverFiltration n) death
  death_collision : ∀ᵐ ω ∂driverLaw n, ∀ t : ℝ≥0,
    (t : WithTop ℝ≥0) < death ω ↔ ω ∉ collisionEvent path t
  live : ∀ᵐ ω ∂driverLaw n, ∀ t : ℝ≥0,
    (t : WithTop ℝ≥0) < death ω → path t ω ∈ interiorStrictChamber I.carrier n
  original_equation : ∀ i T,
    (fun ω => path T ω i - path 0 ω i -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), D.b (path r.toNNReal ω i)) =ᵐ[driverLaw n]
    continuousLocalIto ((driverContract n).1 i) (driverFiltration n)
      ((driverContract n).2.1 i) ((driverContract n).2.2.1 i)
      (fun t ω => independentRowNoise D path t ω i)
      (independentRowNoise_adapted D path progressive.stronglyAdapted i)
      (independentRowNoise_continuous D path (ae_of_all _ continuous) i) T
  likelihood_martingale : Martingale (vandermondeLikelihood (C := D) x path death)
    (driverFiltration n) (driverLaw n)

namespace StrictVandermondeBrownianRow

variable {I : Interval} {D : Coefficients} {n : ℕ} {x : interiorStrictChamber I.carrier n}

/-- The actual finite-horizon tilt of the original Brownian coordinates. -/
def tilt (A : StrictVandermondeBrownianRow D x) (T : ℝ≥0) : Measure (DriverSpace n) :=
  (driverLaw n).withDensity (fun ω => ENNReal.ofReal (vandermondeLikelihood (C := D) x A.path A.death T ω))

/-- The continuous everywhere version defines a measurable ambient path. -/
def continuousPath (A : StrictVandermondeBrownianRow D x) (ω : DriverSpace n) :
    C(ℝ≥0,Fin n → ℝ) := ⟨fun t => A.path t ω,A.continuous ω⟩

end StrictVandermondeBrownianRow

/-- The path law retains the finite-horizon readouts from the same independent
coordinate construction. The density in each readout is exactly the
terminal Vandermonde likelihood of that construction. -/
theorem exists_actualVandermonde_row_readouts
    {Ω₀ : Type} [mΩ₀ : MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ μ₀} {F₀ : Filtration ℝ≥0 mΩ₀}
    {hBa₀ : StronglyAdapted F₀ B₀}
    {hind₀ : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (F₀ s) μ₀}
    {I : Interval} {C : Coefficients} {L : ℕ} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}
    (hStanding : Standing I C L) (j : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (j.val+1)).a
      (C.atLevel L (j.val+1)).b E hB₀ F₀ hBa₀ hind₀)
    (hNull₀ : ∀ U : Set Ω₀, μ₀ U = 0 → MeasurableSet[F₀ 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) {N : ℕ}
    (x : interiorStrictChamber I.carrier (N+1)) :
    let D := C.atLevel L (j.val+1)
    let R := scalarRegularOfPositive I D hStanding.1
    let J := interiorStrictChamber I.carrier (N+1)
    ∃ (A : StrictVandermondeBrownianRow D x) (ν : Measure C(ℝ≥0,Fin (N+1) → ℝ)),
      IsProbabilityMeasure ν ∧ (∀ᵐ p ∂ν, ∀ t, p t ∈ J) ∧
      (∀ m : ℕ, IsProbabilityMeasure (A.tilt m) ∧
        ν.map (restrict m) = (A.tilt m).map (restrict m ∘ A.continuousPath)) ∧
      ∃ M : MarkovTransitionFamily J,
        (∀ s t, M.kernel s t =
          actualFellerKMDoobKernel H R hNull₀ hc hk (t-s)
            (fellerDoobEigenvalue (vandermondeEigenvalue D (N+1)) (t-s))
            (fun y => ENNReal.ofReal (vandermonde y.val))) ∧
        HasMarkovFiniteDimensionalLaws ν (fun t p => observationIn x id (p t)) (Measure.dirac x) M := by
  intro D R J
  let n := N+1
  let P := driverLaw n
  let B := driver n
  let F := driverFiltration n
  let hB := (driverContract n).1
  let hBa := (driverContract n).2.1
  let hInd := (driverContract n).2.2.1
  let hNull := (driverContract n).2.2.2.2.2
  let : P.IsComplete := constructedBrownianDriverMeasure_complete _
  have hPaths := constructedBrownianDrivers_iIndepFun_paths (Fin n)
  have hVector := constructedBrownianDrivers_vector_increment_indep (Fin n)
  let E' (i : Fin n) := exhaustionAtStart E (startingStage E (⟨x.val i,x.property.2 i⟩ : I.carrier))
    (mem_startingStage E (⟨x.val i,x.property.2 i⟩ : I.carrier))
  let G (i : Fin n) := (exists_regular_family_for_exhaustion (hB i) F (hBa i) (hInd i)
    (fun _ _ hP => hNull _ hP) R (E' i)).some
  let X := DualInterlacingClock.path G
  let δ (m : ℕ) := RandomInitialWalls.gapParameter (fun _ : Unit => x.val) m ()
  have hδ (m : ℕ) : 0 < δ m := RandomInitialWalls.gapParameter_pos x.property.1 m
  have hδ₀ : Tendsto δ atTop (𝓝 0) := RandomInitialWalls.gapParameter_tendsto (fun _ : Unit => x.val) ()
  have hGap (m : ℕ) (i : Fin N) : 2*δ m ≤ x.val i.succ - x.val i.castSucc :=
    RandomInitialWalls.two_mul_gapParameter_le_gap x.property.1 m i
  let τ := DualInterlacingClock.lifetime G δ
  have hτ : IsStoppingTime F τ := DualInterlacingClock.lifetime_isStoppingTime G δ
  have hEv := DualInterlacingClock.lt_lifetime_iff_no_collision G δ hδ hδ₀ hGap
  have hAlive : ∀ᵐ ω ∂P, 0 < τ ω :=
    ae_of_all _ (DualInterlacingClock.lifetime_pos G δ (hδ 0) (hGap 0))
  have hInfinite (i : Fin n) : ∀ᵐ ω ∂P, (G i).lifetime ω = ⊤ :=
    levelLifetime_eq_top_of_standing hStanding j (G i)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := by
    filter_upwards [ae_all_iff.mpr hInfinite,
      ae_all_iff.mpr (fun i => (G i).path_continuousAt_before_lifetime)] with ω hInf hC
    exact continuous_iff_continuousAt.mpr fun t => continuousAt_pi.mpr fun i =>
      hC i t (hInf i ▸ WithTop.coe_lt_top t)
  have hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → X t ω ∈ J := by
    filter_upwards [hEv,DualInterlacingClock.path_eq_raw_on_common_prefix G,
      ae_all_iff.mpr (fun i => (G i).path_mem_before_lifetime)] with ω hω hp hI t ht
    have hPhys := ((hω t).mp ht).2
    obtain ⟨m,hm⟩ := (DualInterlacingClock.lt_lifetime_iff G δ ω t).mp ht
    have hStrict : StrictMono (X t ω) := by
      rw [show X t ω = DualInterlacingClock.path G t ω from rfl,
        hp m t (hm.le.trans (DualInterlacingClock.stageClock_le_physical G (δ m) m ω)),
        ← DualInterlacingClock.walls_eq_raw G (δ m) m ω hm.le]
      exact DualInterlacingClock.walls_strictMono G (hδ m) (hGap m) m ω t
    exact ⟨hStrict,fun i => hI i t (hPhys i)⟩
  have hS : IsOpen J := isOpen_interiorStrictChamber I.isOpen_carrier n
  have hXa := DualInterlacingClock.path_adapted G
  have hXm (t : ℝ≥0) : Measurable (X t) := ((hXa t).mono (F.le t)).measurable
  have hT (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    F.le t _ (hτ.measurableSet_gt t)
  let K := actualFellerKMKernel H R hNull₀ hc hk (n := n)
  let (t : ℝ≥0) : IsFiniteKernel (K t) := actualFellerKMKernel_isFinite H R hNull₀ hc hk t
  have hCaught (U : Set (DriverSpace n)) (r : ℝ≥0) :
      (nnrealKilledCarrierMeasure (P.restrict U) x X τ r).map Subtype.val =
        lifetimeCollisionKilledLaw (P.restrict U) X (fun i => (G i).lifetime) r := by
    rw [nnrealKilledCarrierMeasure_map_subtypeVal hS.measurableSet x X τ hXm hT (ae_restrict_of_ae hLive)]
    simp only [Real.toNNReal_coe, lifetimeCollisionKilledLaw]
    have he : {ω | (r : WithTop ℝ≥0) < τ ω} =ᵐ[P.restrict U]
        (collisionEvent X r)ᶜ ∩ {ω | ∀ i, (r : WithTop ℝ≥0) < (G i).lifetime ω} :=
      (ae_restrict_of_ae hEv).mono fun ω h => propext (h r)
    rw [Measure.restrict_congr_set he]
  have hKilled (s t : ℝ≥0) (hst : s < t) (U : Set (DriverSpace n)) (hU : MeasurableSet[F s] U) :
      nnrealKilledCarrierMeasure (P.restrict U) x X τ t =
        (nnrealKilledCarrierMeasure (P.restrict U) x X τ s).bind (K (t-s)) := by
    apply (MeasurableEmbedding.subtype_coe hS.measurableSet).map_injective
    rw [hCaught U t,Measure.map_comp _ _ measurable_subtype_coe]
    have hA := lifetimeCollisionKilledLaw_earlier_event_actualKM H R hNull₀ hc hk
      hNull hPaths hVector x G hst U hU
    change lifetimeCollisionKilledLaw (P.restrict U) X (fun i => (G i).lifetime) t =
      strictChamberAmbientKernel hS.measurableSet (K (t-s)) ∘ₘ
        lifetimeCollisionKilledLaw (P.restrict U) X (fun i => (G i).lifetime) s at hA
    rw [← hCaught U s,Measure.bind_map measurable_subtype_coe.aemeasurable (Kernel.aemeasurable _)] at hA
    rw [hA]
    apply Measure.bind_congr_right
    exact ae_of_all _ fun y => (strictChamberAmbientKernel_apply hS.measurableSet (K (t-s)) y).trans
      (Kernel.map_apply _ measurable_subtype_coe _).symm
  have hX0 : ∀ ω, X 0 ω = x.val := DualInterlacingClock.path_initial G
  let V (y : J) := ENNReal.ofReal (vandermonde y.val)
  let η := fellerDoobEigenvalue (vandermondeEigenvalue D n)
  have hV : Measurable V := (CanonicalCommonEntrance.measurable_vandermonde_typed I n).ennreal_ofReal
  have hVpos (y : J) : 0 < V y ∧ V y < ⊤ :=
    ⟨ENNReal.ofReal_pos.mpr (vandermonde_pos_of_strictMono y.property.1), ENNReal.ofReal_lt_top⟩
  have hEig : ∀ d y, ∫⁻ z, V z ∂K d y = η d * V y :=
    CanonicalCommonEntrance.actualVandermonde_eigenfunction hStanding j H hNull₀ hc hk
  have hAdapt (t : ℝ≥0) : Measurable[F t] (liveCarrierPath x X t) :=
    @liveCarrierPath_measurable_at _ _ (F t) _ J hS.measurableSet x X t (hXa t).measurable
  obtain ⟨hW,hW₀,hTilt⟩ := vandermondeLikelihood_martingale (C := D) x X τ hτ hAdapt K hEig hKilled hAlive
  let Q (m : ℕ) := nnrealKilledRandomInitialDoobMeasure P x X τ V η (m : ℝ≥0)
  have hCont : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → ContinuousAt (fun r => X r ω) t :=
    hXc.mono fun _ hω _ _ => hω.continuousAt
  obtain ⟨ν,Gν,hν,hGν,hRead,hLaw,hIn,hInit,M,hM,hK,hNat⟩ :=
    exists_continuousPositionLaw_of_killedDoob hS.isLocallyClosed x P F X τ hτ
      (fun A _ hA => hNull A hA) hXa hCont hLive hAlive K
      (actualFellerKMKernel_zero H R hNull₀ hc hk)
      (actualFellerKMKernel_add H R hNull₀ hc hk)
      V hV hVpos η (fellerDoobEigenvalue_zero _) (fellerDoobEigenvalue_pos_finite _)
      (fellerDoobEigenvalue_add _) hEig hKilled
  obtain ⟨Y,hYa,hYc,hYX⟩ :=
    exists_everywhereContinuous_adapted_version (fun A _ hA => hNull A hA) hXa hXc x.val
  let hYp := hYa.isStronglyProgressive_of_continuous hYc
  have hYe (i : Fin n) (T : ℝ≥0) :
      (fun ω => Y T ω i - Y 0 ω i -
        ∫ r in Ioc (0 : ℝ) (T : ℝ), D.b (Y r.toNNReal ω i)) =ᵐ[P]
      continuousLocalIto (hB i) F (hBa i) (hInd i) (fun t ω => independentRowNoise D Y t ω i)
        (independentRowNoise_adapted D Y hYp.stronglyAdapted i)
        (independentRowNoise_continuous D Y (ae_of_all _ hYc) i) T := by
    let QX := scalarFamilyNoise (G i)
    let QY (t : ℝ≥0) (ω : DriverSpace n) := independentRowNoise D Y t ω i
    have hLoc := continuousLocalIto_prefix_locality (hB i) F (hBa i) (hInd i) QX QY
      (scalarFamilyNoise_adapted (G i)) (independentRowNoise_adapted D Y hYp.stronglyAdapted i)
      (scalarFamilyNoise_continuous (G i) (hInfinite i))
      (independentRowNoise_continuous D Y (ae_of_all _ hYc) i)
    filter_upwards [hYX,hLoc,scalarFamily_global_canonical_equation (G i) (hInfinite i)] with ω hy hl he
    have hN : ∀ s ≤ T, QX s ω = QY s ω := by
      intro s _
      rw [show QY s ω = Real.sqrt (2*D.a (Y s ω i)) by rfl,hy s]
      rfl
    have hE := he T
    rw [intervalIntegral.integral_of_le T.coe_nonneg] at hE
    have hr : (∫ r in Ioc (0 : ℝ) (T : ℝ), D.b (Y r.toNNReal ω i)) =
        ∫ r in Ioc (0 : ℝ) (T : ℝ), D.b (X r.toNNReal ω i)  := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      exact congrArg (fun z => D.b (z i)) (hy r.toNNReal)
    have hy' (t : ℝ≥0) : Y t ω = X t ω := hy t
    rw [hy' T, hy' 0,hr,← hl T hN T le_rfl,hX0 ω]
    change X T ω i = x.val i + scalarFamilyMartingalePart (G i) (hInfinite i) T ω +
      ∫ r in Ioc (0 : ℝ) (T : ℝ), D.b (X r.toNNReal ω i) at hE
    change X T ω i - x.val i -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), D.b (X r.toNNReal ω i)) =
      scalarFamilyMartingalePart (G i) (hInfinite i) T ω
    rw [hE]
    ring
  have hYW (t : ℝ≥0) : vandermondeLikelihood (C := D) x X τ t =ᵐ[P]
      vandermondeLikelihood (C := D) x Y τ t := by
    filter_upwards [hYX,hLive] with ω hy hω
    rw [vandermondeLikelihood_eq x X τ t ω (hX0 ω) (hω t),
      vandermondeLikelihood_eq x Y τ t ω ((hy 0).trans (hX0 ω))
        (fun h => (hy t).symm ▸ hω t h),hy t]
  have hYWm : Martingale (vandermondeLikelihood (C := D) x Y τ) F P :=
    hW.congr (vandermondeLikelihood_stronglyProgressive D x Y hYp τ hτ).stronglyAdapted hYW
  let A : StrictVandermondeBrownianRow D x :=
    { path := Y
      progressive := hYp
      continuous := hYc
      initial := hYX.mono fun ω h => (h 0).trans (hX0 ω)
      death := τ
      death_stopping := hτ
      death_collision := by
        filter_upwards [hEv,ae_all_iff.mpr hInfinite,hYX] with ω hω hInf hy t
        have hf : ∀ i, (t : WithTop ℝ≥0) < (G i).lifetime ω := fun i => hInf i ▸ WithTop.coe_lt_top t
        have hcoll : ω ∈ collisionEvent X t ↔ ω ∈ collisionEvent Y t := by
          change (∃ s, s ≤ t ∧ ¬ Function.Injective (X s ω)) ↔
            ∃ s, s ≤ t ∧ ¬ Function.Injective (Y s ω)
          have hy' (s : ℝ≥0) : Y s ω = X s ω := hy s
          simp only [hy']
        have he : (t : WithTop ℝ≥0) < τ ω ↔
            ω ∉ collisionEvent X t ∧ ∀ i, (t : WithTop ℝ≥0) < (G i).lifetime ω := hω t
        rw [hcoll] at he
        exact he.trans (and_iff_left hf)
      live := by
        filter_upwards [hYX,hLive] with ω hy h t ht
        rw [hy t]
        exact h t ht
      original_equation := hYe
      likelihood_martingale := hYWm }
  have hQt (m : ℕ) : Q m = A.tilt m := by
    rw [show Q m = P.withDensity (fun ω => ENNReal.ofReal (vandermondeLikelihood (C := D) x X τ m ω))
      from (hTilt m).2]
    exact withDensity_congr_ae ((hYW m).mono fun _ h => congrArg ENNReal.ofReal h)
  let : IsProbabilityMeasure ν := hν
  have hFDD := markovFDD_of_natural_markov ν _ hM M hNat
  have hStart : liveCarrierPath x X 0 = fun _ => x := by
    funext ω
    apply Subtype.ext
    rw [liveCarrierPath_coe_of_mem x X 0 ω (by simpa only [Real.toNNReal_zero,hX0] using x.property),
      Real.toNNReal_zero,hX0]
  rw [hInit,hStart,Measure.map_const,measure_univ,one_smul] at hFDD
  refine ⟨A,ν,hν,hIn.mono (fun p hp t => (hp t) ▸ (observationIn x id (p t)).property),?_,M,hK,hFDD⟩
  intro m
  have hProb : IsProbabilityMeasure (Q m) :=
    (show Q m = _ from (hTilt m).2) ▸ (hTilt m).1
  have hAC : Q m ≪ P := withDensity_absolutelyContinuous _ _
  have hSurv : ∀ᵐ ω ∂Q m, ((m : ℝ≥0) : WithTop ℝ≥0) < τ ω :=
    (ae_survives_under_nnrealKilledRandomInitialDoobMeasure P x X τ V η _ (hT _)).mono
      (fun _ hω => hω _ le_rfl)
  have hMap : Gν m =ᵐ[Q m] restrict m ∘ A.continuousPath := by
    filter_upwards [hAC.ae_le hRead,hAC.ae_le hYX,hSurv] with ω hr hy hsurv
    apply ContinuousMap.ext
    intro t
    exact (hr m hsurv t).trans (hy t).symm
  rw [← hQt]
  exact ⟨hProb,(hLaw m).trans (Measure.map_congr hMap)⟩

#print axioms exists_actualVandermonde_row_readouts

end ExactSolIPS
