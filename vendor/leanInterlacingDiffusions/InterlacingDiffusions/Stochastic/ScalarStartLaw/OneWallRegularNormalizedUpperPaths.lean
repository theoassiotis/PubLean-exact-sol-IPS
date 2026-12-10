module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedActual
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ContinuousPathSupportTransport
public import InterlacingDiffusions.Kernel.KilledDoobFiniteLaws
import InterlacingDiffusions.Stochastic.RandomInitialJointMarkov

/-! Simultaneous strict ranks for the reflected upper Doob law. The
interior carrier is used for deterministic evaluations. The continuous
physical version may visit the reflecting wall. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1700000

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem markovFDD_cap {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [TopologicalSpace S] [MetrizableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure S)
    (Z : ℝ≥0 → Ω → S) (hZ : ∀ t, StronglyMeasurable (Z t))
    (M : MarkovTransitionFamily S) (hM : HasNaturalMarkovProperty P Z hZ M)
    (hi : P.map (Z 0) = ν) (K : ℝ≥0 → Kernel S S)
    (hMarkov : ∀ t, IsMarkovKernel (K t)) (hZero : K 0 = Kernel.id)
    (hAdd : ∀ s t, K (s+t) = K t ∘ₖ K s)
    (hMK : ∀ s t, M.kernel s t = K (t-s)) (T : ℝ≥0) :
    HasMarkovFiniteDimensionalLaws P (fun t => Z (min t T)) ν
      (MarkovTransitionFamily.ofStoppedSemigroup K hMarkov hZero hAdd T) := by
  let ℱ := Filtration.natural Z hZ
  apply hasMarkovFiniteDimensionalLaws_of_earlier_event P ν _ ℱ _
  · exact fun t => ((Filtration.stronglyAdapted_natural hZ (min t T)).measurable).mono
      (ℱ.mono (min_le_left _ _)) le_rfl
  · simpa only [min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le)] using hi
  intro s t hst A hA
  change (P.restrict A).map (Z (min t T)) =
    K (min t T - min s T) ∘ₘ (P.restrict A).map (Z (min s T))
  by_cases hsT : s ≤ T
  · rw [min_eq_left hsT, ← hMK]
    exact natural_markov_future_law P M Z hZ hM s (min t T) (le_min hst hsT) A hA
  · have hTs := le_of_not_ge hsT
    simp only [min_eq_right hTs,min_eq_right (hTs.trans hst),tsub_self,hZero,Measure.id_comp]

/-- A continuous physical observation with the Doob transition law inherits
simultaneous open-state membership from the original killed paths on each
finite horizon. The typed evaluations agree with the two physical paths
almost surely at each fixed observation time. -/
theorem ae_openState_of_killedDoob_comparison {Ω Ω' E : Type*}
    [MeasurableSpace Ω] {mΩ' : MeasurableSpace Ω'} [MeasurableSpace E]
    [MetricSpace E] [SecondCountableTopology E] [BorelSpace E] {S U : Set E} (hU : IsOpen U)
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω')
    (x : S) (Z : ℝ≥0 → Ω → S) (hZ : ∀ t, StronglyMeasurable (Z t))
    (M : MarkovTransitionFamily S) (hM : HasNaturalMarkovProperty P Z hZ M)
    (hInit : P.map (Z 0) = Measure.dirac x)
    (X : ℝ≥0 → Ω → E) (hX : ∀ t, Measurable (X t))
    (hXObs : ∀ t, X t =ᵐ[P] fun ω => (Z t ω).val)
    (hXCont : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (Y : ℝ≥0 → Ω' → E) (hY : ∀ t, Measurable (Y t))
    (τ : Ω' → WithTop ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ')
    (hτ : ∀ t : ℝ≥0, MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω})
    (hAdapt : ∀ t : ℝ≥0, Measurable[ℱ t] (liveCarrierPath x Y t))
    (hYObs : ∀ t : ℝ≥0, ∀ᵐ ω ∂P', (t : WithTop ℝ≥0) < τ ω → Y t ω ∈ S)
    (hYLive : ∀ T : ℝ≥0, ∀ᵐ ω ∂P', (T : WithTop ℝ≥0) < τ ω →
      Continuous (fun t => Y (min t T) ω) ∧ ∀ t ≤ T, Y t ω ∈ U)
    (K : ℝ≥0 → Kernel S S) [∀ t, IsSFiniteKernel (K t)]
    (hK₀ : K 0 = Kernel.id) (hKAdd : ∀ s t, K (s+t) = K t ∘ₖ K s)
    (H : S → ℝ≥0∞) (hH : Measurable H) (hPosFin : ∀ z, 0 < H z ∧ H z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1)
    (hη : ∀ t, 0 < η t ∧ η t < ∞) (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEigen : ∀ t z, ∫⁻ y, H y ∂K t z = η t * H z)
    (hMK : ∀ s t, M.kernel s t = hTransform (K (t-s)) (η (t-s)) H)
    (hStep : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P'.restrict A) x Y τ t =
        (nnrealKilledCarrierMeasure (P'.restrict A) x Y τ s).bind (K (t-s)))
    (hRefInit : nnrealKilledCarrierMeasure P' x Y τ 0 = Measure.dirac x) :
    ∀ᵐ ω ∂P, ∀ t, X t ω ∈ U := by
  let Q (t : ℝ≥0) := hTransform (K t) (η t) H
  have hQ := hTransform_semigroup K η hH hPosFin hη hη₀ hηAdd hK₀ hKAdd hEigen
  have hUntil (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U := by
    let μ := nnrealKilledDoobMeasure P' x Y τ H η T
    let V (t : ℝ≥0) := liveCarrierPath x Y (min t T : ℝ≥0)
    let Zₜ (t : ℝ≥0) := Z (min t T)
    let Mₜ := MarkovTransitionFamily.ofStoppedSemigroup Q hQ.2.1 hQ.1 hQ.2.2 T
    obtain ⟨hμ,hV⟩ := nnrealKilledDoobMeasure_finite_laws P' x Y τ ℱ hτ hAdapt K
      hK₀ hKAdd H hH hPosFin η hη₀ hη hηAdd hEigen hStep hRefInit T
    let : IsProbabilityMeasure μ := hμ
    have hZF : HasMarkovFiniteDimensionalLaws P Zₜ (Measure.dirac x) Mₜ :=
      markovFDD_cap P _ Z hZ M hM hInit Q hQ.2.1 hQ.1 hQ.2.2 hMK T
    have hZₜ (t : ℝ≥0) : StronglyMeasurable (Zₜ t) := hZ (min t T)
    have hVS (t : ℝ≥0) : StronglyMeasurable (V t) :=
      ((hAdapt (min t T)).mono (ℱ.le (min t T)) le_rfl).stronglyMeasurable
    let xₜ (t : ℝ≥0) := X (min t T)
    let yₜ (t : ℝ≥0) := Y (min t T)
    have hμP : μ ≪ P' := withDensity_absolutelyContinuous _ _
    have hAlive : ∀ᵐ ω ∂μ, (T : WithTop ℝ≥0) < τ ω :=
      ae_survives_under_nnrealKilledDoobMeasure P' x Y τ H η T (hτ T)
    have hYObs' (t : ℝ≥0) : yₜ t =ᵐ[μ] fun ω => (V t ω).val := by
      filter_upwards [hAlive,hμP.ae_le (hYObs (min t T))] with ω hω hy
      have ht : ((min t T : ℝ≥0) : WithTop ℝ≥0) < τ ω :=
        (WithTop.coe_le_coe.mpr (min_le_right _ _)).trans_lt hω
      simpa only [xₜ,V,Real.toNNReal_coe] using
        (liveCarrierPath_coe_of_mem x Y (min t T : ℝ≥0) ω
          (by simpa only [Real.toNNReal_coe] using hy ht)).symm
    have hYCont : ∀ᵐ ω ∂μ, Continuous (fun t => yₜ t ω) := by
      filter_upwards [hAlive,hμP.ae_le (hYLive T)] with ω hω hy using (hy hω).1
    have hYS : ∀ᵐ ω ∂μ, ∀ t, yₜ t ω ∈ U := by
      filter_upwards [hAlive,hμP.ae_le (hYLive T)] with ω hω hy t
      exact (hy hω).2 _ (min_le_right _ _)
    have hPX : HasNaturalMarkovProperty P Zₜ hZₜ Mₜ :=
      hasNaturalMarkovProperty_of_markovFDD P _ Mₜ _ hZₜ hZF
    have hQY : HasNaturalMarkovProperty μ V hVS Mₜ :=
      hasNaturalMarkovProperty_of_markovFDD μ _ Mₜ _ hVS hV
    have hStart : P.map (Zₜ 0) = μ.map (V 0) := by
      have h0 (P'' : Measure Ω') (D : ℝ≥0 → Ω' → S)
          (he : HasMarkovFiniteDimensionalLaws P'' D (Measure.dirac x) Mₜ) :
          P''.map (D 0) = Measure.dirac x := by
        simpa [markovCylinder,markovFiniteObservationKernel,markovLastTime,markovTimePairs,
          observedChain,Mₜ.identity 0] using he [] (by simp) 0 (by simp)
          (fun _ => univ) (fun _ => MeasurableSet.univ)
      simpa only [Zₜ,min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le),hInit] using (h0 μ V hV).symm
    have hLaw := path_map_eq_of_common_natural_markov P μ Zₜ V hZₜ hVS Mₜ hPX hQY hStart
    let coePath (f : ℝ≥0 → S) (t : ℝ≥0) : E := (f t).val
    have hCoe : Measurable coePath := Measurable.of_eval fun t =>
      measurable_subtype_coe.comp (measurable_pi_apply t)
    have hZpath : Measurable (fun ω t => Zₜ t ω) := Measurable.of_eval fun t => (hZₜ t).measurable
    have hVpath : Measurable (fun ω t => V t ω) := Measurable.of_eval fun t => (hVS t).measurable
    have hBelow : P.map (fun ω t => (Zₜ t ω).val) = μ.map (fun ω t => (V t ω).val) := by
      change P.map (coePath ∘ (fun ω t => Zₜ t ω)) = μ.map (coePath ∘ (fun ω t => V t ω))
      rw [← Measure.map_map hCoe hZpath, ← Measure.map_map hCoe hVpath, hLaw]
    have hXm : Measurable (fun ω t => xₜ t ω) := Measurable.of_eval fun t => hX (min t T)
    have hYm : Measurable (fun ω t => yₜ t ω) := Measurable.of_eval fun t => hY (min t T)
    have hxLaw := map_eq_of_forall_ae_eq (P := P) hXm.aemeasurable
      (hCoe.comp hZpath).aemeasurable (fun t => hXObs (min t T))
    have hyLaw := map_eq_of_forall_ae_eq (P := μ) hYm.aemeasurable
      (hCoe.comp hVpath).aemeasurable hYObs'
    have hIdent : IdentDistrib (fun ω t => xₜ t ω) (fun ω t => yₜ t ω) P μ :=
      ⟨hXm.aemeasurable,hYm.aemeasurable,hxLaw.trans (hBelow.trans hyLaw.symm)⟩
    have hXC : ∀ᵐ ω ∂P, Continuous (fun t => xₜ t ω) :=
      hXCont.mono fun _ hc => hc.comp (continuous_id.min continuous_const)
    exact (ae_forall_mem_open_of_identDistrib (fun t => hX (min t T)) (fun t => hY (min t T))
      hXC hYCont hIdent hU hYS).mono fun _ hω t ht => by simpa only [xₜ,min_eq_left ht] using hω t
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => hUntil n)] with ω hω t
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact hω n t hn

section ReferenceClock

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall}
  (V : ∀ i, OneWallLifetimeKernelFamily a b W (hB i) ℱ (hBa i) (hind i))
  (z : Fin (n+1) → ↑(insert wall I : Set ℝ))

/-- The actual closed collision clock capped by all scalar chart clocks. -/
def oneWallUpperChartJointClock (j : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  min (cappedCollisionTime (oneWallChartVectorPath V z j) (scalarInteriorHorizon j) ω : WithTop ℝ≥0)
    (Finset.univ.inf fun i : Fin (n+1) =>
      (oneWallLifetimeChartClock (V i).charts j (z i).val ω : WithTop ℝ≥0))

private theorem lt_oneWallUpperChartJointClock_iff (j : ℕ) (T : ℝ≥0) (ω : Ω) :
    (T : WithTop ℝ≥0) < oneWallUpperChartJointClock V z j ω ↔
      ω ∈ oneWallChartSurvival V z j T := by
  classical
  let X := oneWallChartVectorPath V z j
  let ℓ := scalarInteriorHorizon j
  have hf (ω : Ω) : Continuous (fun t => X t ω) := continuous_pi fun i =>
    oneWallLifetimeChartPath_continuous (V i).charts j (z i).val ω
  simp only [oneWallUpperChartJointClock,lt_min_iff,
    Finset.lt_inf_iff (WithTop.coe_lt_top T),Finset.mem_univ,true_implies,WithTop.coe_lt_coe]
  change T < cappedCollisionTime X ℓ ω ∧ _ ↔ ω ∉ collisionEvent X T ∧ _
  constructor
  · rintro ⟨ht,hLife⟩
    refine ⟨?_,hLife⟩
    rintro ⟨s,hs,hCollision⟩
    exact hCollision (injective_before_cappedCollisionTime X ℓ ω (hs.trans_lt ht))
  · rintro ⟨hNC,hLife⟩
    refine ⟨?_,hLife⟩
    by_contra! h
    have hTℓ : T < ℓ := (hLife 0).trans_le
      (oneWallLifetimeChartClock_le_horizon (V 0).charts j (z 0).val ω)
    have hTouch := boundedClosedExitTime_touch (fun t ω => collisionSensor (X t ω)) ℓ ω
      (continuous_collisionSensor.comp (hf ω)) (h.trans_lt hTℓ)
    exact hNC ⟨_,h,(collisionSensor_nonpos_iff _).mp hTouch⟩

/-- The common-chart limit retains both the genuine scalar lifetimes
and the first collision, including a collision exactly at observation. -/
def oneWallUpperJointClock (ω : Ω) : WithTop ℝ≥0 :=
  ⨆ j, oneWallUpperChartJointClock V z j ω

theorem oneWallUpperJointClock_isStoppingTime : IsStoppingTime ℱ (oneWallUpperJointClock V z) := by
  intro T
  have he : {ω | oneWallUpperJointClock V z ω ≤ (T : WithTop ℝ≥0)} =
      ⋂ j : ℕ, (oneWallChartSurvival V z j T)ᶜ := by
    ext ω
    simp only [oneWallUpperJointClock,iSup_le_iff,mem_iInter,mem_ofPred_eq,mem_compl_iff,
      ← lt_oneWallUpperChartJointClock_iff V z _ T ω,not_lt]
  rw [he]
  apply MeasurableSet.iInter
  intro j
  have hYa : StronglyAdapted ℱ (oneWallChartVectorPath V z j) := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i =>
      ((oneWallLifetimeChartPath_adapted (V i).charts j (z i).val) t).measurable).stronglyMeasurable
  have hYc (ω : Ω) : Continuous (fun t => oneWallChartVectorPath V z j t ω) :=
    continuous_pi fun i => oneWallLifetimeChartPath_continuous (V i).charts j (z i).val ω
  rw [oneWallChartSurvival,show {ω | ∀ i, T < oneWallLifetimeChartClock (V i).charts j (z i).val ω} =
    ⋂ i, {ω | T < oneWallLifetimeChartClock (V i).charts j (z i).val ω} by ext; simp]
  refine ((measurableSet_collisionEvent ℱ _ hYa hYc T).compl.inter ?_).compl
  apply MeasurableSet.iInter
  intro i
  simpa only [WithTop.coe_lt_coe] using
    (oneWallLifetimeChartClock_isStoppingTime (V i).charts j (z i).val).measurableSet_gt T

/-- At every deterministic time the joint clock tests the exact
survival event of the original reflected coordinates. -/
theorem ae_lt_oneWallUpperJointClock_iff
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < oneWallUpperJointClock V z ω ↔
      ω ∈ oneWallUpperSurvival V z T := by
  filter_upwards [ae_oneWallUpperSurvival_eq_iUnion_chart V z R D L hb hρ hNoise 0 T] with ω h
  rw [oneWallUpperJointClock,lt_iSup_iff]
  simpa only [zero_add,lt_oneWallUpperChartJointClock_iff V z] using h.1.symm

end ReferenceClock

namespace OneWallLifetimeKernelFamily

section ActualUpperComparison


variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hBa₀ hind₀)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤))

variable {n : ℕ}
local notation "X" => (Fin (n+1) → ℝ)
local notation "Xi" => interiorStrictChamber I (n+1)
local notation "Xw" => interiorStrictChamber (insert wall I) (n+1)
local notation "Kw" => F.actualOneWallUpperKernel (m := n+1) G R D hNull₀ hc hk L hb hρ hNoise u v
local notation "Ka" => F.actualOneWallUpperAmbientKernel (m := n+1) G R D hNull₀ hc hk L hb hρ hNoise u v
local notation "Ki" => fun t => regularInteriorUpperKernel R.isOpen (Kw t)

include q₀ huv hEnd in
private theorem ae_strictMono_of_actualOneWallUpperDoob_on_basis
    (hSupp : ∀ t (x : Xi), ∀ᵐ y ∂Kw t (regularInteriorUpperInclusion x),
      y ∈ range (regularInteriorUpperInclusion (I := I) (wall := wall) (m := n+1)))
    (hFinite : ∀ t, IsFiniteKernel (Kw t))
    (H : Xi → ℝ≥0∞) (hHM : Measurable H)
    (hH : ∀ y : Xi, 0 < H y ∧ H y < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1)
    (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEigen : ∀ t y, ∫⁻ y', H y' ∂Ki t y = η t * H y)

    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ' : Filtration ℝ≥0 mΩ'} {B' : Fin (n+1) → ℝ≥0 → Ω' → ℝ}
    {hB' : ∀ i, IsBrownianReal (B' i) P'} {hBa' : ∀ i, StronglyAdapted ℱ' (B' i)}
    {hind' : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B' i t ω-B' i s ω) inferInstance) (ℱ' s) P'}
    (hNull' : ∀ N : Set Ω', P' N = 0 → MeasurableSet[ℱ' 0] N)
    (hPaths : iIndepFun (fun i ω t => B' i t ω) P')
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B' i t ω-B' i s ω) inferInstance) (ℱ' s) P')
    (V : ∀ i, OneWallLifetimeKernelFamily a b W (hB' i) ℱ' (hBa' i) (hind' i))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (x : Xi)
    (Z : ℝ≥0 → Ω → Xi) (hZ : ∀ t, StronglyMeasurable (Z t))
    (M : MarkovTransitionFamily Xi) (hM : HasNaturalMarkovProperty P Z hZ M)
    (hMK : ∀ s t, M.kernel s t =
      (by
        letI := hFinite (t-s)
        letI := regularInteriorUpperKernel_isFinite R.isOpen (Kw (t-s))
        exact hTransform (Ki (t-s)) (η (t-s)) H))
    (hInit : P.map (Z 0) = Measure.dirac x)
    (raw : ℝ≥0 → Ω → X) (hRaw : ∀ t, Measurable (raw t))
    (hObs : ∀ t, raw t =ᵐ[P] fun ω => (Z t ω).val)
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => raw t ω)) :
    ∀ᵐ ω ∂P, ∀ t, StrictMono (raw t ω) := by
  classical
  let i : Xi → Xw := regularInteriorUpperInclusion (wall := wall)
  let hi : MeasurableEmbedding i := measurableEmbedding_regularInteriorUpperInclusion R.isOpen
  let xw := i x
  let z (j : Fin (n+1)) : ↑(insert wall I : Set ℝ) := ⟨xw.val j,xw.property.2 j⟩
  let U := oneWallUpperVectorPath V z
  let τ := oneWallUpperJointClock V z
  let alive := oneWallUpperSurvival V z
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ℱ'.le t _ ((oneWallUpperJointClock_isStoppingTime V z).measurableSet_gt t)
  have hEv (t : ℝ≥0) : {ω | (t : WithTop ℝ≥0) < τ ω} =ᵐ[P'] alive t :=
    (ae_lt_oneWallUpperJointClock_iff V z R D L hb hρ hNoise t).mono fun ω hω => propext hω
  have hXa (t : ℝ≥0) : Measurable[ℱ' t] (U t) := by
    let : MeasurableSpace Ω' := ℱ' t
    exact Measurable.of_eval fun j => (((V j).actual (z j)).path_adapted t).measurable
  have hXm (t : ℝ≥0) : Measurable (U t) := (hXa t).mono (ℱ'.le t) le_rfl
  have hXi : MeasurableSet (Xi : Set X) := (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  have hXw : MeasurableSet (Xw : Set X) := measurableSet_oneWallUpperState R.isOpen.measurableSet
  have hXa' (t : ℝ≥0) : Measurable[ℱ' t] (liveCarrierPath x U t) :=
    @liveCarrierPath_measurable_at Ω' X (ℱ' t) _ Xi hXi x U t (hXa t)
  have hX0 (ω : Ω') : U 0 ω = x.val := funext fun j => ((V j).actual (z j)).path_initial ω
  have hInitAlive : ∀ᵐ ω ∂P', 0 < τ ω := by
    filter_upwards [hEv 0] with ω hω
    rw [← WithTop.coe_zero]
    apply (Iff.of_eq hω).mpr
    refine ⟨?_,fun j => ?_⟩
    · rintro ⟨t,ht,htc⟩
      have he : t = 0 := le_antisymm ht bot_le
      change ¬Function.Injective (U t ω) at htc
      rw [he,hX0] at htc
      exact htc x.property.1.injective
    · simpa only [WithTop.coe_zero] using ((V j).actual (z j)).lifetime_pos ω
  have hLive (T : ℝ≥0) : ∀ᵐ ω ∂P', (T : WithTop ℝ≥0) < τ ω →
      Continuous (fun t => U (min t T) ω) ∧ ∀ t ≤ T, U t ω ∈ strictChamber (n+1) := by
    filter_upwards [hEv T,ae_oneWallUpperSurvival_continuous_strict V R D L hb hρ hNoise xw T]
      with ω he hω hT
    obtain ⟨huc,hstate⟩ := hω (he ▸ hT)
    exact ⟨huc,fun t ht => (hstate t ht).1⟩
  have hK₀ := F.actualOneWallUpperKernel_zero (m := n+1) G R D hNull₀ hc hk L hb hρ hNoise u v
  have hKAdd := F.actualOneWallUpperKernel_add (n := n) G R D hNull₀ hc hk
    L hb hρ hNoise u v q₀ huv hEnd
  have hKDensity (t : ℝ≥0) (ht : 0 < t) (y : Xw) :=
    F.map_actualOneWallUpperKernel_pos G R D hNull₀ hc hk L hb hρ hNoise u v q₀ huv hEnd ht y
  have hKi₀ : Ki 0 = Kernel.id := by
    change kernelOnEmbeddedCarrier hi (Kw 0) = Kernel.id
    rw [hK₀]
    exact kernelOnEmbeddedCarrier_id hi
  have hKiAdd (s t : ℝ≥0) : Ki (s+t) = Ki t ∘ₖ Ki s := by
    change kernelOnEmbeddedCarrier hi (Kw (s+t)) =
      kernelOnEmbeddedCarrier hi (Kw t) ∘ₖ kernelOnEmbeddedCarrier hi (Kw s)
    rw [hKAdd]
    apply kernelOnEmbeddedCarrier_comp hi _ _ (hSupp s) (hSupp t)
    simpa only [← hKAdd] using hSupp (s+t)
  let _ (t : ℝ≥0) : IsFiniteKernel (Kw t) := hFinite t
  let _ (t : ℝ≥0) : IsFiniteKernel (Ki t) := regularInteriorUpperKernel_isFinite R.isOpen (Kw t)
  have hAt (t : ℝ≥0) : ∀ᵐ ω ∂P', (t : WithTop ℝ≥0) < τ ω → U t ω ∈ Xi := by
    rcases eq_zero_or_pos t with rfl | ht
    · exact ae_of_all _ fun ω _ => hX0 ω ▸ x.property
    · apply (ae_restrict_iff' (hτ t)).mp
      apply (ae_map_iff (hXm t).aemeasurable hXi).mp
      rw [Measure.restrict_congr_set (hEv t)]
      change ∀ᵐ y ∂oneWallUpperCollisionKilledLaw V z t, y ∈ (Xi : Set X)
      rw [← F.map_actualOneWallUpperKernel_eq_collisionKilledLaw G R D hNull₀ hc hk
        L hb hρ hNoise u v q₀ huv hEnd hNull' hPaths hVector V ht xw,hKDensity t ht xw]
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hXi)
  have hMObs (t : ℝ≥0) : Measurable (liveCarrierPath x U t) :=
    (hXa' t).mono (ℱ'.le t) le_rfl
  have hCaught (A : Set Ω') (t : ℝ≥0) :
      (nnrealKilledCarrierMeasure (P'.restrict A) x U τ t).map Subtype.val =
        Measure.map (U t) (P'.restrict (A ∩ alive t)) := by
    rw [nnrealKilledCarrierMeasure,Measure.map_map measurable_subtype_coe (hMObs t),
      Real.toNNReal_coe]
    have hEvents : A ∩ {ω | (t : WithTop ℝ≥0) < τ ω} =ᵐ[P'] A ∩ alive t :=
      (hEv t).mono fun ω he => propext (and_congr_right' (Iff.of_eq he))
    rw [Measure.restrict_restrict (hτ t),inter_comm,Measure.restrict_congr_set hEvents]
    apply Measure.map_congr
    have hObsEq : ∀ᵐ ω ∂P'.restrict (A ∩ alive t), (t : WithTop ℝ≥0) < τ ω ∧ U t ω ∈ Xi := by
      rw [← Measure.restrict_congr_set hEvents,inter_comm,← Measure.restrict_restrict (hτ t)]
      filter_upwards [ae_restrict_mem (hτ t),ae_restrict_of_ae (ae_restrict_of_ae (hAt t))]
        with ω ht ho using ⟨ht,ho ht⟩
    exact hObsEq.mono fun ω hω => by
      simpa only [Function.comp_apply,Real.toNNReal_coe] using
        liveCarrierPath_coe_of_mem x U t ω (by simpa only [Real.toNNReal_coe] using hω.2)
  have hStep (s t : ℝ≥0) (hst : s < t) (A : Set Ω') (hA : MeasurableSet[ℱ' s] A) :
      nnrealKilledCarrierMeasure (P'.restrict A) x U τ t =
        (nnrealKilledCarrierMeasure (P'.restrict A) x U τ s).bind (Ki (t-s)) := by
    let J := (Xw : Set X).piecewise (Ka (t-s)) (fun _ => 0)
    have hJ : Measurable J := (Ka (t-s)).measurable.piecewise hXw measurable_const
    apply (MeasurableEmbedding.subtype_coe hXi).map_injective
    rw [hCaught A t,Measure.map_comp _ _ measurable_subtype_coe]
    have hRestart := oneWallUpperCollisionKilledLaw_eq_bind V R D L hb hρ hNoise F G
      hNull₀ hc hk q₀ u v huv hEnd hNull' hPaths hVector xw s (tsub_pos_of_lt hst) A hA
    change Measure.map (U (s+(t-s))) (P'.restrict (A ∩ alive (s+(t-s)))) =
      (Measure.map (U s) (P'.restrict (A ∩ alive s))).bind J at hRestart
    rw [add_tsub_cancel_of_le hst.le,← hCaught A s,
      Measure.bind_map measurable_subtype_coe.aemeasurable hJ.aemeasurable] at hRestart
    rw [hRestart]
    apply Measure.bind_congr_right
    exact ae_of_all _ fun y => by
      rw [Kernel.map_apply _ measurable_subtype_coe]
      change J y.val = Measure.map (Subtype.val : Xi → X) (Ki (t-s) y)
      rw [show (Subtype.val : Xi → X) = (Subtype.val : Xw → X) ∘ i from rfl,
        ← Measure.map_map measurable_subtype_coe hi.measurable]
      change J (i y).val = Measure.map (Subtype.val : Xw → X)
        (Measure.map i (kernelOnEmbeddedCarrier hi (Kw (t-s)) y))
      rw [map_kernelOnEmbeddedCarrier hi (Kw (t-s)) y (hSupp (t-s) y),
        F.map_actualOneWallUpperKernel_eq_ambient G R D hNull₀ hc hk L hb hρ hNoise
        u v q₀ huv hEnd (tsub_pos_of_lt hst) (i y)]
      exact piecewise_eq_of_mem _ _ _ (i y).property
  have hRefInit := nnrealKilledCarrierMeasure_zero_eq_dirac P' x U τ (ae_of_all _ hX0) hInitAlive
  exact ae_openState_of_killedDoob_comparison (isOpen_strictChamber (n+1)) P P' x Z hZ M hM hInit
    raw hRaw hObs hCont U hXm τ ℱ' hτ hXa' hAt hLive Ki hKi₀ hKiAdd H hHM hH η
    hη₀ hη hηAdd hEigen hMK hStep hRefInit

include q₀ huv hEnd in
/-- Fixed-time observations of an upper Doob law determine strict ordering
of its continuous physical paths, by comparison with the actual independent
one-wall diffusions killed at their first collision. -/
theorem ae_strictMono_of_actualOneWallUpperDoob
    (hSupp : ∀ t (x : Xi), ∀ᵐ y ∂Kw t (regularInteriorUpperInclusion x),
      y ∈ range (regularInteriorUpperInclusion (I := I) (wall := wall) (m := n+1)))
    (hFinite : ∀ t, IsFiniteKernel (Kw t))
    (H : Xi → ℝ≥0∞) (hHM : Measurable H)
    (hH : ∀ y : Xi, 0 < H y ∧ H y < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1)
    (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEigen : ∀ t y, ∫⁻ y', H y' ∂Ki t y = η t * H y)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (x : Xi)
    (Z : ℝ≥0 → Ω → Xi) (hZ : ∀ t, StronglyMeasurable (Z t))
    (M : MarkovTransitionFamily Xi) (hM : HasNaturalMarkovProperty P Z hZ M)
    (hMK : ∀ s t, M.kernel s t =
      (by
        letI := hFinite (t-s)
        letI := regularInteriorUpperKernel_isFinite R.isOpen (Kw (t-s))
        exact hTransform (Ki (t-s)) (η (t-s)) H))
    (hInit : P.map (Z 0) = Measure.dirac x)
    (raw : ℝ≥0 → Ω → X) (hRaw : ∀ t, Measurable (raw t))
    (hObs : ∀ t, raw t =ᵐ[P] fun ω => (Z t ω).val)
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => raw t ω)) :
    ∀ᵐ ω ∂P, ∀ t, StrictMono (raw t ω) := by
  let Q := constructedBrownianDriverMeasure (Fin (n+1))
  let A := constructedBrownianDriver (Fin (n+1))
  let 𝒢 := constructedBrownianDriverFiltration (Fin (n+1))
  let : IsProbabilityMeasure Q := constructedBrownianDriverMeasure_probability _
  obtain ⟨hA,hAa,hindA,_,_,hNullA⟩ := constructedBrownianDrivers_contract (Fin (n+1))
  have hPaths := constructedBrownianDrivers_iIndepFun_paths (Fin (n+1))
  have hVector := constructedBrownianDrivers_vector_increment_indep (Fin (n+1))
  let V (i : Fin (n+1)) := (exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W)
    (hB := hA i) (hBa := hAa i) (hind := hindA i) hNullA R D L hb hρ hNoise
    (physicalWall_mem_closure (W := W))
    (fun _ hy => W.strict_side_of_mem R.ordConnected D.endpoint_outside hy)).some
  exact F.ae_strictMono_of_actualOneWallUpperDoob_on_basis G R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hEnd hSupp hFinite H hHM hH η hη₀ hη hηAdd hEigen
    hNullA hPaths hVector V P x Z hZ M hM hMK hInit raw hRaw hObs hCont

end ActualUpperComparison


variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hBa₀ hind₀)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
    else scalarFellerLowerSigma a b I c k q₀ = ⊤)

variable {n : ℕ}
local notation "X" => (Fin (n+2) → ℝ)
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Xw" => interiorStrictChamber (insert wall I) (n+2)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "Khat" => actualFellerKMKernel (n := n+1) G R.dual hNull₀ hc hkhat
local notation "Kw" => F.actualOneWallUpperKernel (m := n+2) G R D hNull₀ hc hk L hb hρ hNoise u v
local notation "Ka" => F.actualOneWallUpperAmbientKernel (m := n+2) G R D hNull₀ hc hk L hb hρ hNoise u v
local notation "Ki" => fun t => regularInteriorUpperKernel R.isOpen (Kw t)
local notation "H" => actualOneWallUnequalNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Ph" => F.actualOneWallUnequalUpperDoobKernel (n := n) G R D hNull₀ hc hk
  L hb hρ hNoise q₀ u v huv hSigma
local notation "hEnd" => Or.inl hSigma

include q₀ huv hSigma in
/-- The original continuous physical upper paths of the unequal one-wall
Doob coupling are strictly ordered on one event for all times. The comparison
uses the actual coordinatewise once-reflected diffusions on the canonical
independent Brownian basis, killed at the first collision. -/
theorem ae_strictMono_of_actualOneWallUnequalUpperDoob
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (x : Xi)
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ y : Xi, 0 < H h y ∧ H h y < ∞)
    (Z : ℝ≥0 → Ω → Xi) (hZ : ∀ t, StronglyMeasurable (Z t))
    (M : MarkovTransitionFamily Xi) (hM : HasNaturalMarkovProperty P Z hZ M)
    (hMK : ∀ s t, M.kernel s t = Ph (t-s) rate h)
    (hInit : P.map (Z 0) = Measure.dirac x)
    (raw : ℝ≥0 → Ω → X) (hRaw : ∀ t, Measurable (raw t))
    (hObs : ∀ t, raw t =ᵐ[P] fun ω => (Z t ω).val)
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => raw t ω)) :
    ∀ᵐ ω ∂P, ∀ t, StrictMono (raw t ω) := by
  exact F.ae_strictMono_of_actualOneWallUpperDoob (n := n+1) G R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hEnd
    (F.actualOneWallUnequalUpperKernel_supportsInterior (n := n) G R D hNull₀ hc hk
      L hb hρ hNoise u v Kw
      (F.actualOneWallUpperKernel_zero G R D hNull₀ hc hk L hb hρ hNoise u v)
      (fun _ ht y => F.map_actualOneWallUpperKernel_pos G R D hNull₀ hc hk L hb hρ hNoise
        u v q₀ huv hEnd ht y))
    (F.actualOneWallUnequalUpperKernel_isFinite (n := n) G R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hSigma)
    (H h) (measurable_actualOneWallUnequalNormalizer R.isOpen h hh) hH (fellerDoobEigenvalue rate)
    (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_add rate)
    (F.actualOneWallUnequalUpperKernel_normalizer_eigen (n := n) G R D hNull₀ hc hk
      L hb hρ hNoise q₀ u v huv hSigma rate h hh hEigen)
    P x Z hZ M hM hMK hInit raw hRaw hObs hCont

end OneWallLifetimeKernelFamily

end InterlacingDiffusions.Stochastic.ScalarStartLaw
