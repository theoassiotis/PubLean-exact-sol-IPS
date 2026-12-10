import IntrinsicReflectedLampertiConsumer
import IntrinsicBrownianCharacteristicConsumer
import IntrinsicPaperEndpointsConsumer
import IntrinsicCompletionConsumer

/-! Preserve the reflected statements on an arbitrary original
sample universe by proving their fixed-time law on its explicit completion. -/

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ScalarWeakLaw
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

attribute [local instance] Process.probabilityLaw constructedBrownianDriverMeasure_probability

section Density

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}

set_option maxHeartbeats 750000 in
/-- Agreement of the actual coordinate transition measures implies pointwise
agreement of the positive-time density versions on the physical interval. -/
private theorem density_eq_canonical_on_arbitrary_basis
    (p : ScalarTransitions I C) (H : LifetimeScalarKernelFamily C.a C.b E hB F hBa hind)
    (R : ScalarDiffusionRegularOn C.a C.b I.carrier)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (hLaw : ∀ (t : ℝ≥0), 0 < t → ∀ x : I.carrier, p.coordinateKernel t x.val = H.kernel R (x,t))
    (t : ℝ≥0) (ht : 0 < t) (x y : ℝ) (hx : x ∈ I.carrier) (hy : y ∈ I.carrier) :
    p.density t x y = actualLifetimeRegularDensity H R hNull hc hk t x y := by
  let q := actualLifetimeRegularDensity H R hNull hc hk t x
  let ν := (volume : Measure ℝ).restrict I.carrier
  have hprop := actualLifetimeRegularDensity_properties H R hNull hc hk ht
  have he := congrArg (fun m : Measure ℝ => m.restrict I.carrier) (hLaw t ht ⟨x,hx⟩)
  rw [p.coordinateKernel_density t ht x hx, (hprop.1 ⟨x,hx⟩).2,
    restrict_withDensity I.measurableSet_carrier, restrict_withDensity I.measurableSet_carrier,
    Measure.restrict_restrict I.measurableSet_carrier, inter_self] at he
  have hpC : ContinuousOn (p.density t x) I.carrier :=
    (p.smooth t (by exact_mod_cast ht)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨hx,hz⟩)
  have hqC : ContinuousOn q I.carrier := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let T : {s : ℝ≥0 // 0 < s} := ⟨t,ht⟩
    let X : I.carrier := ⟨x,hx⟩
    let A (z : I.carrier) : (I.carrier × {s : ℝ≥0 // 0 < s}) × I.carrier := ((X,T),z)
    have hA : Continuous A := continuous_const.prodMk continuous_id
    let G (w : (I.carrier × {s : ℝ≥0 // 0 < s}) × I.carrier) :=
      actualLifetimeRegularDensity H R hNull hc hk w.1.2.val w.1.1.val w.2.val
    have hG : Continuous G := actualLifetimeRegularDensity_continuous H R hNull hc hk
    change Continuous (G ∘ A)
    exact hG.comp hA
  have hpM : AEMeasurable (fun u => ENNReal.ofReal (p.density t x u)) ν :=
    (hpC.aemeasurable I.measurableSet_carrier).ennreal_ofReal
  have hqM : AEMeasurable (fun u => ENNReal.ofReal (q u)) ν :=
    (hqC.aemeasurable I.measurableSet_carrier).ennreal_ofReal
  have hae := (withDensity_eq_iff_of_sigmaFinite hpM hqM).mp he
  have haeR : p.density t x =ᵐ[ν] q := by
    filter_upwards [hae, ae_restrict_mem (μ := volume) I.measurableSet_carrier] with u h hU
    have hqnon : 0 ≤ q u := hprop.2.1 ⟨x,hx⟩ u
    simpa only [ENNReal.toReal_ofReal (p.nonnegative t (by exact_mod_cast ht) x hx u hU),
      ENNReal.toReal_ofReal hqnon] using congrArg ENNReal.toReal h
  exact Measure.eqOn_open_of_ae_eq haeR I.isOpen_carrier hpC hqC hy

end Density

section Determinant

private def ipsLevelRankDrift (C : Coefficients) (n : ℕ) : Fin (n+1) → ℝ → ℝ :=
  fun i => (C.atLevel (n+1) (i.val+1)).b

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {I : Interval} {C : Coefficients} {n : ℕ}
  (P : Process Ω (n+1))
  {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  (hB : ∀ i, IsBrownianReal (B i) P.law)
  (hBa : ∀ i, StronglyAdapted P.filtration (B i))
  (hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (P.filtration s) P.law)
  (hInd : ∀ i : Fin n, IndepFun (fun sample r => B i.succ r sample)
    (fun sample r => B i.castSucc r sample) P.law)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P.law)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω,B j t ω - B j s ω)) inferInstance)
      (P.filtration s) P.law)
  (hNull : ∀ U : Set Ω, P.law U = 0 → MeasurableSet[P.filtration 0] U)
  {anchor : ℝ} (E : ScalarInteriorExhaustion I.carrier anchor) (hAnchor : anchor ∈ I.carrier)

local notation "drift" => ipsLevelRankDrift C n

include hInd hcross hjoint hNull hAnchor in
set_option maxHeartbeats 1600000 in
/-- Propositions 4.2 and 4.3 for a receiving path with an actual one-sided
Brownian prefix realization. Both directions include weakly ordered starts. -/
private theorem determinantLaw_of_brownianEdgeChain_on_arbitrary_basis
    (h : Standing I C (n+1)) (p : LevelTransitions I C (n+1))
    (H : ∀ i, LifetimeScalarKernelFamily C.a (drift i) E (hB 0) P.filtration (hBa 0) (hind 0))
    (hLaw : ∀ i (t : ℝ≥0), 0 < t → ∀ x : I.carrier,
      (p i).coordinateKernel t x.val =
        (H i).kernel (scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1) (x,t))
    (d : Direction) (x : Fin (n+1) → ℝ) (hx : d.chamber I x)
    (S : ActualEdgeChain hB hBa hind I.carrier C.a drift (ipsEdgeSide d) (fun _ => x))
    (hPath : ∀ᵐ ω ∂P.law, ∀ t, P.path t ω = S.path t ω)
    (t : ℝ≥0) (ht : 0 < t) : HasReflectedDeterminantLaw d p x P t := by
  let regular := fun i : Fin (n+1) => scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1
  let dual (i : Fin n) := Classical.choice (exists_lifetimeScalarKernelFamily_of_regular
    (hB 0) P.filtration (hBa 0) (hind 0) (fun U _ hU => hNull U hU)
      (regular i.succ).dual hAnchor E)
  let q := actualEdgeRankDensity drift H regular hNull hAnchor one_pos
  have hAdjacent (i : Fin n) : drift i.castSucc = fun z => deriv C.a z + drift i.succ z := by
    simpa only [ipsLevelRankDrift,Fin.val_castSucc,Fin.val_succ,Nat.add_assoc] using
      Coefficients.adjacent_drift_deriv_a C (n+1) (i.val+1)
  let split : I.carrier := ⟨Classical.choose h.2,(Classical.choose_spec h.2).1⟩
  have hFeller (i : Fin (n+1)) :
      scalarFellerLowerSigma C.a (drift i) I.carrier anchor 1 split.val = ⊤ ∧
      scalarFellerUpperSigma C.a (drift i) I.carrier anchor 1 split.val = ⊤ := by
    have hf := fellerSigma_reanchor I (C.atLevel (n+1) (i.val+1)) h.1 hAnchor split.property one_pos
    exact ⟨hf.1.trans (((Classical.choose_spec h.2).2 i .lower).elim And.left And.left),
      hf.2.trans (((Classical.choose_spec h.2).2 i .upper).elim And.left And.left)⟩
  have ha (z : ℝ) (_hz : z ∈ I.carrier) : C.a z = C.a₂*z^2+C.a₁*z+C.a₀ := rfl
  have hb (i : Fin (n+1)) (z : ℝ) (_hz : z ∈ I.carrier) :
      drift i z = (C.atLevel (n+1) (i.val+1)).b₁*z + (C.atLevel (n+1) (i.val+1)).b₀ := rfl
  obtain ⟨hSign,hDensity⟩ := S.determinant_law regular E hAnchor hx.1 hInd H dual hNull one_pos
    C.a₂ C.a₁ C.a₀ (fun i => (C.atLevel (n+1) (i.val+1)).b₁)
    (fun i => (C.atLevel (n+1) (i.val+1)).b₀) ha hb hAdjacent split
    (fun i => (hFeller i.succ).1) (fun i => (hFeller i.succ).2) hcross hjoint t ht
  let U := edgeStrictInterior (n := n+1) (ipsEdgeSide d) I.carrier
  have hU : U = strictReflectedTransitionChamber d I (n+1) := ipsEdgeStrictInterior_eq d I _
  have hUm : MeasurableSet U := (isOpen_edgeStrictInterior (ipsEdgeSide d) I.isOpen_carrier).measurableSet
  have hVersion (i : Fin (n+1)) : EqOn ((p i).density t (x i)) (q i t (x i)) I.carrier := by
    intro y hy
    have hv := density_eq_canonical_on_arbitrary_basis (p i) (H i) (regular i) hNull
      hAnchor one_pos (hLaw i) t ht (x i) y (hx.1 i) hy
    simpa only [q,actualEdgeRankDensity, Real.toNNReal_coe] using hv
  have hEq (y : Fin (n+1) → ℝ) (hy : y ∈ U) :
      edgeDeterminant (fun i => edgeScalarEntryBySide (ipsEdgeSide d) I.carrier (q i)) t x y =
        reflectedTransitionDeterminant d p t x y :=
    ipsEdgeDeterminant_eq d p q t x y hy.1 hVersion
  have hMeasCut := measurable_actualEdgeCutDensity drift H dual regular hNull hAnchor one_pos
    C.a₂ C.a₁ C.a₀ (fun i => (C.atLevel (n+1) (i.val+1)).b₁)
    (fun i => (C.atLevel (n+1) (i.val+1)).b₀) ha hb hAdjacent split
    (fun i => (hFeller i.succ).1) (fun i => (hFeller i.succ).2)
    (ipsEdgeSide d) (show (0 : ℝ) < t by exact_mod_cast ht)
  have hCut := hMeasCut.comp ((measurable_const (a := x)).prodMk measurable_id)
  have hxW : x ∈ edgeWeakInterior (ipsEdgeSide d) I.carrier := by
    rw [ipsEdgeWeakInterior_eq]
    exact hx
  apply hasReflectedDeterminantLaw_of_strict_withDensity d p x P t
  · rw [← hU]
    apply hCut.aemeasurable.congr
    filter_upwards [ae_restrict_mem hUm] with y hy
    change actualEdgeCutDensity drift H regular hNull hAnchor one_pos
      (ipsEdgeSide d) t x y = _
    rw [actualEdgeCutDensity,ite_eq_left ⟨hxW,hy⟩]
    exact hEq y hy
  · rw [← hU]
    intro y hy
    exact (hEq y hy) ▸ hSign y hy
  · rw [← hU]
    have hSame : P.law.map (P.path t) = P.law.map (S.path t) :=
      Measure.map_congr (hPath.mono fun ω hω => hω t)
    refine hSame.trans (hDensity.trans (withDensity_congr_ae ?_))
    filter_upwards [ae_restrict_mem hUm] with y hy
    exact congrArg ENNReal.ofReal (hEq y hy)

end Determinant


/-- The explicit completed basis used to normalize intrinsic regulators and
martingale coordinates. The sample values, path, and law pushforward are
those of the original process. -/
def Process.onCompletedNullAugmentation {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Process Ω N) : Process (NullMeasurableSpace Ω P.law) N :=
  let Q := P.onCompletion
  letI : Q.law.IsComplete := inferInstanceAs (Measure.IsComplete P.law.completion)
  { Q with
    filtration := nullAugmentedFiltration Q.filtration Q.law
    adapted := fun t => (Q.adapted t).mono (le_nullAugmentedFiltration Q.filtration Q.law t) }

theorem Process.completedNullAugmentation_null_initial {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Process Ω N) (U : Set (NullMeasurableSpace Ω P.law)) (hU : P.onCompletedNullAugmentation.law U = 0) :
    MeasurableSet[P.onCompletedNullAugmentation.filtration 0] U := by
  have : P.onCompletion.law.IsComplete := inferInstanceAs (Measure.IsComplete P.law.completion)
  exact nullAugmentedFiltration_null_initial P.onCompletion.filtration P.onCompletion.law U hU

/-- Lifting an adapted process keeps its pointwise sample values. -/
theorem Process.stronglyAdapted_onCompletedNullAugmentation
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Process Ω N)
    {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted P.filtration X) :
    StronglyAdapted P.onCompletedNullAugmentation.filtration
      (fun t (ω : NullMeasurableSpace Ω P.law) => X t ω) := by
  have : P.onCompletion.law.IsComplete := inferInstanceAs (Measure.IsComplete P.law.completion)
  exact stronglyAdapted_nullAugmentedFiltration P.onCompletion.filtration P.onCompletion.law X hX

/-- Transport the complete intrinsic dynamics, including every compensated
product local martingale, to the same basis used by the normalized drivers. -/
theorem Process.hasDynamics_onCompletedNullAugmentation
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Process Ω N)
    {a : ℝ → ℝ} {b : Fin N → (Fin N → ℝ) → ℝ}
    {K : Fin N → ℝ≥0 → Ω → ℝ} (h : HasDynamics P a b K) :
    HasDynamics P.onCompletedNullAugmentation a b
      (fun i t (ω : NullMeasurableSpace Ω P.law) => K i t ω) := by
  obtain ⟨M,hM,hP,hProd⟩ := h
  exact ⟨fun i t ω => M i t ω,
    fun i => ⟨P.stronglyAdapted_onCompletedNullAugmentation (hM i).1,
      localMartingale_completedNullAugmentation (hM i).2⟩,
    hP, fun i j => localMartingale_completedNullAugmentation (hProd i j)⟩

/-- The original reflecting local time, chamber and contact conditions hold
on the completed filtration with the original intrinsic dynamics. -/
theorem Process.isReflected_onCompletedNullAugmentation
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Process Ω N)
    {d : Direction} {J : Interval} {C : Coefficients} {x : Fin N → ℝ}
    (h : IsReflected d J C x P) : IsReflected d J C x P.onCompletedNullAugmentation := by
  obtain ⟨localTime,hLa,hL,hDyn⟩ := h
  exact ⟨fun i t ω => localTime i t ω,
    fun i => P.stronglyAdapted_onCompletedNullAugmentation (hLa i),
    hL, P.hasDynamics_onCompletedNullAugmentation hDyn⟩

theorem Process.eventProbability_onCompletedNullAugmentation
    {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (P : Process Ω N) (d : Direction) (t : ℝ≥0) (k : Fin M ↪o Fin N) (z : Fin M → ℝ) :
    eventProbability d P.onCompletedNullAugmentation t k z = eventProbability d P t k z := rfl

theorem Process.hasReflectedDeterminantLaw_onCompletedNullAugmentation
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {J : Interval} {C : Coefficients}
    (P : Process Ω N) (d : Direction) (p : LevelTransitions J C N) (x : Fin N → ℝ) (t : ℝ≥0) :
    HasReflectedDeterminantLaw d p x P.onCompletedNullAugmentation t ↔
      HasReflectedDeterminantLaw d p x P t := Iff.rfl

/-- Exact remaining intrinsic-to-Brownian output for both reflected systems.
The equation uses the original Lamperti generator and the derivative-weighted
physical local time divided by two. -/
def HasCompletedReflectedLampertiDriver
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (d : Direction) (J : Interval) (C : Coefficients) (x : Fin (n+1) → ℝ)
    (P : Process Ω (n+1)) : Prop :=
  let Q := P.onCompletedNullAugmentation
  ∃ V : ℝ≥0 → NullMeasurableSpace Ω P.law → Fin (n+1) → ℝ,
    StronglyAdapted Q.filtration V ∧ (V 0 =ᵐ[Q.law] 0) ∧
    (∀ᵐ ω ∂Q.law, Continuous (fun t => V t ω)) ∧
    HasGaussianIncrementCharacteristic V Q.filtration Q.law ∧
    ∃ c ∈ J.carrier, ∃ localTime : Fin (n+1) → ℝ≥0 → NullMeasurableSpace Ω P.law → ℝ,
      (∀ᵐ ω ∂Q.law, Q.path 0 ω = x ∧ (∀ t, d.chamber J (Q.path t ω)) ∧
        ∀ i, localTime i 0 ω = 0 ∧ Continuous (fun t => localTime i t ω) ∧
          Monotone (fun t => localTime i t ω) ∧
          (i.val = 0 → ∀ t, localTime i t ω = 0) ∧
          ∀ j : Fin (n+1), j.val + 1 = i.val → ∀ s t, s ≤ t →
            (∀ r ∈ Icc s t, Q.path r ω i ≠ Q.path r ω j) → localTime i t ω = localTime i s ω) ∧
      (∀ᵐ ω ∂Q.law, ∀ i (t : ℝ≥0),
        let φ := scalarLampertiPrimitive C.a c
        φ (Q.path t ω i) = φ (Q.path 0 ω i) + (V t ω i - V 0 ω i) +
          (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarDiffusionGenerator C.a
            (C.atLevel (n+1) (i.val+1)).b φ (Q.path r.toNNReal ω i)) +
          d.sign * Reflection.stieltjesPrimitive (physicalPushOfLocalTime localTime i ω)
            (fun r => scalarLampertiSlope C.a (Q.path r ω i)) t)

universe u

/-- The normalized equation is the sole remaining receiving-process premise
of the two original reflected theorems. -/
def IntrinsicReflectedLampertiDriverGoal : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n : ℕ} {J : Interval} {C : Coefficients},
    Standing J C (n+1) → ∀ (d : Direction) (x : Fin (n+1) → ℝ), d.chamber J x →
      ∀ P : Process Ω (n+1), IsReflected d J C x P → HasCompletedReflectedLampertiDriver d J C x P

/-- Choose the chain on the actual normalized drives and compare its
physical path on the completed basis. The density identification uses the
same scalar coordinate law as the canonical construction. -/
theorem reflectedDeterminantLaw_of_completedLampertiDriver
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {J : Interval} {C : Coefficients}
    (h : Standing J C (n+1)) (p : LevelTransitions J C (n+1))
    (d : Direction) (x : Fin (n+1) → ℝ) (hx : d.chamber J x) (P : Process Ω (n+1))
    (hRep : HasCompletedReflectedLampertiDriver d J C x P)
    (t : ℝ≥0) (ht : 0 < t) :
    HasReflectedDeterminantLaw d p x P t := by
  let Q := P.onCompletedNullAugmentation
  obtain ⟨V, hVa, hV0, hVc, hChar, c, hc, localTime, hLocal, hEquation⟩ := hRep
  obtain ⟨hB,hBa,hind,hInd,hcross,hjoint⟩ :=
    edgeDriverInputs_of_gaussianIncrementCharacteristic hChar hVa hV0 hVc
  let D (i : Fin (n+1)) := C.atLevel (n+1) (i.val+1)
  let regular (i : Fin (n+1)) := scalarRegularOfPositive J (D i) h.1
  have hNull : ∀ U, Q.law U = 0 → MeasurableSet[Q.filtration 0] U :=
    P.completedNullAugmentation_null_initial
  obtain ⟨v,hv,hSigma⟩ := h.2
  have hFeller (i : Fin (n+1)) :
      scalarFellerLowerSigma C.a (D i).b J.carrier c 1 v = ⊤ ∧
      scalarFellerUpperSigma C.a (D i).b J.carrier c 1 v = ⊤ := by
    have hf := fellerSigma_reanchor J (D i) h.1 hc hv one_pos
    exact ⟨hf.1.trans ((hSigma i .lower).elim And.left And.left),
      hf.2.trans ((hSigma i .upper).elim And.left And.left)⟩
  have hInit : ∀ᵐ ω ∂Q.law, (∀ i, x i ∈ J.carrier) ∧ ∀ i : Fin n,
      if ipsEdgeSide d then x i.succ ≤ x i.castSucc else x i.castSucc ≤ x i.succ := by
    apply ae_of_all
    intro ω
    refine ⟨hx.1, fun i => ?_⟩
    cases d
    · exact hx.2 i.castSucc_le_succ
    · exact hx.2 i.castSucc_le_succ
  obtain ⟨S⟩ := exists_actualEdgeChain (hB := hB) (hBa := hBa) (hind := hind) regular
    hv (fun _ => c) (fun _ => 1) (fun _ => hc) (fun _ => one_pos)
    (fun i => (hFeller i).1) (fun i => (hFeller i).2) (fun i => ‖(D i).b₁‖₊)
    (fun i => (CanonicalCommonEntrance.drift_lipschitz (D i)).lipschitzOnWith)
    (fun U _ hU => hNull U hU) (ipsEdgeSide d) (fun _ => x) stronglyMeasurable_const hInit
  have hPath := ipsEdge_path_eq_of_lampertiEquations Q h d x hx S hc localTime hLocal hEquation
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion (regular 0).isOpen (regular 0).ordConnected hc
  let H (i : Fin (n+1)) := (exists_lifetimeScalarKernelFamily_of_regular (hB 0) Q.filtration
    (hBa 0) (hind 0) (fun U _ hU => hNull U hU) (regular i) hc E).some
  let S₀ := ipsEdgeSourceData_of_standing h
  let drivers := constructedBrownianDrivers_contract (Fin (n+1))
  have hLaw (i : Fin (n+1)) (r : ℝ≥0) (_hr : 0 < r) (w : J.carrier) :
      (p i).coordinateKernel r w.val = (H i).kernel (regular i) (w,r) := by
    have h0 := (p i).coordinateKernel_eq_actual_of_intrinsicLaw h i (constructedRankFamily S₀ i)
      drivers.2.2.2.2.2 S₀.anchor_mem one_pos r w
    refine h0.trans ?_
    exact regular_lifetime_killedLaw_eq (drivers.1 0) (hB 0)
      (constructedBrownianDriverFiltration (Fin (n+1))) Q.filtration
      (drivers.2.1 0) (hBa 0) (drivers.2.2.1 0) (hind 0)
      (fun U _ hU => drivers.2.2.2.2.2 U hU) (fun U _ hU => hNull U hU)
      (regular i) ((constructedRankFamily S₀ i).interior w) ((H i).interior w) r
  apply (P.hasReflectedDeterminantLaw_onCompletedNullAugmentation d p x t).mp
  exact determinantLaw_of_brownianEdgeChain_on_arbitrary_basis Q hB hBa hind hInd hcross hjoint
    hNull E hc h p H hLaw d x hx S hPath t ht

/-- The original event has the same value as its canonical realization,
using their common signed transition determinant on the Borel edge event. -/
theorem reflectedFredholm_of_completedLampertiDriver
    {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} {J : Interval} {C : Coefficients}
    (h : Standing J C (n+1)) (p : LevelTransitions J C (n+1))
    (d : Direction) (x : Fin (n+1) → ℝ) (hx : d.chamber J x) (P : Process Ω (n+1))
    (hRep : HasCompletedReflectedLampertiDriver d J C x P)
    (t : ℝ≥0) (ht : 0 < t) (k : Fin m ↪o Fin (n+1)) (z : Fin m → ℝ) :
    HasFredholmValue J (cutoffKernel d k z (reflectedKernel p x t)) (eventProbability d P t k z) := by
  obtain ⟨P₀, _, _, hDet₀, hFred₀⟩ := intrinsicLevelTransitions_constructed_reflected_endpoints h p d x hx
  have hDet := reflectedDeterminantLaw_of_completedLampertiDriver h p d x hx P hRep t ht
  have hEvent : eventProbability d P t k z = eventProbability d P₀ t k z := by
    simp only [eventProbability, observedEvent_eq_edgeConstraint_preimage]
    exact (hDet.2.2 _ (measurableSet_reflectedEdgeConstraint d k z)).trans
      ((hDet₀ t ht).2.2 _ (measurableSet_reflectedEdgeConstraint d k z)).symm
  rw [hEvent]
  exact hFred₀ t ht k z

/-- The original universally quantified increasing-reflection theorem,
conditional on the exact normalized-driver output alone. -/
theorem theorem1_3_of_completedLampertiDrivers
    (hRep : IntrinsicReflectedLampertiDriverGoal.{u}) : Theorem1_3.{u} := by
  intro Ω mΩ N M hN hM J C h p x hx P hP t ht k z hz
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact reflectedFredholm_of_completedLampertiDriver h p .up x hx P (hRep h .up x hx P hP) t ht k z

/-- The original universally quantified decreasing-reflection theorem,
with its lower-threshold event, conditional on the same driver output. -/
theorem theorem1_5_of_completedLampertiDrivers
    (hRep : IntrinsicReflectedLampertiDriverGoal.{u}) : Theorem1_5.{u} := by
  intro Ω mΩ N M hN hM J C h p x hx P hP t ht k z hz
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact reflectedFredholm_of_completedLampertiDriver h p .down x hx P (hRep h .down x hx P hP) t ht k z

#print axioms determinantLaw_of_brownianEdgeChain_on_arbitrary_basis
#print axioms Process.eventProbability_onCompletedNullAugmentation
#print axioms Process.hasReflectedDeterminantLaw_onCompletedNullAugmentation
#print axioms Process.isReflected_onCompletedNullAugmentation
#print axioms reflectedDeterminantLaw_of_completedLampertiDriver
#print axioms theorem1_3_of_completedLampertiDrivers
#print axioms theorem1_5_of_completedLampertiDrivers

end ExactSolIPS
