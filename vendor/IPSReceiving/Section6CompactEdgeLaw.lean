import Section6ArrayProjection
import Section6ReferenceProjection
import Section6DonorCoefficients
import ActualEdgeLawConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeChainMoments
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeConditionalLaw
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeObservation

/-! Compact-start edge laws. The fixed-top Gibbs initialization of either edge lies in a compact interval. -/




noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Multilevel
open scoped NNReal ENNReal BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {n : ℕ}
  {B : ∀ k, Fin (k+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ k i, IsBrownianReal (B k i) μ} {hBa : ∀ k i, StronglyAdapted F (B k i)}
  {hind : ∀ k i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B k i t ω - B k i s ω) inferInstance) (F s) μ}
  {W : ℝ≥0 → Ω → ℝ} {hW : IsBrownianReal W μ} {hWa : StronglyAdapted F W}
  {hWind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) μ}
  {I : Set ℝ} {a : ℝ → ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  (b : Fin (n+1) → ℝ → ℝ) (dir : Direction)
  (families : ∀ i, LifetimeScalarKernelFamily a (b i) E hW F hWa hWind)
  (dual : ∀ i : Fin n, LifetimeScalarKernelFamily a (fun z => deriv a z - b i.succ z) E hW F hWa hWind)
  (regular : ∀ i, ScalarDiffusionRegularOn a (b i) I)
  (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
  (hAnchor : anchor ∈ I) {scale : ℝ} (hScale : 0 < scale)
  (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
  (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
  (hb : ∀ i, ∀ z ∈ I, b i z = b₁ i*z+b₀ i)
  (hAdj : ∀ i : Fin n, b i.castSucc = fun z => deriv a z + b i.succ z)
  (v : I)
  (hLo : ∀ i : Fin n, scalarFellerLowerSigma a (b i.succ) I anchor scale v.val = ⊤)
  (hHi : ∀ i : Fin n, scalarFellerUpperSigma a (b i.succ) I anchor scale v.val = ⊤)

local notation "side" => ipsEdgeSide dir
local notation "edgeDriver" => (fun (i : Fin (n+1)) => B (Fin.val i) (section6CornerSlot dir (Fin.val i)))
local notation "edgeKernel" => actualEdgeTransitionKernel b families regular hNull hAnchor hScale side
local notation "edgeEntry" => fun i => edgeScalarEntryBySide side I
  (actualEdgeRankDensity b families regular hNull hAnchor hScale i)

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hLo hHi in
set_option maxHeartbeats 2800000 in
/-- Read the full chronological Markov law of a compactly initialized edge
from the actual projected corner equations. The positive-lag receiving
kernel is identified with the literal determinant on all weak starts. -/
theorem section6_projectedEdge_markov_of_compactStart
    (X LP UP : ∀ k, ℝ≥0 → Ω → GTPhysicalRow k)
    (hX : ∀ k, StronglyAdapted F (X k))
    (hPrefix : ∀ T : ℝ≥0, Section6ProjectedPrefix (hB := hB) (hBa := hBa) (hind := hind)
      X LP UP a b dir (fun _ => T))
    (hLive : ∀ᵐ ω ∂μ, ∀ t (i : Fin (n+1)), section6RowCorner dir i.val (X i.val t ω) ∈ I)
    (startSet : Set ℝ) (hCompact : IsCompact startSet) (hInside : startSet ⊆ I)
    (hStart : ∀ᵐ ω ∂μ, ∀ i : Fin (n+1), section6RowCorner dir i.val (X i.val 0 ω) ∈ startSet)
    (hWeak : ∀ᵐ ω ∂μ, (fun i : Fin (n+1) => section6RowCorner dir i.val (X i.val 0 ω)) ∈
      edgeWeakInterior side I)
    (hInd : ∀ i : Fin n, IndepFun (fun ω r => edgeDriver i.succ r ω)
      (fun ω r => edgeDriver i.castSucc r ω) μ)
    (hCross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => edgeDriver i t ω - edgeDriver i s ω)
        (fun ω => edgeDriver j t ω - edgeDriver j s ω) μ)
    (hJoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (edgeDriver i t ω - edgeDriver i s ω,
        edgeDriver j t ω - edgeDriver j s ω)) inferInstance) (F s) μ)
    (M : MarkovTransitionFamily (GTPhysicalRow n))
    (hM : ∀ s t, s < t → ∀ w ∈ edgeWeakInterior side I,
      M.kernel s t w = edgeKernel ((t : ℝ) - s) w)
    (hNonneg : ∀ t > (0 : ℝ), ∀ w ∈ edgeWeakInterior side I, ∀ y ∈ edgeStrictInterior side I,
      0 ≤ edgeDeterminant edgeEntry t w y) :
    let Z (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := section6RowCorner dir i.val (X i.val t ω)
    HasMarkovFiniteDimensionalLaws μ Z (μ.map (Z 0)) M := by
  classical
  intro Z
  have hZA : ∀ t, Measurable[F t] (Z t) :=
    fun t => @Measurable.of_eval Ω _ _ (F t) _ _ fun i =>
      (measurable_section6RowCorner dir i.val).comp ((hX i.val t).measurable)
  apply hasMarkovFiniteDimensionalLaws_of_earlier_event μ _ M F Z hZA rfl
  let β (i : Fin (n+1)) := edgeDriver i
  let hβ (i : Fin (n+1)) := hB i.val (section6CornerSlot dir i.val)
  let hβa (i : Fin (n+1)) := hBa i.val (section6CornerSlot dir i.val)
  let hβi (i : Fin (n+1)) := hind i.val (section6CornerSlot dir i.val)
  simp only [Section6ProjectedPrefix] at hPrefix
  choose lo hi U hRead hBase hWall using hPrefix
  let Y (T r : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (U T i).path r ω
  have hReadY (T r : ℝ≥0) (hr : r ≤ T) : Y T r =ᵐ[μ] Z r :=
    (hRead T).mono fun _ h => funext fun i => (h r hr i).1
  have hStartY (T : ℝ≥0) : ∀ᵐ ω ∂μ, ∀ i, Y T 0 ω i ∈ startSet := by
    filter_upwards [hReadY T 0 bot_le,hStart] with ω he hs i
    exact he.symm ▸ hs i
  have hLiveY (T : ℝ≥0) : ∀ᵐ ω ∂μ, ∀ r ≤ T, ∀ i, Y T r ω i ∈ I := by
    filter_upwards [hRead T,hLive] with ω he h r hr i
    change (U T i).path r ω ∈ I
    rw [(he r hr i).1]
    exact h r i
  have hLower (T : ℝ≥0) := ae_all_iff.mpr fun i => (U T i).lower_bound
  have hUpper (T : ℝ≥0) := ae_all_iff.mpr fun i => (U T i).upper_bound
  have hStrict (T : ℝ≥0) (hT : 0 < T) : ∀ᵐ ω ∂μ, Z T ω ∈ edgeStrictInterior side I := by
    have hWall' (i : Fin n) : ∀ᵐ ω ∂μ, ∀ r ≤ T,
        (if side then hi T i.succ ω r else lo T i.succ ω r) = (U T i.castSucc).path r ω := by
      filter_upwards [hWall T] with ω hw r hr
      cases dir
      · exact (hw r hr i).1
      · exact (hw r hr i).1
    have hBase' : ∀ᵐ ω ∂μ, (U T 0).path T ω ∈ Ioo (lo T 0 ω T) (hi T 0 ω T) := by
      filter_upwards [hBase T,hLower T,hUpper T] with ω hb hl hu
      exact ⟨lt_of_le_of_ne (hl 0 T le_rfl) (hb T le_rfl).1.symm,
        lt_of_le_of_ne (hu 0 T le_rfl) (hb T le_rfl).2⟩
    have hOther (i : Fin n) : ∀ᵐ ω ∂μ,
        if side then lo T i.succ ω T < (U T i.succ).path T ω
        else (U T i.succ).path T ω < hi T i.succ ω T := by
      filter_upwards [hWall T] with ω hw
      cases dir
      · exact (hw T le_rfl i).2.1
      · exact (hw T le_rfl i).2.1
    have hY := ae_edgeStrictInterior_at_positive_time_of_compactStart E regular hAnchor side hT
      (U T) startSet hCompact hInside (hStartY T) (hLiveY T) hInd hWall' hBase' hOther
    filter_upwards [hY,hReadY T T le_rfl] with ω ho he
    exact he ▸ ho
  have hWeakAll (s : ℝ≥0) : ∀ᵐ ω ∂μ, Z s ω ∈ edgeWeakInterior side I := by
    rcases eq_zero_or_pos s with rfl | hs
    · exact hWeak
    · exact (hStrict s hs).mono fun _ h => edgeStrictInterior_subset_weak side I h
  intro s T hs A hA
  rcases hs.eq_or_lt with rfl | hs
  · rw [M.identity, Measure.id_comp]
  have hOrder : ∀ᵐ ω ∂μ, ∀ r ≤ T, ∀ i : Fin n,
      0 ≤ edgeReflectionSign side * (Y T r ω i.succ - Y T r ω i.castSucc) := by
    filter_upwards [hWall T,hLower T,hUpper T] with ω hw hl hu r hr i
    cases dir
    · have h := hl i.succ r hr
      rw [(hw r hr i).1] at h
      simpa [Y,ipsEdgeSide,edgeReflectionSign] using sub_nonneg.mpr h
    · have h := hu i.succ r hr
      rw [(hw r hr i).1] at h
      simpa [Y,ipsEdgeSide,edgeReflectionSign] using neg_nonneg.mpr (sub_nonpos.mpr h)
  have hLowContact : ∀ᵐ ω ∂μ, ∀ r ≤ T, ∀ i, Y T r ω i = lo T i ω r →
      side = false ∧ ∃ j : Fin n, i = j.succ ∧ Y T r ω i = Y T r ω j.castSucc := by
    filter_upwards [hWall T,hBase T] with ω hw hb r hr i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fun h => ((hb r hr).1 h).elim
    · intro he
      cases dir
      · exact ⟨rfl,j,rfl,he.trans (hw r hr j).1⟩
      · exact ((ne_of_gt (hw r hr j).2.1) he).elim
  have hHighContact : ∀ᵐ ω ∂μ, ∀ r ≤ T, ∀ i, Y T r ω i = hi T i ω r →
      side = true ∧ ∃ j : Fin n, i = j.succ ∧ Y T r ω i = Y T r ω j.castSucc := by
    filter_upwards [hWall T,hBase T] with ω hw hb r hr i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fun h => ((hb r hr).2 h).elim
    · intro he
      cases dir
      · exact ((ne_of_lt (hw r hr j).2.1) he).elim
      · exact ⟨rfl,j,rfl,he.trans (hw r hr j).1⟩
  have hContact : ∀ᵐ ω ∂μ, ∀ r ≤ T, ∀ i,
      Y T r ω i = lo T i ω r ∨ Y T r ω i = hi T i ω r →
      ∃ j : Fin n, i = j.succ ∧ Y T r ω i = Y T r ω j.castSucc := by
    filter_upwards [hLowContact,hHighContact] with ω hl hu r hr i he
    exact he.elim (fun h => (hl r hr i h).2) (fun h => (hu r hr i h).2)
  obtain ⟨bound0,hBound0⟩ := hCompact.isBounded.subset_closedBall (0 : ℝ)
  have hBoundStart : ∀ᵐ ω ∂μ, ‖Y T 0 ω‖ ≤ max 0 bound0 := by
    filter_upwards [hStartY T] with ω hw
    apply (pi_norm_le_iff_of_nonneg (le_max_left 0 bound0)).2
    intro i
    have hi : ‖Y T 0 ω i‖ ≤ bound0 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hBound0 (hw i)
    exact hi.trans (le_max_right _ _)
  obtain ⟨mom,hMom,hDom⟩ := exists_integrable_actualEdge_norm_pow_dominator β hβ F hβa hβi
    hCross hJoint (U T) side (2*(n+1)*(n+1)) (by positivity) a₂ a₁ a₀ b₁ b₀
    (fun z hz => ((regular 0).positive z hz).le) ha hb (hLiveY T) hOrder hLowContact hHighContact _ hBoundStart
  let bound (ω : Ω) := (2 : ℝ)^(n+1) * (1 + mom ω)
  have hbnd : Integrable bound μ := ((integrable_const (1 : ℝ)).add hMom).const_mul _
  have hMoment : ∀ᵐ ω ∂μ, ∀ r ≤ T, (∏ i, edgeEvenMomentTest n (Y T r ω i)) ≤ bound ω := by
    filter_upwards [hDom] with ω h r hr
    exact (edgeEvenMomentTest_product_le (Y T r ω)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (h r hr)) (by positivity))
  have hEarlier : ∀ᵐ ω ∂μ, Y T s ω ∈ edgeWeakInterior side I := by
    filter_upwards [hWeakAll s,hReadY T s hs.le] with ω h he
    exact he.symm ▸ h
  have hObs : ∀ᵐ ω ∂μ, Y T T ω ∈ edgeStrictInterior side I := by
    filter_upwards [hStrict T (bot_le.trans_lt hs),hReadY T T le_rfl] with ω h he
    exact he.symm ▸ h
  have hMass (w : GTPhysicalRow n) (hw : w ∈ edgeWeakInterior side I) :
      edgeKernel ((T : ℝ)-s) w univ = 1 := by
    rw [← hM s T hs w hw]
    exact measure_univ
  have hTrans := actualEdgeDeterminant_earlier_event_of_prefix_of_compactStart b families dual
    regular hNull hAnchor hScale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hLo hHi side β hβ hβa hβi
    hCross hJoint T (U T) startSet hCompact hInside (hStartY T) (hLiveY T) hContact bound hbnd hMoment
    s hs A hA hEarlier hObs (hNonneg _ (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs))) hMass
  change (μ.restrict A).map (Y T T) = edgeKernel ((T : ℝ)-s) ∘ₘ (μ.restrict A).map (Y T s) at hTrans
  rw [Measure.map_congr (ae_restrict_of_ae (hReadY T T le_rfl)),
    Measure.map_congr (ae_restrict_of_ae (hReadY T s hs.le))] at hTrans
  rw [hTrans]
  apply Measure.comp_congr
  have hSet := measurableSet_edgeWeakInterior (n := n) side (regular 0).isOpen.measurableSet
  have hLaw := (ae_map_iff ((hZA s).mono (F.le s) le_rfl).aemeasurable hSet).2
    (ae_restrict_of_ae (s := A) (hWeakAll s))
  exact hLaw.mono fun w hw => (hM s T hs w hw).symm


include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hLo hHi in
/-- Instantiate the compact-start edge transition proof on a reference
array issued from a fixed strict top row. Its weak start, interior bounds,
and initial edge law are derived from the checked Gibbs fibre. -/
theorem section6_referenceEdge_markov
    {J : Interval} (hCarrier : I = J.carrier) (hn : 0 < n)
    (x : GTInteriorRow I n)
    (K : ∀ k, MarkovTransitionFamily (GTInteriorRow I k))
    (link : ∀ k, Kernel (GTInteriorRow I (k+1)) (GTInteriorRow I k))
    [∀ k, IsMarkovKernel (link k)]
    (hLink : ∀ k (u : GTInteriorRow I (k+1)),
      Measure.map Subtype.val (link k u) = brownianMeasure u.val)
    (z : ∀ k, GTInteriorRow I k) (hI : IsOpen I)
    (ξ : ∀ k, Ω → GTInteriorRow I k) (noise : ∀ k, Ω → GTPhysicalPath k)
    (C : ℕ → MultilevelUpperCoefficients) (ref : GTReferenceFamily μ F)
    (hRef : GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z hI K link ξ noise C n n ref)
    (hProp : GTProposition31Conclusion (μ := μ) z K link n (Measure.dirac x) ref.raw
      (fun k t => ((ref k).adapted t).mono (F.le t)))
    (hSigma : ∀ k < n, (C k).σ = fun x => Real.sqrt (2*a x))
    (hEndpoints : ∀ k < n, (C k).eL = none ∧ (C k).eU = none)
    (hDomain : ∀ k < n, (C k).domain = I)
    (hDrift : ∀ i : Fin n, b i.succ = (C i.val).b)
    (hBottom : ∀ T : ℝ≥0, Nonempty (GTSuppliedBottomPrefix μ (B 0 0) (hB 0 0) F (hBa 0 0) (hind 0 0)
      a (b 0) (ref 0).path (ref 0).lowerPush (ref 0).upperPush (fun _ => T)))
    (hInd : ∀ i : Fin n, IndepFun (fun ω r => edgeDriver i.succ r ω)
      (fun ω r => edgeDriver i.castSucc r ω) μ)
    (hCross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => edgeDriver i t ω - edgeDriver i s ω)
        (fun ω => edgeDriver j t ω - edgeDriver j s ω) μ)
    (hJoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (edgeDriver i t ω - edgeDriver i s ω,
        edgeDriver j t ω - edgeDriver j s ω)) inferInstance) (F s) μ)
    (M : MarkovTransitionFamily (GTPhysicalRow n))
    (hM : ∀ s t, s < t → ∀ w ∈ edgeWeakInterior side I,
      M.kernel s t w = edgeKernel ((t : ℝ) - s) w)
    (hNonneg : ∀ t > (0 : ℝ), ∀ w ∈ edgeWeakInterior side I, ∀ y ∈ edgeStrictInterior side I,
      0 ≤ edgeDeterminant edgeEntry t w y) :
    HasMarkovFiniteDimensionalLaws μ
      (fun t ω => section6EdgeProjection dir n (ref.raw n t ω, lowerRowsAt ref.raw t n ω))
      (section6EdgeLink (lowerRowsLink link n) dir x) M ∧
    ∀ t, (section6EdgeLink (lowerRowsLink link n) dir ∘ₖ (K n).kernel 0 t) x =
      (M.kernel 0 t ∘ₖ section6EdgeLink (lowerRowsLink link n) dir) x := by
  subst I
  obtain ⟨hInit,hWeak,hRange⟩ := section6_referenceEdge_initial x K link hLink z ref hProp dir
  have hW : ∀ᵐ ω ∂μ, (fun i : Fin (n+1) => section6RowCorner dir i.val (ref.raw i.val 0 ω)) ∈
      edgeWeakInterior side J.carrier := by
    rw [ipsEdgeWeakInterior_eq]
    exact hWeak
  have hStartSet : Icc (x.val 0) (x.val (Fin.last n)) ⊆ J.carrier :=
    J.convex_carrier.ordConnected.out (x.property.2 _) (x.property.2 _)
  have hLaws := section6_projectedEdge_markov_of_compactStart b dir families dual regular hNull
    hAnchor hScale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hLo hHi ref.raw ref.lowerPush ref.upperPush
    (fun k => (ref k).adapted)
    (fun T => section6_referenceProjectedPrefix hRef hSigma hEndpoints b rfl hDrift dir T (hBottom T))
    (section6_referenceEdge_interior hRef hn hDomain dir)
    _ isCompact_Icc hStartSet hRange hW hInd hCross hJoint M hM hNonneg
  have hZ : (fun (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) =>
      section6RowCorner dir i.val (ref.raw i.val t ω)) =
        (fun t ω => section6EdgeProjection dir n (ref.raw n t ω, lowerRowsAt ref.raw t n ω)) :=
    funext fun t => funext fun ω => funext fun i =>
      (section6EdgeProjection_lowerRowsAt dir ref.raw t ω n i).symm
  dsimp only at hLaws hInit
  rw [hInit, hZ] at hLaws
  exact ⟨hLaws, section6_proposition65_apply_of_proposition31 μ x z K link ref.raw _ hProp dir M hLaws⟩

/-- The exact rank-dependent coefficient package required by the
nonregular multilevel source construction. The quadratic noise witness is
the checked Yamada–Watanabe modulus exposed by the patch. -/
theorem section6_rankCoefficients_of_standing {J : Interval} {D : Coefficients} {N : ℕ}
    (h : Standing J D N) {c k : ℝ} (hc : c ∈ J.carrier) (hk : 0 < k) :
    ∃ C : Fin N → MultilevelUpperCoefficients,
      (∀ i, (C i).σ = (fun x => Real.sqrt (2*D.a x)) ∧
        (C i).b = (D.atLevel N (i.val+1)).b ∧ (C i).domain = J.carrier ∧
        (C i).eL = none ∧ (C i).eU = none) ∧
      ∀ i, Nonempty (GTSourceRowRegularity J.carrier (C i)) := by
  obtain ⟨K,hNoise⟩ := edge_sqrt_quadratic_yw
    (q := fun x => 2*D.a x) (I := J.carrier) (2*D.a₂) (2*D.a₁) (2*D.a₀)
    (fun x _ => by unfold Coefficients.a; ring)
    (fun x hx => mul_nonneg (by norm_num) (h.1 x hx).le)
  refine ⟨fun i => section6IPSUpperCoefficients J (D.atLevel N (i.val+1))
    (fun x => x + x ^ 2) edgeQuadraticYWModulus K hNoise, ?_,?_⟩
  · intro i
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · intro i
    exact ⟨section6IPSRowRegularity_of_standing h i c k hc hk
      (fun x => x + x ^ 2) edgeQuadraticYWModulus K hNoise⟩

end ExactSolIPS.Reuse
