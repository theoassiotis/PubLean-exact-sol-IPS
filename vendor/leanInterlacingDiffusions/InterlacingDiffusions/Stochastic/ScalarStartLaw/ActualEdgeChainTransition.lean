module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeChainLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeChainMoments
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeConditionalLaw

/-! Both edge determinant laws and the earlier-filtration transition identity on the constructed paths. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {I : Set ℝ} {a : ℝ → ℝ} {d : Fin (n+1) → ℝ → ℝ}
  {side : Bool} {x : Fin (n+1) → ℝ}
  (W : ActualEdgeChain hB hBa hind I a d side (fun _ => x))
  (regular : ∀ i, ScalarDiffusionRegularOn a (d i) I)
  {anchor : ℝ} (E : ScalarInteriorExhaustion I anchor) (hanchor : anchor ∈ I)
  (hx : ∀ i, x i ∈ I)
  (hInd : ∀ i : Fin n, IndepFun (fun sample r => B i.succ r sample)
    (fun sample r => B i.castSucc r sample) P)

namespace ActualEdgeChain

variable {B₀ : ℝ≥0 → Ω → ℝ} {hB₀ : IsBrownianReal B₀ P}
  {hB₀a : StronglyAdapted ℱ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ s) P}
  (families : ∀ i, LifetimeScalarKernelFamily a (d i) E hB₀ ℱ hB₀a hind₀)
  (dual : ∀ i : Fin n,
    LifetimeScalarKernelFamily a (fun z => deriv a z - d i.succ z) E hB₀ ℱ hB₀a hind₀)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  {scale : ℝ} (hscale : 0 < scale)
  (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
  (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
  (hb : ∀ i, ∀ z ∈ I, d i z = b₁ i*z+b₀ i)
  (hAdj : ∀ i : Fin n, d i.castSucc = fun z => deriv a z + d i.succ z)
  (v : I)
  (hL : ∀ i : Fin n, scalarFellerLowerSigma a (d i.succ) I anchor scale v.val = ⊤)
  (hU : ∀ i : Fin n, scalarFellerUpperSigma a (d i.succ) I anchor scale v.val = ⊤)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω,B j t ω - B j s ω)) inferInstance) (ℱ s) P)

local notation "q" => edgeDeterminant (fun i => edgeScalarEntryBySide side I
  (actualEdgeRankDensity d families regular hNull hanchor hscale i))

local notation "K" => actualEdgeTransitionKernel d families regular hNull hanchor hscale side

include hx hInd dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU hcross hjoint in
/-- The actual interior SDER at a deterministic weakly ordered start has
the literal fixed-time determinant, with its polynomial path bound proved. -/
theorem determinant_law (T : ℝ≥0) (hT : 0 < T) :
    (∀ y ∈ edgeStrictInterior side I, 0 ≤ q T x y) ∧
      Measure.map (W.path T) P = (volume.restrict (edgeStrictInterior side I)).withDensity
        (fun y => ENNReal.ofReal (q T x y)) := by
  obtain ⟨bound,hBound,hMoment⟩ := W.exists_integrable_edgeEvenMomentEnvelope hcross hjoint a₂ a₁ a₀
    b₁ b₀ (fun z hz => ((regular 0).positive z hz).le) ha hb ‖x‖ (Eventually.of_forall fun _ => le_rfl) T
  exact W.determinant_law_of_pathMoment regular E hanchor hx hInd families dual hNull hscale
    a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU hcross hjoint T hT bound hBound hMoment

include hInd dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU hcross hjoint in
set_option maxHeartbeats 1400000 in
/-- The determinant transition identity for the original chain on each
event of the earlier filtration. The source assembly supplies the
nonnegative mass-one rows using the fixed-time law for each weak start. -/
theorem determinant_earlier_event (hxw : x ∈ edgeWeakInterior side I)
    {s T : ℝ≥0} (hs : s < T) (A : Set Ω) (hA : MeasurableSet[ℱ s] A)
    (hNonneg : ∀ w ∈ edgeWeakInterior side I, ∀ y ∈ edgeStrictInterior side I,
      0 ≤ q ((T : ℝ) - s) w y)
    (hMass : ∀ w ∈ edgeWeakInterior side I, K ((T : ℝ) - s) w univ = 1) :
    (P.restrict A).map (W.path T) = K ((T : ℝ) - s) ∘ₘ (P.restrict A).map (W.path s) := by
  obtain ⟨Q⟩ := W.finitePrefix (fun _ => T)
  have hT : 0 < T := bot_le.trans_lt hs
  have hStart : ∀ᵐ ω ∂P, ∀ i, (Q.equation i).path 0 ω = x i := by
    filter_upwards [Q.path_eq,W.initial] with ω he hi i
    exact (he 0 zero_le i).trans (congrFun hi i)
  have hRange : ∀ᵐ ω ∂P, ∀ r ≤ T, ∀ i, (Q.equation i).path r ω ∈ I := by
    filter_upwards [Q.path_eq,W.interior] with ω he hI r hr i
    rw [he r hr i]
    exact hI r i
  obtain ⟨bound,hBound,hMoment⟩ := Q.exists_integrable_edgeEvenMomentEnvelope hcross hjoint a₂ a₁ a₀
    b₁ b₀ (fun z hz => ((regular 0).positive z hz).le) ha hb
    (W.interior.mono fun _ h r _ => h r) ‖x‖ (W.initial.mono fun _ he => by rw [he])
  have hObs : ∀ᵐ ω ∂P, (fun i => (Q.equation i).path T ω) ∈ edgeStrictInterior side I := by
    filter_upwards [W.ae_strictInterior regular E hanchor hxw.1 hInd T hT,Q.path_eq] with ω ho he
    simpa only [he T le_rfl] using ho
  have hEarlierW : ∀ᵐ ω ∂P, W.path s ω ∈ edgeWeakInterior side I := by
    rcases eq_zero_or_pos s with h | h
    · subst s
      exact W.initial.mono fun _ he => he.symm ▸ hxw
    · exact (W.ae_strictInterior regular E hanchor hxw.1 hInd s h).mono fun _ ho => edgeStrictInterior_subset_weak side I ho
  have hEarlier : ∀ᵐ ω ∂P, (fun i => (Q.equation i).path s ω) ∈ edgeWeakInterior side I := by
    filter_upwards [hEarlierW,Q.path_eq] with ω ho he
    simpa only [he s hs.le] using ho
  have h := actualEdgeDeterminant_earlier_event_of_prefix d families dual regular hNull hanchor hscale
    a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side B hB hBa hind hcross hjoint T Q.equation x hxw.1
    hStart hRange Q.predecessor_contact bound hBound hMoment s hs A hA hEarlier hObs hNonneg hMass
  have hEq (r : ℝ≥0) (hr : r ≤ T) : (fun ω i => (Q.equation i).path r ω) =ᵐ[P.restrict A] W.path r :=
    ae_restrict_of_ae <| Q.path_eq.mono fun _ he => funext (he r hr)
  simpa only [Measure.map_congr (hEq T le_rfl),Measure.map_congr (hEq s hs.le)] using h

end ActualEdgeChain
end InterlacingDiffusions.Stochastic.ScalarStartLaw
