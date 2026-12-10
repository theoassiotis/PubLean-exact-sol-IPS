module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeChain
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeObservation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeTransitionLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeBoundedMoment

/-! Read the strict observation and the determinant law on the recursively
constructed chain via its actual original-driver equations. -/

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

include regular E hanchor hx hInd in
/-- The original predecessor walls entail a strict edge chamber at
any positive deterministic time, including from a weakly ordered start. -/
theorem ae_strictInterior (T : ℝ≥0) (hT : 0 < T) :
    ∀ᵐ ω ∂P, W.path T ω ∈ edgeStrictInterior side I := by
  obtain ⟨Q⟩ := W.finitePrefix (fun _ => T)
  have hStart : ∀ᵐ ω ∂P, ∀ i, (Q.equation i).path 0 ω = x i := by
    filter_upwards [Q.path_eq,W.initial] with ω he hi i
    exact (he 0 zero_le i).trans (congrFun hi i)
  have hRange : ∀ᵐ ω ∂P, ∀ r ≤ T, ∀ i, (Q.equation i).path r ω ∈ I := by
    filter_upwards [Q.path_eq,W.interior] with ω he hI r hr i
    rw [he r hr i]
    exact hI r i
  have hWall (i : Fin n) : ∀ᵐ ω ∂P, ∀ r ≤ T,
      (if side then Q.upper i.succ ω r else Q.lower i.succ ω r) = (Q.equation i.castSucc).path r ω := by
    filter_upwards [Q.path_eq,Q.successor_walls] with ω he hw r hr
    exact ((hw r hr i).1).trans (he r hr i.castSucc).symm
  have hBase : ∀ᵐ ω ∂P, (Q.equation 0).path T ω ∈ Ioo (Q.lower 0 ω T) (Q.upper 0 ω T) := by
    filter_upwards [Q.path_eq,Q.base_walls] with ω he hb
    rw [he T le_rfl 0,(hb T le_rfl).1,(hb T le_rfl).2]
    exact ⟨by linarith,by linarith⟩
  have hOther (i : Fin n) : ∀ᵐ ω ∂P,
      if side then Q.lower i.succ ω T < (Q.equation i.succ).path T ω
      else (Q.equation i.succ).path T ω < Q.upper i.succ ω T := by
    filter_upwards [Q.path_eq,Q.successor_walls] with ω he hw
    rw [he T le_rfl]
    have h := (hw T le_rfl i).2
    by_cases hs : side = false
    · simp only [hs,Bool.false_eq_true,ite_false] at h ⊢
      rw [h]
      linarith
    · have hs' := Bool.eq_true_of_not_eq_false hs
      simp only [hs',ite_true] at h ⊢
      rw [h]
      linarith
  have h := ae_edgeStrictInterior_at_positive_time E regular hanchor side hT Q.equation x hx
    hStart hRange hInd hWall hBase hOther
  filter_upwards [h,Q.path_eq] with ω hobs he
  exact (funext (he T le_rfl)) ▸ hobs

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

include hx hInd dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU hcross hjoint in
set_option maxHeartbeats 1500000 in
/-- Fixed-time determinant readout for the constructed chain. Only its
integrable spatial path envelope remains as a separate input. -/
theorem determinant_law_of_pathMoment (T : ℝ≥0) (hT : 0 < T)
    (bound : Ω → ℝ) (hBound : Integrable bound P)
    (hMoment : ∀ᵐ ω ∂P, ∀ r ≤ T, (∏ i, edgeEvenMomentTest n (W.path r ω i)) ≤ bound ω) :
    (∀ y ∈ edgeStrictInterior side I, 0 ≤ q T x y) ∧
      Measure.map (W.path T) P = (volume.restrict (edgeStrictInterior side I)).withDensity
        (fun y => ENNReal.ofReal (q T x y)) := by
  obtain ⟨Q⟩ := W.finitePrefix (fun _ => T)
  have hStart : ∀ᵐ ω ∂P, ∀ i, (Q.equation i).path 0 ω = x i := by
    filter_upwards [Q.path_eq,W.initial] with ω he hi i
    exact (he 0 zero_le i).trans (congrFun hi i)
  have hRange : ∀ᵐ ω ∂P, ∀ r ≤ T, ∀ i, (Q.equation i).path r ω ∈ I := by
    filter_upwards [Q.path_eq,W.interior] with ω he hI r hr i
    rw [he r hr i]
    exact hI r i
  have hEq : (fun ω i => (Q.equation i).path T ω) =ᵐ[P] W.path T :=
    Q.path_eq.mono fun _ he => funext (he T le_rfl)
  have hObs : ∀ᵐ ω ∂P, (fun i => (Q.equation i).path T ω) ∈ edgeStrictInterior side I := by
    filter_upwards [W.ae_strictInterior regular E hanchor hx hInd T hT,hEq] with ω ho he
    rw [he]
    exact ho
  have hM : ∀ᵐ ω ∂P, ∀ r ≤ T, (∏ i, edgeEvenMomentTest n ((Q.equation i).path r ω)) ≤ bound ω := by
    filter_upwards [Q.path_eq,hMoment] with ω he hm r hr
    simpa only [he r hr] using hm r hr
  obtain ⟨hp,hl⟩ := actualEdgeDeterminant_transition_measure_of_prefix d families dual regular
    hNull hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side B hB hBa hind hcross hjoint T
    Q.equation x hx hStart hRange Q.predecessor_contact bound hBound hM hT hObs
  exact ⟨hp,(Measure.map_congr hEq).symm.trans hl⟩

include hx hInd dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU hcross hjoint in
/-- On bounded state intervals, the original constructed SDER has the
fixed-time determinant density without a moment premise. -/
theorem determinant_law_of_bounded_interval {M : ℝ} (hI : ∀ z ∈ I, |z| ≤ M)
    (T : ℝ≥0) (hT : 0 < T) :
    (∀ y ∈ edgeStrictInterior side I, 0 ≤ q T x y) ∧
      Measure.map (W.path T) P = (volume.restrict (edgeStrictInterior side I)).withDensity
        (fun y => ENNReal.ofReal (q T x y)) := by
  obtain ⟨bound,hBnd,hMoment⟩ := exists_edgePathMomentBound_of_bounded_interval hI W.path T
    (W.interior.mono fun _ h r _ => h r)
  exact W.determinant_law_of_pathMoment regular E hanchor hx hInd families dual hNull hscale
    a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU hcross hjoint T hT bound hBnd hMoment

end ActualEdgeChain
end InterlacingDiffusions.Stochastic.ScalarStartLaw
