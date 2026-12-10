module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeChainTransition
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeMarkovFamily
public import InterlacingDiffusions.Stochastic.RandomInitialLowerMarkov

/-! Time-homogeneous Markov transitions for the edge SDER. -/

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
  (regular : ∀ i, ScalarDiffusionRegularOn a (d i) I)
  {anchor : ℝ} (E : ScalarInteriorExhaustion I anchor) (hanchor : anchor ∈ I)
  (hInd : ∀ i : Fin n, IndepFun (fun sample r => B i.succ r sample)
    (fun sample r => B i.castSucc r sample) P)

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

include hInd dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU hcross hjoint in
set_option maxHeartbeats 1600000 in
/-- The two determinants give a time-homogeneous Markov family and the
conditional transitions of every actual edge chain with a deterministic
weak start. Testing the conditional law on the unweighted earlier event
proves Chapman–Kolmogorov using the chains constructed for all weak starts. -/
theorem exists_actualEdgeChain_markovFamily (side : Bool)
    (hExists : ∀ x ∈ edgeWeakInterior side I,
      Nonempty (ActualEdgeChain hB hBa hind I a d side (fun _ => x))) :
    let G (t : ℝ≥0) := actualEdgeTransitionKernel d families regular hNull hanchor hscale side t
    ∃ M : MarkovTransitionFamily (Fin (n+1) → ℝ),
      (∀ s t : ℝ≥0, s < t → ∀ x ∈ edgeWeakInterior side I, M.kernel s t x = G (t-s) x) ∧
      ∀ x ∈ edgeWeakInterior side I, ∀ W : ActualEdgeChain hB hBa hind I a d side (fun _ => x),
        HasNaturalMarkovProperty P W.path (fun t => (W.adapted t).mono (ℱ.le t)) M ∧
        ∀ s t : ℝ≥0, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
          (P.restrict A).map (W.path t) = M.kernel s t ∘ₘ (P.restrict A).map (W.path s) := by
  classical
  let D := edgeWeakInterior (n := n) side I
  let G (t : ℝ≥0) := actualEdgeTransitionKernel d families regular hNull hanchor hscale side t
  let q := edgeDeterminant (fun i => edgeScalarEntryBySide side I
    (actualEdgeRankDensity d families regular hNull hanchor hscale i))
  have hD : MeasurableSet D := measurableSet_edgeWeakInterior side (regular 0).isOpen.measurableSet
  have hRow (x : Fin (n+1) → ℝ) (hx : x ∈ D)
      (W : ActualEdgeChain hB hBa hind I a d side (fun _ => x)) (t : ℝ≥0) (ht : 0 < t) :
      (∀ y ∈ edgeStrictInterior side I, 0 ≤ q t x y) ∧ Measure.map (W.path t) P = G t x := by
    obtain ⟨hp,hm⟩ := W.determinant_law regular E hanchor hx.1 hInd families dual hNull hscale
      a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU hcross hjoint t ht
    rw [show G t x = _ from actualEdgeTransitionKernel_apply d families dual regular hNull hanchor hscale
      a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side (NNReal.coe_pos.mpr ht) x hx]
    exact ⟨hp,hm⟩
  have hNonneg (t : ℝ≥0) (ht : 0 < t) (x : Fin (n+1) → ℝ) (hx : x ∈ D) :
      ∀ y ∈ edgeStrictInterior side I, 0 ≤ q t x y := by
    obtain ⟨W⟩ := hExists x hx
    exact (hRow x hx W t ht).1
  have hMass (t : ℝ≥0) (ht : 0 < t) (x : Fin (n+1) → ℝ) (hx : x ∈ D) : G t x univ = 1 := by
    obtain ⟨W⟩ := hExists x hx
    rw [← (hRow x hx W t ht).2,Measure.map_apply ((W.adapted t).mono (ℱ.le t)).measurable
      MeasurableSet.univ,preimage_univ,measure_univ]
  have hAt (x : Fin (n+1) → ℝ) (hx : x ∈ D)
      (W : ActualEdgeChain hB hBa hind I a d side (fun _ => x)) (t : ℝ≥0) :
      ∀ᵐ sample ∂P, W.path t sample ∈ D := by
    rcases eq_zero_or_pos t with h | h
    · subst t
      exact W.initial.mono fun _ he => he.symm ▸ hx
    · exact (W.ae_strictInterior regular E hanchor hx.1 hInd t h).mono fun _ he =>
        edgeStrictInterior_subset_weak side I he
  have hSup (t : ℝ≥0) (ht : 0 < t) (x : Fin (n+1) → ℝ) (hx : x ∈ D) :
      ∀ᵐ y ∂G t x, y ∈ D := by
    obtain ⟨W⟩ := hExists x hx
    rw [← (hRow x hx W t ht).2]
    exact (ae_map_iff ((W.adapted t).mono (ℱ.le t)).measurable.aemeasurable hD).2 (hAt x hx W t)
  have hStep (x : Fin (n+1) → ℝ) (hx : x ∈ D)
      (W : ActualEdgeChain hB hBa hind I a d side (fun _ => x))
      (s t : ℝ≥0) (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      (P.restrict A).map (W.path t) = G (t-s) ∘ₘ (P.restrict A).map (W.path s) := by
    have hLag : 0 < t-s := tsub_pos_of_lt hst
    have h := W.determinant_earlier_event regular E hanchor hInd families dual hNull hscale
      a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU hcross hjoint hx hst A hA
      (by simpa only [NNReal.coe_sub hst.le] using hNonneg (t-s) hLag)
      (by simpa only [G,NNReal.coe_sub hst.le] using hMass (t-s) hLag)
    simpa only [G,NNReal.coe_sub hst.le] using h
  have hComp (s : ℝ≥0) (hs : 0 < s) (t : ℝ≥0) (ht : 0 < t) (x : Fin (n+1) → ℝ) (hx : x ∈ D) :
      (G t ∘ₖ G s) x = G (s+t) x := by
    obtain ⟨W⟩ := hExists x hx
    have h := hStep x hx W s (s+t) (lt_add_of_pos_right s ht) univ MeasurableSet.univ
    rw [Measure.restrict_univ,(hRow x hx W _ (add_pos hs ht)).2,(hRow x hx W _ hs).2,
      add_tsub_cancel_left] at h
    exact h.symm
  let M := completedEdgeMarkovFamily G hD hMass hSup hComp
  refine ⟨M,fun s t hst x hx => completedEdgeTimeKernel_apply (tsub_pos_of_lt hst) hx,?_⟩
  intro x hx W
  have hAdapt (t : ℝ≥0) : Measurable[ℱ t] (W.path t) := (W.adapted t).measurable
  have hFull (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      (P.restrict A).map (W.path t) = M.kernel s t ∘ₘ (P.restrict A).map (W.path s) := by
    rcases hst.eq_or_lt with he | hs
    · subst t
      rw [M.identity,Measure.id_comp]
    have hμ : ∀ᵐ y ∂(P.restrict A).map (W.path s), y ∈ D :=
      (ae_map_iff ((W.adapted s).mono (ℱ.le s)).measurable.aemeasurable hD).2
        (ae_restrict_of_ae (hAt x hx W s))
    exact (hStep x hx W s t hs A hA).trans
      (completedEdgeTimeKernel_comp_measure (K := G) (hD := hD) (tsub_pos_of_lt hs) hμ).symm
  exact ⟨hasNaturalMarkovProperty_of_earlier_event P ℱ W.path _ hAdapt M hFull,hFull⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
