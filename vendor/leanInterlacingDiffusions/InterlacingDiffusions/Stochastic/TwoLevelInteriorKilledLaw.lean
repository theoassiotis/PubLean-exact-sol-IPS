module

public import InterlacingDiffusions.Stochastic.TwoLevelActualKilledBlock
public import InterlacingDiffusions.Stochastic.TwoLevelConditionalKilledMean
public import InterlacingDiffusions.Stochastic.TwoLevelInteriorConstruction
public import InterlacingDiffusions.Stochastic.TwoLevelWeakRank
public import InterlacingDiffusions.Stochastic.TwoLevelLiveContact
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualNonregularFellerKilledLaw

/-! Identification of the literal block kernel with the actual constructed
two-level system in the nonregular endpoint regimes. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory CompactlySupported
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.TwoLevelCompactStage
open ScalarStartLaw

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E₀ : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {nx n : ℕ} [Nonempty (Fin nx)]
  (B : (Fin nx ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {y : Fin (n+1) → ℝ} {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (B (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices (Fin nx) (Fin (n+1))) (x : Fin nx → I)
  (D : InteriorStageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) F w x)

set_option quotPrecheck false
local notation "δ" => D.delta
local notation "outer" => D.outer
local notation "inner" => D.inner
local notation "S" => D.prefixes
local notation "τ" => lifetime F w x δ outer inner S
local notation "κ" => clock F w x δ outer inner S
local notation "Z0" => ((fun i => (x i).val),y)
local notation "Zp" => (fun t ω => (path F w x δ outer S t ω,DualInterlacingClock.path F t ω))

/-- Practical exact identification input for the actual constructed
prefixes. The compact parameters use the true paired reference volume. -/
theorem InteriorStageConstruction.rankedCompactStoppedMean
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hNullY : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (hcross : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B l t ω-B l s ω) P)
    (hjoint : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B l t ω-B l s ω)) inferInstance) (ℱ s) P)
    {m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin (n+1)) :
    actualRankedCompactFellerStoppedMean F₀ G₀ R hNull hc hk P r Z0 Zp τ := by
  intro K hK hKI f _ T _ ε hε
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : IsFiniteMeasure (rankedCompactTerminalMeasure K) := rankedCompactTerminalMeasure_isFinite hK
  let ranks (i : Fin nx) (j : Fin (n+1)) :=
    flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
  have hRank : ∀ i j, ranks i j ∈ Icc 0 1 := by
    intro i j
    unfold ranks flowRankShift
    split <;> norm_num
  exact actual_killed_block_mean F₀ G₀ R hNull hc hk B hB ℱ hBa hind F w x δ outer inner S
    D.patch D.delta_pos D.gap D.x_inside D.padded D.y_inside hv hLower hUpper hNullY D.delta_limit
    D.clock_mono D.lifetime_eq hcross hjoint (rankedCompactTerminalMeasure K) ranks hRank
    (fun z i => rankedCompactTerminalCoord hKI z (r.symm (.inl i)))
    (fun z j => rankedCompactTerminalCoord hKI z (r.symm (.inr j)))
    (fun i => rankedCompactTerminalCoord_continuous hKI (r.symm (.inl i)))
    (fun j => rankedCompactTerminalCoord_continuous hKI (r.symm (.inr j)))
    (fun z => f z.val) (f.continuous.comp continuous_subtype_val)
    ((T : ℝ)+ε) T (lt_add_of_pos_right _ hε)


/-- The actual ranked compact test has zero stopped increment on every
event of the earlier filtration, after removal of the cutoffs. -/
theorem InteriorStageConstruction.rankedCompactConditionalMean
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hNullY : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (hcross : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B l t ω-B l s ω) P)
    (hjoint : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B l t ω-B l s ω)) inferInstance) (ℱ s) P)
    {m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin (n+1))
    {K : Set (Fin m → ℝ)} (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
    (f : C_c((Fin m → ℝ), ℝ)) (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (hθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let V (u : ℝ≥0) (ω : Ω) := if (u : WithTop ℝ≥0) < τ ω then
      actualRankedCompactFellerBlockTest F₀ G₀ R hNull hc hk r hKI f θ u
        (Sum.elim (Zp u ω).1 (Zp u ω).2) else 0
    Integrable (fun ω => V t ω-V s ω) P ∧ (∫ ω in A₀, V t ω-V s ω ∂P) = 0 := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : IsFiniteMeasure (rankedCompactTerminalMeasure K) := rankedCompactTerminalMeasure_isFinite hK
  let ranks (i : Fin nx) (j : Fin (n+1)) :=
    flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
  have hRank : ∀ i j, ranks i j ∈ Icc 0 1 := by
    intro i j
    unfold ranks flowRankShift
    split <;> norm_num
  exact actual_killed_block_setIntegral_increment_zero F₀ G₀ R hNull hc hk B hB ℱ hBa hind F w x δ outer inner S
    D.patch D.delta_pos D.gap D.x_inside D.padded D.y_inside hv hLower hUpper hNullY D.delta_limit
    D.clock_mono D.lifetime_eq hcross hjoint (rankedCompactTerminalMeasure K) ranks hRank
    (fun z i => rankedCompactTerminalCoord hKI z (r.symm (.inl i)))
    (fun z j => rankedCompactTerminalCoord hKI z (r.symm (.inr j)))
    (fun i => rankedCompactTerminalCoord_continuous hKI (r.symm (.inl i)))
    (fun j => rankedCompactTerminalCoord_continuous hKI (r.symm (.inr j)))
    (fun z => f z.val) (f.continuous.comp continuous_subtype_val)
    θ s t hst hθ A₀ hA₀

/-- Source geometry and fixed-time noncontact for the actual patched path.
The same proof handles the two different wall incidence conventions. -/
theorem InteriorStageConstruction.rankedKilledObservationFacts
    (R : ScalarDiffusionRegularOn a b I)
    (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    {m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin (n+1))
    (weak : Set ((Fin nx → ℝ) × (Fin (n+1) → ℝ)))
    (hWeak : ∀ (u : Fin nx → ℝ) (v : Fin (n+1) → ℝ),
      (∀ i j, w.lower i = some j → v j ≤ u i) →
      (∀ i j, w.upper i = some j → u i ≤ v j) → (u,v) ∈ weak)
    (hRank : ∀ (u : Fin nx → ℝ) (v : Fin (n+1) → ℝ),
      (∀ i j, w.lower i = some j → v j < u i) →
      (∀ i j, w.upper i = some j → u i < v j) → StrictMono (Sum.elim u v ∘ r)) :
    (∀ t : ℝ≥0, MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω}) ∧
    (∀ t, Measurable (Zp t)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → ContinuousAt (fun s => Zp s ω) t) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → Zp t ω ∈ interlacingLiveSet weak I I) ∧
    (∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ ω ∂P,
      (t.toNNReal : WithTop ℝ≥0) < τ ω →
      StrictMono (Sum.elim (Zp t.toNNReal ω).1 (Zp t.toNNReal ω).2 ∘ r)) := by
  have hX := D.patch.mono fun ω h j t ht i => (h j t ht i).1
  have hC := ae_live_pair_continuousAt_and_interior F w x δ outer inner S hX
  have hW := ae_weak_movingWalls_before_lifetime F w x δ outer inner S hX
  have hY := ae_Y_strictMono_before_lifetime F w x δ outer inner S D.delta_pos D.gap
  refine ⟨?_,?_,hC.mono (fun _ h t ht => (h t ht).1),?_,?_⟩
  · intro t
    have h := (lifetime_isStoppingTime F w x δ outer inner S) t
    simpa only [Set.compl_ofPred, not_le] using (ℱ.le t _ h).compl
  · intro t
    have h₁ := ((path_adapted F w x δ outer S t).mono (ℱ.le t)).measurable
    have h₂ := ((DualInterlacingClock.path_adapted F t).mono (ℱ.le t)).measurable
    exact h₁.prodMk h₂
  · filter_upwards [hC,hW,hY] with ω hc hw hy t ht
    exact ⟨hWeak _ _ (hw t ht).1 (hw t ht).2,hy t ht,(hc t ht).2.1,(hc t ht).2.2⟩
  · apply ae_rankStrict_of_fixed_positive_times r Zp τ
    intro t ht
    exact ae_strict_sourceRank_before_lifetime F w x δ outer inner S R D.padded D.y_inside
      D.delta_pos D.gap hInd ht (hX.mono fun _ h j => h j t) r hRank

end InterlacingDiffusions.Stochastic.TwoLevelCompactStage
