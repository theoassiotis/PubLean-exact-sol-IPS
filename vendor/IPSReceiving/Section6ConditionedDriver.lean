import Section6CanonicalEdgeDrivers
import InterlacingDiffusions.Stochastic.FiniteIndependentBrownianComplete
import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobCanonicalPrefix
import Mathlib.Probability.ConditionalProbability

/-! The Brownian and independence contracts survive conditioning on a
time-zero event of positive probability. Conditioning changes the initial distribution. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal ProbabilityTheory

namespace ExactSolIPS.Reuse

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {E : Set Ω}

/-- A sub-sigma-field independent of the conditioning event has its
original law under the normalized restriction. -/
theorem section6Conditioned_measure_eq_of_indep
    {mLeft mRight : MeasurableSpace Ω} (hInd : Indep mLeft mRight P)
    (hE : @MeasurableSet Ω mΩ E) (hEr : MeasurableSet[mRight] E) (hPE : P E ≠ 0)
    {A : Set Ω} (hA : MeasurableSet[mLeft] A) :
    P[|E] A = P A := by
  rw [cond_apply (m := mΩ) hE, inter_comm, (Indep_iff _ _ _).mp hInd A E hA hEr]
  calc
    (P E)⁻¹ * (P A * P E) = P A * ((P E)⁻¹ * P E) := by ac_rfl
    _ = P A := by rw [ENNReal.inv_mul_cancel hPE (measure_ne_top P E), mul_one]

/-- Conditioning on a measurable event of the right sigma-field
preserves independence from the left sigma-field. -/
theorem section6Conditioned_indep_of_right_event
    {mLeft mRight : MeasurableSpace Ω} (hInd : Indep mLeft mRight P)
    (hE : @MeasurableSet Ω mΩ E) (hEr : MeasurableSet[mRight] E) (hPE : P E ≠ 0) :
    Indep mLeft mRight P[|E] := by
  apply (Indep_iff _ _ _).mpr
  intro A B hA hB
  calc
    P[|E] (A ∩ B) = (P E)⁻¹ * P (A ∩ (E ∩ B)) := by
      rw [cond_apply (m := mΩ) hE]
      congr 2
      ext ω
      simp only [mem_inter_iff]
      tauto
    _ = (P E)⁻¹ * (P A * P (E ∩ B)) := by
      rw [(Indep_iff _ _ _).mp hInd A (E ∩ B) hA (hEr.inter hB)]
    _ = P[|E] A * P[|E] B := by
      rw [section6Conditioned_measure_eq_of_indep hInd hE hEr hPE hA, cond_apply (m := mΩ) hE P B]
      ac_rfl

/-- Every measurable observation of an independent noise vector keeps
its original distribution under conditioning. -/
theorem section6Conditioned_map_eq
    {X : Type*} [mX : MeasurableSpace X] {f : Ω → X} (hf : AEMeasurable f P)
    {mRight : MeasurableSpace Ω} (hInd : Indep (mX.comap f) mRight P)
    (hE : @MeasurableSet Ω mΩ E) (hEr : MeasurableSet[mRight] E) (hPE : P E ≠ 0) :
    @Measure.map Ω X mΩ mX f P[|E] = @Measure.map Ω X mΩ mX f P := by
  let : MeasurableSpace Ω := mΩ
  ext A hA
  rw [Measure.map_apply_of_aemeasurable (hf.mono_ac cond_absolutelyContinuous) hA,
    Measure.map_apply_of_aemeasurable hf hA]
  exact section6Conditioned_measure_eq_of_indep hInd hE hEr hPE
    (MeasurableSpace.measurableSet_comap.mpr ⟨A,hA,rfl⟩)

/-- Independence of the separate driver paths is preserved by any
conditioning event independent of the noise sigma-field containing them. -/
theorem section6Conditioned_iIndep_of_le
    {ι : Type*} {m : ι → MeasurableSpace Ω} {mNoise mRight : MeasurableSpace Ω}
    (hm : ∀ i, m i ≤ mNoise) (hInd : iIndep m P) (hNoise : Indep mNoise mRight P)
    (hE : @MeasurableSet Ω mΩ E) (hEr : MeasurableSet[mRight] E) (hPE : P E ≠ 0) :
    iIndep m P[|E] := by
  apply (iIndep_iff _ _).mpr
  intro J A hA
  have hMeasure {U : Set Ω} (hU : MeasurableSet[mNoise] U) : P[|E] U = P U :=
    section6Conditioned_measure_eq_of_indep hNoise hE hEr hPE hU
  have hInter : MeasurableSet[mNoise] (⋂ i ∈ J, A i) := by
    let : MeasurableSpace Ω := mNoise
    exact Finset.measurableSet_biInter J fun i hi => hm i _ (hA i hi)
  rw [hMeasure hInter, (iIndep_iff _ _).mp hInd J hA]
  exact Finset.prod_congr rfl fun i hi => (hMeasure (hm i _ (hA i hi))).symm

/-- A Brownian coordinate remains Brownian if the conditioning event is
independent of its path sigma-field. -/
theorem section6Conditioned_brownian
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {mRight : MeasurableSpace Ω}
    (hNoise : Indep (MeasurableSpace.comap (fun ω t => B t ω) inferInstance) mRight P)
    (hE : @MeasurableSet Ω mΩ E) (hEr : MeasurableSet[mRight] E) (hPE : P E ≠ 0) :
    IsBrownianReal B P[|E] := by
  refine ⟨⟨fun J => ?_⟩, hB.cont.filter_mono cond_absolutelyContinuous.ae_le⟩
  let f (w : ℝ≥0 → ℝ) (j : J) := w j.val
  have hf : Measurable f := Measurable.of_eval fun j => measurable_pi_apply j.val
  have hJ := hB.hasLaw J
  refine ⟨hJ.aemeasurable.mono_ac cond_absolutelyContinuous, ?_⟩
  have hIJ : Indep (MeasurableSpace.comap (fun ω => J.restrict (B · ω)) inferInstance) mRight P := by
    apply indep_of_indep_of_le_left hNoise
    change MeasurableSpace.comap (f ∘ fun ω t => B t ω) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hf.comap_le
  rw [section6Conditioned_map_eq hJ.aemeasurable hIJ hE hEr hPE]
  exact hJ.map_eq

/-- The same filtration and same increments, scalar or vector, retain
independence after conditioning on an event in its time-zero field. -/
theorem section6Conditioned_increment
    (F : Filtration ℝ≥0 mΩ) (hE₀ : MeasurableSet[F 0] E) (hPE : P E ≠ 0)
    {X : Type*} [mX : MeasurableSpace X] (s : ℝ≥0) (Y : Ω → X)
    (hY : Indep (mX.comap Y) (F s) P) :
    Indep (mX.comap Y) (F s) P[|E] :=
  section6Conditioned_indep_of_right_event hY (F.le _ _ hE₀) (F.mono bot_le _ hE₀) hPE

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Selecting a Borel subset of the initial canonical array preserves
the Brownian coordinates, their whole-path independence, and independence
of each paired increment from the filtration at the earlier time. -/
theorem section6Conditioned_canonicalDriver
    {I : Set ℝ} {n : ℕ} (m : Measure (Section6InitialArray I n)) [IsProbabilityMeasure m]
    (z : ∀ k, GTInteriorRow I k) (A : Set (Section6InitialArray I n)) (hA : MeasurableSet A)
    (hPos : section6CanonicalMeasure m {ω | ω.1 ∈ A} ≠ 0) :
    let P := section6CanonicalMeasure m
    let Q := P[|{ω | ω.1 ∈ A}]
    let F := section6CanonicalFiltration m
    let B := section6CanonicalDriver m
    IsProbabilityMeasure Q ∧
    (∀ k i, IsBrownianReal (B k i) Q) ∧
    (∀ k i, StronglyAdapted F (B k i)) ∧
    (∀ k i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B k i t ω - B k i s ω) inferInstance) (F s) Q) ∧
    (iIndepFun (fun (i : BrownianGTDriverIndex n) ω t => B i.1.val i.2 t ω) Q) ∧
    ∀ (i j : BrownianGTDriverIndex n) s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B i.1.val i.2 t ω - B i.1.val i.2 s ω,
        B j.1.val j.2 t ω - B j.1.val j.2 s ω)) inferInstance) (F s) Q := by
  intro P Q F B
  let Ω := Section6CanonicalSample m
  let X (ω : Ω) := ω.1
  let Y (ω : Ω) (i : BrownianGTDriverIndex n) (t : ℝ≥0) := B i.1.val i.2 t ω
  let mInit := MeasurableSpace.comap X inferInstance
  let mNoise := MeasurableSpace.comap Y inferInstance
  let E : Set Ω := X ⁻¹' A
  let c := section6CanonicalDriver_contract m
  let init := section6CanonicalInitial_contract m z
  have hX : Measurable[F 0] X := initialProductCompleteFiltration_initial_measurable _ _ _
  have hE₀ : MeasurableSet[F 0] E := hX hA
  have hE := F.le 0 _ hE₀
  have hEr : MeasurableSet[mInit] E := MeasurableSpace.measurableSet_comap.mpr ⟨A,hA,rfl⟩
  have hRead : (fun (ω : Ω) => (section6CanonicalInitial m z n ω,
      lowerRowsAt (fun k _ => section6CanonicalInitial m z k) 0 n ω)) = X :=
    by
      funext ω
      have hLower (r : ℕ) :
          lowerRowsAt (fun k _ => section6CanonicalInitial m z k) 0 r ω =
            lowerRowsAt (fun k _ => section6InitialRow z n k) 0 r ω.1 := by
        induction r with
        | zero => rfl
        | succ r ih => exact Prod.ext rfl ih
      rw [hLower]
      exact section6InitialRow_readout z n ω.1
  have hInit := init.2.2.2.1
  rw [hRead] at hInit
  have hNoise : Indep mNoise mInit P := (IndepFun_iff_Indep _ _ _).mp hInit.symm
  have hProj (i : BrownianGTDriverIndex n) :
      MeasurableSpace.comap (fun ω => Y ω i) inferInstance ≤ mNoise := by
    change MeasurableSpace.comap ((fun (y : BrownianGTDriverIndex n → ℝ≥0 → ℝ) => y i) ∘ Y) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le
  refine ⟨cond_isProbabilityMeasure hPos, ?_, c.2.1,
    fun k i s t hst => section6Conditioned_increment F hE₀ hPos s _ (c.2.2.1 k i s t hst), ?_, ?_⟩
  · intro k i
    let j := brownianGTDriverIndex n k i
    have hIdx : brownianGTDriverIndex n j.1.val j.2 = j := by
      obtain ⟨u,w⟩ := j
      simp [brownianGTDriverIndex,Nat.le_of_lt_succ u.isLt]
    have hEq : (fun ω t => B k i t ω) = fun ω => Y ω j := by
      funext ω t
      change constructedBrownianDriver _ j t ω.2 =
        constructedBrownianDriver _ (brownianGTDriverIndex n j.1.val j.2) t ω.2
      rw [hIdx]
    apply section6Conditioned_brownian (c.1 k i) _ hE hEr hPos
    rw [hEq]
    exact indep_of_indep_of_le_left hNoise (hProj j)
  · exact (iIndepFun_iff_iIndep _ _ _).mpr
      (section6Conditioned_iIndep_of_le hProj init.2.2.1.iIndep hNoise hE hEr hPos)
  · intro i j s t hst
    let read (v : BrownianGTDriverIndex n → ℝ) := (v i,v j)
    have hm : Measurable read := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact section6Conditioned_increment F hE₀ hPos s _
      (section6CanonicalIncrement_observation m read hm s t hst)

/-- Completing the reference probability preserves the independence of
two observations. -/
theorem section6Completion_indepFun
    {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (Q : Measure Ω) {f : Ω → X} {g : Ω → Y} (h : IndepFun f g Q) :
    IndepFun (fun (ω : NullMeasurableSpace Ω Q) => f ω) (fun ω => g ω) Q.completion :=
  (IndepFun_iff_Indep _ _ _).mpr (indep_completion Q _ _ ((IndepFun_iff_Indep _ _ _).mp h))

/-- A vector observation independent of the past remains independent
after completing the probability and augmenting the past. -/
theorem section6CompletedPrefix_indep_observation
    (Q : Measure Ω) (F : Filtration ℝ≥0 mΩ) (s : ℝ≥0)
    {X : Type*} [mX : MeasurableSpace X] (f : Ω → X)
    (hF : Indep (mX.comap f) (F s) Q) :
    Indep (mX.comap (fun (ω : NullMeasurableSpace Ω Q) => f ω))
      (completedPrefixFiltration F Q s) Q.completion :=
  indep_nullAugmentation_of_absolutelyContinuous Measure.AbsolutelyContinuous.rfl _ _
    (indep_completion Q _ _ hF)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The completed Gibbs fibre retains whole-path independence, pairwise
independence of the increments, and joint independence from the past
for the two drivers selected by each edge projection. -/
theorem section6Conditioned_canonicalEdgeCompleted
    {I : Set ℝ} {n : ℕ} (m : Measure (Section6InitialArray I n)) [IsProbabilityMeasure m]
    (z : ∀ k, GTInteriorRow I k) (A : Set (Section6InitialArray I n)) (hA : MeasurableSet A)
    (hPos : section6CanonicalMeasure m {ω | ω.1 ∈ A} ≠ 0) (d : Direction) :
    let Q := (section6CanonicalMeasure m)[|{ω | ω.1 ∈ A}]
    let F := completedPrefixFiltration (section6CanonicalFiltration m) Q
    let β (i : Fin (n+1)) (t : ℝ≥0) (ω : NullMeasurableSpace (Section6CanonicalSample m) Q) :=
      section6CanonicalDriver m i.val (section6CornerSlot d i.val) t ω
    (∀ i j, i ≠ j → IndepFun (fun ω t => β i t ω) (fun ω t => β j t ω) Q.completion) ∧
    (∀ i j, i ≠ j → ∀ s t, s ≤ t → IndepFun
      (fun ω => β i t ω - β i s ω) (fun ω => β j t ω - β j s ω) Q.completion) ∧
    ∀ i j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (β i t ω - β i s ω, β j t ω - β j s ω)) inferInstance)
      (F s) Q.completion := by
  intro Q F β
  let hRaw := section6Conditioned_canonicalDriver m z A hA hPos
  let ix := section6CornerDriverIndex (n := n) d
  have hPath (i j : Fin (n+1)) (hij : i ≠ j) :
      IndepFun (fun ω t => β i t ω) (fun ω t => β j t ω) Q.completion :=
    section6Completion_indepFun Q
      (hRaw.2.2.2.2.1.indepFun (i := ix i) (j := ix j)
        ((section6CornerDriverIndex_injective d).ne hij))
  refine ⟨hPath, ?_, ?_⟩
  · intro i j hij s t _
    let f (w : ℝ≥0 → ℝ) := w t - w s
    have hf : Measurable f := (measurable_pi_apply t).sub (measurable_pi_apply s)
    exact (hPath i j hij).comp hf hf
  · intro i j s t hst
    exact section6CompletedPrefix_indep_observation Q (section6CanonicalFiltration m) s _
      (hRaw.2.2.2.2.2 (ix i) (ix j) s t hst)

end ExactSolIPS.Reuse
