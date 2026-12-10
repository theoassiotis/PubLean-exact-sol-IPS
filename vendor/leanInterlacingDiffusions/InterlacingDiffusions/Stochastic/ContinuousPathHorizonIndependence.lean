module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizon
public import Mathlib.Probability.Independence.Basic

/-! Whole-path independence from the matched finite horizons. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory MeasurableSpace
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

section Evaluation

variable {Ω A B X Y : Type*} [MeasurableSpace Ω]
  [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  [TopologicalSpace Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
  [TopologicalSpace A] [SecondCountableTopology A] [RegularSpace A]
  [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace B] [SecondCountableTopology B] [RegularSpace B]
  [MeasurableSpace B] [BorelSpace B]

/-- A continuous-path observable and its family of evaluations generate
the same sigma algebra. -/
theorem comap_continuousMap_eq_comap_evaluations (F : Ω → C(X, A)) :
    MeasurableSpace.comap F inferInstance =
      MeasurableSpace.comap (fun ω t => F ω t) inferInstance := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval (X := X) (Y := A),
    MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_process_pi (fun t ω => F ω t)]
  simp only [MeasurableSpace.comap_comp,Function.comp_def]

/-- Independence of continuous-path maps is exactly independence of
their full evaluation families. -/
theorem indepFun_continuousMap_iff_evaluations (P : Measure Ω)
    (F : Ω → C(X, A)) (G : Ω → C(Y, B)) :
    IndepFun F G P ↔ IndepFun (fun ω t => F ω t) (fun ω t => G ω t) P := by
  change Indep (.comap F inferInstance) (.comap G inferInstance) P ↔
    Indep (.comap (fun ω t => F ω t) inferInstance) (.comap (fun ω t => G ω t) inferInstance) P
  rw [comap_continuousMap_eq_comap_evaluations F,comap_continuousMap_eq_comap_evaluations G]

/-- The family version of the equality between continuous-path independence
and independence of all evaluation families. -/
theorem iIndepFun_continuousMap_iff_evaluations {ι : Type*} (P : Measure Ω)
    (F : ι → Ω → C(X, A)) :
    iIndepFun F P ↔ iIndepFun (fun i ω t => F i ω t) P := by
  rw [iIndepFun_iff_iIndep inferInstance F P,
    iIndepFun_iff_iIndep inferInstance (fun i ω t => F i ω t) P]
  simp only [comap_continuousMap_eq_comap_evaluations]

end Evaluation

section Horizon

variable {Ω A B : Type*} [MeasurableSpace Ω]
  [MetricSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  [MetricSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]

/-- Horizon restrictions generate the entire sigma algebra of a continuous
path observable. -/
theorem comap_eq_iSup_restrict (F : Ω → C(ℝ≥0, A)) :
    MeasurableSpace.comap F inferInstance =
      ⨆ n : ℕ, MeasurableSpace.comap (restrict n ∘ F) inferInstance := by
  apply le_antisymm
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval (X := ℝ≥0) (Y := A),
      MeasurableSpace.comap_iSup]
    apply iSup_le
    intro t
    obtain ⟨n,ht⟩ := exists_nat_ge t
    rw [MeasurableSpace.comap_comp]
    let u : Iic (n : ℝ≥0) := ⟨t,ht⟩
    have hLe : MeasurableSpace.comap (fun ω => F ω t) inferInstance ≤
        MeasurableSpace.comap (restrict n ∘ F) inferInstance :=
      MeasurableSpace.comap_le_comap_of_eq_comp (fun f : Segment A n => f u)
        (ContinuousMap.measurable_eval u) rfl
    exact hLe.trans (le_iSup (fun k => MeasurableSpace.comap (restrict k ∘ F) inferInstance) n)
  · apply iSup_le
    intro n
    exact MeasurableSpace.comap_le_comap_of_eq_comp (restrict n) (measurable_restrict n) rfl

/-- Independence of matching integer-horizon restrictions implies
independence of the two full continuous path observables. -/
theorem indepFun_of_indep_restrictions (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → C(ℝ≥0, A)) (G : Ω → C(ℝ≥0, B))
    (hF : Measurable F) (hG : Measurable G)
    (h : ∀ n, IndepFun (restrict n ∘ F) (restrict n ∘ G) P) : IndepFun F G P := by
  let mF (n : ℕ) := MeasurableSpace.comap (restrict n ∘ F) inferInstance
  let mG (n : ℕ) := MeasurableSpace.comap (restrict n ∘ G) inferInstance
  have hf (n : ℕ) : mF n ≤ (inferInstance : MeasurableSpace Ω) :=
    ((measurable_restrict n).comp hF).comap_le
  have hg (n : ℕ) : mG n ≤ (inferInstance : MeasurableSpace Ω) :=
    ((measurable_restrict n).comp hG).comap_le
  have hmF : Monotone mF := fun _ _ hmn =>
    MeasurableSpace.comap_le_comap_of_eq_comp (truncate hmn) (measurable_truncate hmn)
      (funext fun ω => (truncate_restrict hmn (F ω)).symm)
  have hmG : Monotone mG := fun _ _ hmn =>
    MeasurableSpace.comap_le_comap_of_eq_comp (truncate hmn) (measurable_truncate hmn)
      (funext fun ω => (truncate_restrict hmn (G ω)).symm)
  have hBoth (m n : ℕ) : Indep (mF m) (mG n) P :=
    indep_of_indep_of_le_left
      (indep_of_indep_of_le_right (h (max m n)) (hmG (le_max_right m n))) (hmF (le_max_left m n))
  have hFAll (n : ℕ) : Indep (⨆ m, mF m) (mG n) P :=
    indep_iSup_of_monotone (fun m => hBoth m n) hf (hg n) hmF
  have hFG : Indep (⨆ m, mF m) (⨆ n, mG n) P :=
    (indep_iSup_of_monotone (fun n => (hFAll n).symm) hg (iSup_le hf) hmG).symm
  change Indep (.comap F inferInstance) (.comap G inferInstance) P
  rw [comap_eq_iSup_restrict,comap_eq_iSup_restrict]
  exact hFG

variable [Nonempty A]

/-- Mutual independence of the full paths of a finite driver vector
follows from mutual independence of the matching integer restrictions. -/
theorem iIndepFun_of_indep_restrictions {ι : Type*} [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ι → Ω → C(ℝ≥0, A)) (hF : ∀ i, Measurable (F i))
    (h : ∀ n, iIndepFun (fun i => restrict n ∘ F i) P) : iIndepFun F P := by
  let joint (ω : Ω) (i : ι) := F i ω
  have hjoint : Measurable joint := Measurable.of_eval hF
  let J := P.map joint
  let B := Measure.pi (fun i => P.map (F i))
  let zip (f : ι → C(ℝ≥0, A)) : C(ℝ≥0, ι → A) := ContinuousMap.pi f
  let unzip (f : C(ℝ≥0, ι → A)) (i : ι) : C(ℝ≥0, A) := (ContinuousMap.eval i).comp f
  let zipN (n : ℕ) (f : ι → Segment A n) : Segment (ι → A) n := ContinuousMap.pi f
  let r (n : ℕ) (f : ι → C(ℝ≥0, A)) (i : ι) := restrict n (f i)
  have hZip : Measurable zip := ContinuousMap.measurable_iff_eval.2 fun t =>
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  have hUnzip : Measurable unzip := Measurable.of_eval fun i =>
    ContinuousMap.measurable_iff_eval.2 fun t =>
      (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t)
  have hZipN (n : ℕ) : Measurable (zipN n) := by
    letI : CompactSpace (Iic (n : ℝ≥0)) := isCompact_iff_compactSpace.mp (isCompact_horizon n)
    exact ContinuousMap.measurable_iff_eval.2 fun t =>
      Measurable.of_eval fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  have hr (n : ℕ) : Measurable (r n) :=
    Measurable.of_eval fun i => (measurable_restrict n).comp (measurable_pi_apply i)
  have hR (n : ℕ) : J.map (r n) = B.map (r n) := by
    dsimp only [J,B]
    rw [Measure.map_map (hr n) hjoint]
    have h₁ := (h n).map_fun_eq_pi_map
      (fun i => ((measurable_restrict n).comp (hF i)).aemeasurable)
    have h₂ := Measure.pi_map_pi (μ := fun i => P.map (F i))
      (fun (_ : ι) => (measurable_restrict n).aemeasurable)
    calc
      P.map (r n ∘ joint) = Measure.pi (fun i => P.map (restrict n ∘ F i)) := h₁
      _ = Measure.pi (fun i => (P.map (F i)).map (restrict n)) := by
        simp_rw [Measure.map_map (measurable_restrict n) (hF _)]
      _ = (Measure.pi (fun i => P.map (F i))).map (r n) := h₂.symm
  have hProj (Q : Measure (ι → C(ℝ≥0, A))) (n : ℕ) :
      (Q.map zip).map (restrict n) = (Q.map (r n)).map (zipN n) := by
    rw [Measure.map_map (measurable_restrict n) hZip,Measure.map_map (hZipN n) (hr n)]
    rfl
  letI : IsFiniteMeasure (J.map zip) := by dsimp [J]; infer_instance
  have hEq : J.map zip = B.map zip :=
    measure_eq_of_restrict_eq _ _ fun n => by rw [hProj,hProj,hR]
  have hBack : J = B := by
    have hu : unzip ∘ zip = id := by
      funext f i
      ext t
      rfl
    have he := congrArg (fun Q : Measure C(ℝ≥0, ι → A) => Q.map unzip) hEq
    simpa only [Measure.map_map hUnzip hZip,hu,Measure.map_id] using he
  exact (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hF i).aemeasurable)).2 hBack

end Horizon

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
