module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayConstruction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector

/-! The original Brownian basis viewed from a deterministic time. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory MeasurableSpace ProbabilityTheory
open scoped NNReal ProbabilityTheory
open InterlacingDiffusions.Multilevel

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}

/-- The same filtration, looked at from the deterministic clock `s`. -/
def brownianGTShiftFiltration (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) : Filtration ℝ≥0 mΩ :=
  stoppedShiftFiltration ℱ (fun _ => s) (isStoppingTime_const ℱ s)

@[simp] theorem brownianGTShiftFiltration_apply (ℱ : Filtration ℝ≥0 mΩ) (s t : ℝ≥0) :
    brownianGTShiftFiltration ℱ s t = ℱ (s+t) := by
  change (isStoppingTime_nnreal_add_const
    (isStoppingTime_const ℱ s) t).measurableSpace = _
  exact IsStoppingTime.measurableSpace_const ℱ (s+t)

/-- The literal shifted increments of every supplied driver. -/
def brownianGTShiftDriver (B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ) (s : ℝ≥0)
    (n : ℕ) (i : Fin (n+1)) (t : ℝ≥0) (ω : Ω) : ℝ := B n i (s+t) ω - B n i s ω

/-- A simultaneous driver contract for a finite array on the original shifted
basis. Its entire recentered future is independent of the old past. -/
structure BrownianGTShiftedBasis (B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (N : ℕ) (s : ℝ≥0) : Prop where
  brownian : ∀ n i, IsBrownianReal (brownianGTShiftDriver B s n i) μ
  adapted : ∀ n i, StronglyAdapted (brownianGTShiftFiltration ℱ s) (brownianGTShiftDriver B s n i)
  increment_indep : ∀ n i u v, u ≤ v →
    Indep (MeasurableSpace.comap (fun ω => brownianGTShiftDriver B s n i v ω -
      brownianGTShiftDriver B s n i u ω) inferInstance) (brownianGTShiftFiltration ℱ s u) μ
  paths_indep : iIndepFun (fun (i : BrownianGTDriverIndex N) ω t =>
    brownianGTShiftDriver B s i.1.val i.2 t ω) μ
  future_indep : Indep (MeasurableSpace.comap (fun ω (i : BrownianGTDriverIndex N) t =>
    brownianGTShiftDriver B s i.1.val i.2 t ω) inferInstance) (ℱ s) μ
  null_initial : ∀ A : Set Ω, μ A = 0 → MeasurableSet[brownianGTShiftFiltration ℱ s 0] A

/-- Simultaneous recentering on a supplied basis with independent coordinate
paths and joint finite vector increments independent of the supplied past. -/
theorem brownianGTShiftedBasis_of_jointDrivers (N : ℕ) (s : ℝ≥0)
    (hB : ∀ n i, IsBrownianReal (B n i) μ) (hBa : ∀ n i, StronglyAdapted ℱ (B n i))
    (hind : ∀ n i u v, u ≤ v →
      Indep (MeasurableSpace.comap (fun ω => B n i v ω - B n i u ω) inferInstance) (ℱ u) μ)
    (hPaths : iIndepFun (fun (i : BrownianGTDriverIndex N) ω t => B i.1.val i.2 t ω) μ)
    (hJoint : ∀ u v, u ≤ v → Indep (MeasurableSpace.comap (fun ω (i : BrownianGTDriverIndex N) =>
      B i.1.val i.2 v ω - B i.1.val i.2 u ω) inferInstance) (ℱ u) μ)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A) :
    BrownianGTShiftedBasis B ℱ μ N s := by
  let hs := isStoppingTime_const ℱ s
  have hScalar (n : ℕ) (i : Fin (n+1)) :=
    brownianFuture_contract_of_stoppingTime (hB n i) (hBa n i) (hind n i) hNull hs
  refine ⟨fun n i => (hScalar n i).1,fun n i => (hScalar n i).2.1,
    fun n i => (hScalar n i).2.2.1,?_,?_,(hScalar 0 0).2.2.2⟩
  · exact brownianVectorFuture_iIndepFun_paths
      (fun i : BrownianGTDriverIndex N => hB i.1.val i.2)
      (fun i : BrownianGTDriverIndex N => hBa i.1.val i.2) hPaths hJoint hs
  · have hTimeFirst := brownianVectorFuture_indep_of_stoppingTime
      (fun i : BrownianGTDriverIndex N => hB i.1.val i.2)
      (fun i : BrownianGTDriverIndex N => hBa i.1.val i.2) hPaths hJoint hs
    have hTrans : Measurable (fun f : ℝ≥0 → BrownianGTDriverIndex N → ℝ => fun i t => f t i) :=
      Measurable.of_eval fun i => Measurable.of_eval fun t =>
        (measurable_pi_apply i).comp (measurable_pi_apply t)
    rw [IsStoppingTime.measurableSpace_const] at hTimeFirst
    exact indep_of_indep_of_le_left hTimeFirst (MeasurableSpace.comap_le_comap_of_eq_comp _ hTrans rfl)

omit [IsProbabilityMeasure μ] in
/-- Any earlier measurable start is independent of the whole recentered
finite array of future drivers. -/
theorem BrownianGTShiftedBasis.indepFun_start {N : ℕ} {s : ℝ≥0}
    (H : BrownianGTShiftedBasis B ℱ μ N s) {E : Type*} [MeasurableSpace E]
    {f : Ω → E} (hf : Measurable[ℱ s] f) :
    IndepFun f (fun ω (i : BrownianGTDriverIndex N) t =>
      brownianGTShiftDriver B s i.1.val i.2 t ω) μ :=
  (indep_of_indep_of_le_right H.future_indep (measurable_iff_comap_le.mp hf)).symm

/-- The physical coordinate readout on the completed constructed driver space. -/
def constructedBrownianGTDriver (N n : ℕ) (i : Fin (n+1)) :
    ℝ≥0 → ConstructedBrownianDriverSpace (BrownianGTDriverIndex N) → ℝ :=
  constructedBrownianDriver (BrownianGTDriverIndex N) (brownianGTDriverIndex N n i)

attribute [local instance] constructedBrownianDriverMeasure_probability in
/-- The complete restarted Brownian contract on the constructed basis
used by the coincident-start array. -/
theorem constructedBrownianGTDriver_shiftedBasis (N : ℕ) (s : ℝ≥0) :
    BrownianGTShiftedBasis (constructedBrownianGTDriver N)
      (constructedBrownianDriverFiltration (BrownianGTDriverIndex N))
      (constructedBrownianDriverMeasure (BrownianGTDriverIndex N)) N s := by
  let c := constructedBrownianDrivers_contract (BrownianGTDriverIndex N)
  have hRead (i : BrownianGTDriverIndex N) : brownianGTDriverIndex N i.1.val i.2 = i := by
    cases i with
    | mk j i => simp [brownianGTDriverIndex,Nat.le_of_lt_succ j.isLt]
  refine brownianGTShiftedBasis_of_jointDrivers N s
    (fun n i => c.1 (brownianGTDriverIndex N n i))
    (fun n i => c.2.1 (brownianGTDriverIndex N n i))
    (fun n i => c.2.2.1 (brownianGTDriverIndex N n i)) ?_ ?_ c.2.2.2.2.2
  · simpa only [constructedBrownianGTDriver,hRead] using
      constructedBrownianDrivers_iIndepFun_paths (BrownianGTDriverIndex N)
  · intro u v huv
    simpa only [constructedBrownianGTDriver,hRead] using
      constructedBrownianDrivers_vector_increment_indep (BrownianGTDriverIndex N) u v huv

end InterlacingDiffusions.Stochastic.ScalarStartLaw
