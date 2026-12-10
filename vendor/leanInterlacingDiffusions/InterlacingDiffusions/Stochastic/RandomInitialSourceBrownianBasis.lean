module

public import InterlacingDiffusions.Stochastic.FiniteIndependentBrownian
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling

/-! A common source basis from one supplied scalar Brownian motion.
Completion supplies the measurable scalar evaluations; the augmented
natural filtration supplies all initially measurable null events. The
primal and dual actual kernel families share a single spatial exhaustion.
The finite driver array uses the same scalar completed measure as its
product factors. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
namespace InterlacingDiffusions.Stochastic.RandomInitialSourceBrownianBasis

variable {Ω : Type*} [MeasurableSpace Ω]
  (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)

abbrev ScalarSample := NullMeasurableSpace Ω P

/-- The same supplied Brownian paths, read on the completed sample space. -/
def scalarBrownian (t : ℝ≥0) (ω : ScalarSample P) : ℝ := B t ω

variable (hB : IsBrownianReal B P)

include hB in
/-- The supplied one-time Brownian law already makes the base measure a
probability. It can be installed as a local instance by consumers. -/
theorem base_probability : IsProbabilityMeasure P :=
  (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure

include hB in
theorem scalar_isBrownian : IsBrownianReal (scalarBrownian P B) P.completion :=
  scalarBrownian_isBrownianReal_completion P B hB

include hB in
theorem scalar_measurable (t : ℝ≥0) : Measurable (scalarBrownian P B t) :=
  scalarBrownian_completion_measurable P B hB t

include hB in
private theorem scalar_stronglyMeasurable (t : ℝ≥0) : StronglyMeasurable (scalarBrownian P B t) :=
  (scalar_measurable P B hB t).stronglyMeasurable

/-- The natural scalar past on the completion, with every completed
measure-null event present at time zero. -/
def scalarFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ScalarSample P)) :=
  nullAugmentedFiltration
    (Filtration.natural (scalarBrownian P B) (fun t => (scalar_measurable P B hB t).stronglyMeasurable))
    P.completion

theorem scalar_adapted : StronglyAdapted (scalarFiltration P B hB) (scalarBrownian P B) :=
  stronglyAdapted_nullAugmentedFiltration _ _ _
    (Filtration.stronglyAdapted_natural (scalar_stronglyMeasurable P B hB))

theorem scalar_indep_past (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => scalarBrownian P B t ω - scalarBrownian P B s ω)
      inferInstance) (scalarFiltration P B hB s) P.completion := by
  apply indep_nullAugmentation_of_absolutelyContinuous Measure.AbsolutelyContinuous.rfl
  rw [Filtration.natural_eq_comap]
  have h := ((scalar_isBrownian P B hB).toIsPreBrownianReal.indepFun_shift s).comp
    (measurable_pi_apply (t-s)) measurable_id
  simpa only [IndepFun, Kernel.IndepFun, Indep, Function.comp_def, id_eq, add_tsub_cancel_of_le hst] using h

theorem scalar_null_initial (N : Set (ScalarSample P)) (hN : P.completion N = 0) :
    MeasurableSet[scalarFiltration P B hB 0] N :=
  nullAugmentedFiltration_null_initial _ _ N hN

variable {ι : Type*} [Fintype ι]

/-- The original independent driver space before adjoining an initial fibre. -/
abbrev DriverSample := ι → ScalarSample P

def driverMeasure : Measure (DriverSample (ι := ι) P) :=
  Measure.pi fun _ : ι => P.completion

def driver (i : ι) (t : ℝ≥0) (ω : DriverSample (ι := ι) P) : ℝ :=
  scalarBrownian P B t (ω i)

variable [IsProbabilityMeasure P]

theorem driverMeasure_probability : IsProbabilityMeasure (driverMeasure (ι := ι) P) := by
  let := completion_probability P
  unfold driverMeasure
  infer_instance

include hB in
/-- All three hypotheses on the supplied finite array used by the
normalized-product coupling come from the same scalar Brownian input. -/
theorem driver_contract :
    (∀ i : ι, IsBrownianReal (driver P B i) (driverMeasure P)) ∧
    (∀ i : ι, ∀ t, Measurable (driver P B i t)) ∧
    iIndepFun (fun i (ω : DriverSample (ι := ι) P) t => driver P B i t ω) (driverMeasure P) := by
  let := completion_probability P
  exact ⟨fun i => finiteBrownianCopy_isBrownianReal P.completion _ (scalar_isBrownian P B hB) i,
    fun i t => (scalar_measurable P B hB t).comp (measurable_pi_apply i),
    finiteBrownianCopy_iIndepFun_paths P.completion _ (scalar_measurable P B hB)⟩

attribute [local instance] completion_probability

open ScalarStartLaw

/-- Actual primal and Siegmund-dual interior preparations with one common
Brownian basis and one common spatial exhaustion. -/
structure KernelFamilies (a b : ℝ → ℝ) (I : Set ℝ) (c : ℝ) where
  exhaustion : ScalarInteriorExhaustion I c
  primal : LifetimeScalarKernelFamily a b exhaustion (scalar_isBrownian P B hB)
    (scalarFiltration P B hB) (scalar_adapted P B hB) (scalar_indep_past P B hB)
  dual : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) exhaustion (scalar_isBrownian P B hB)
    (scalarFiltration P B hB) (scalar_adapted P B hB) (scalar_indep_past P B hB)

/-- Source (R) supplies both actual scalar families. The (YW) hypotheses
are used later for the reflected system, so no (YW) or boundary
hypothesis is needed for these interior kernel families. -/
theorem exists_kernelFamilies {a b : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I) {c : ℝ} (hc : c ∈ I) :
    Nonempty (KernelFamilies P B hB a b I c) := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc
  have hP :=
    exists_lifetimeScalarKernelFamily_of_regular (scalar_isBrownian P B hB)
      (scalarFiltration P B hB) (scalar_adapted P B hB) (scalar_indep_past P B hB)
      (fun N _ => scalar_null_initial P B hB N) R hc E
  have hD := exists_lifetimeScalarKernelFamily_of_regular (scalar_isBrownian P B hB)
    (scalarFiltration P B hB) (scalar_adapted P B hB) (scalar_indep_past P B hB)
    (fun N _ => scalar_null_initial P B hB N) R.dual hc E
  exact ⟨⟨E,hP.some,hD.some⟩⟩

end InterlacingDiffusions.Stochastic.RandomInitialSourceBrownianBasis
