module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPredeathArray
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelArrayLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGlueTransport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixturePathKernel

/-! Recursive assembly on the supplied basis. Retain the causal maps
of each completed old row when adjoining its next reflected row. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon InterlacingDiffusions.Multilevel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {I : Set ℝ}

abbrev GTInteriorRow (I : Set ℝ) (n : ℕ) : Type := ↥(interiorStrictChamber I (n+1))
abbrev GTPhysicalRow (n : ℕ) := Fin (n+1) → ℝ
abbrev GTPhysicalPath (n : ℕ) := C(ℝ≥0,GTPhysicalRow n)

theorem gtInteriorRow_standardBorel (hI : IsOpen I) (n : ℕ) : StandardBorelSpace (GTInteriorRow I n) := by
  let : PolishSpace (GTInteriorRow I n) := (isOpen_interiorStrictChamber hI (n+1)).polishSpace
  infer_instance

/-- Deterministic-time chamber observations of an actual physical row.
The same continuous physical row may visit a regular outer wall. -/
def gtObserve (z : ∀ n, GTInteriorRow I n)
    (X : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    GTInteriorRow I n := observationIn (z n) id (X n t ω)

theorem gtObserve_stronglyMeasurable (hI : IsOpen I) (z : ∀ n, GTInteriorRow I n)
    {X : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n}
    (hX : ∀ n t, Measurable (X n t)) (n : ℕ) (t : ℝ≥0) :
    StronglyMeasurable (gtObserve z X n t) :=
  ((measurable_observationIn (isOpen_interiorStrictChamber hI (n+1)).measurableSet
    (z n) measurable_id).comp (hX n t)).stronglyMeasurable

/-- Each row of the reference keeps its actual adapted positions and both
original increasing processes. The continuous path is a measurable
version of the first of those processes. -/
structure GTLiveReferenceRow (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) where
  path : ℝ≥0 → Ω → GTPhysicalRow n
  lowerPush : ℝ≥0 → Ω → GTPhysicalRow n
  upperPush : ℝ≥0 → Ω → GTPhysicalRow n
  adapted : StronglyAdapted ℱ path
  continuous : ∀ᵐ ω ∂P, Continuous (fun t => path t ω)
  continuousPath : Ω → GTPhysicalPath n
  continuousPath_measurable : Measurable continuousPath
  continuousPath_eq : ∀ᵐ ω ∂P, ∀ t, continuousPath ω t = path t ω

namespace GTLiveReferenceRow

variable {n : ℕ}

def const (z : GTPhysicalRow n) : GTLiveReferenceRow P ℱ n where
  path := fun _ _ => z
  lowerPush := fun _ _ => 0
  upperPush := fun _ _ => 0
  adapted := fun _ => stronglyMeasurable_const
  continuous := Eventually.of_forall fun _ => continuous_const
  continuousPath := fun _ => ContinuousMap.const _ z
  continuousPath_measurable := measurable_const
  continuousPath_eq := Eventually.of_forall fun _ _ => rfl

end GTLiveReferenceRow

abbrev GTReferenceFamily (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) :=
  ∀ n, GTLiveReferenceRow P ℱ n

namespace GTReferenceFamily

def raw (X : GTReferenceFamily P ℱ) := fun n => (X n).path
def lowerPush (X : GTReferenceFamily P ℱ) := fun n => (X n).lowerPush
def upperPush (X : GTReferenceFamily P ℱ) := fun n => (X n).upperPush

def observe (z : ∀ n, GTInteriorRow I n) (X : GTReferenceFamily P ℱ) := gtObserve z X.raw

theorem observe_stronglyMeasurable (hI : IsOpen I) (z : ∀ n, GTInteriorRow I n)
    (X : GTReferenceFamily P ℱ) (n : ℕ) (t : ℝ≥0) :
    StronglyMeasurable (X.observe z n t) :=
  gtObserve_stronglyMeasurable hI z (fun n t => (((X n).adapted t).mono (ℱ.le t)).measurable) n t

end GTReferenceFamily


namespace GTLiveReferenceRow

variable {n : ℕ}

/-- The typed fixed-time observation of the continuous physical row. -/
def observe (z : GTInteriorRow I n) (X : GTLiveReferenceRow P ℱ n) (t : ℝ≥0) (ω : Ω) :
    GTInteriorRow I n := observationIn z id (X.path t ω)

theorem observe_measurable (hI : IsOpen I) (z : GTInteriorRow I n)
    (X : GTLiveReferenceRow P ℱ n) (t : ℝ≥0) : StronglyMeasurable (X.observe z t) :=
  ((measurable_observationIn (isOpen_interiorStrictChamber hI (n+1)).measurableSet
    z measurable_id).comp (((X.adapted t).mono (ℱ.le t)).measurable)).stronglyMeasurable

theorem observe_initial (z : GTInteriorRow I n) (X : GTLiveReferenceRow P ℱ n) (ξ : Ω → GTInteriorRow I n)
    (h₀ : ∀ᵐ ω ∂P, X.path 0 ω = (ξ ω).val) : X.observe z 0 =ᵐ[P] ξ := by
  filter_upwards [h₀] with ω h
  apply Subtype.ext
  exact (observationIn_coe_of_mem z id _ (h.symm ▸ (ξ ω).property)).trans h

end GTLiveReferenceRow

/-- Adjacent history posterior on the typed observations of the two
actual rows. It uses every past evaluation of the upper row. -/
def GTAdjacentPosterior {n : ℕ} (z : ∀ n, GTInteriorRow I n)
    (L : GTLiveReferenceRow P ℱ n) (U : GTLiveReferenceRow P ℱ (n+1))
    (link : Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n)) : Prop :=
  ∀ t, HasCondDistrib (L.observe (z n) t) (fun ω (s : Iic t) => U.observe (z (n+1)) s.val ω)
    (link.comap (fun p : Iic t → GTInteriorRow I (n+1) => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) P

/-- The dependence of one whole continuous row on its initial state and
the driving inputs of that row and the rows below. -/
def GTInitialPathFactor {Noise : ℕ → Type*} [∀ n, MeasurableSpace (Noise n)]
    (ξ : ∀ n, Ω → GTInteriorRow I n) (noise : ∀ n, Ω → Noise n)
    {n : ℕ} (X : GTLiveReferenceRow P ℱ n) : Prop :=
  ∃ read : (GTInteriorRow I n × LowerRows (GTInteriorRow I) n) × DriverPrefix Noise n → GTPhysicalPath n,
    Measurable read ∧
      (fun ω => read ((ξ n ω,lowerRowsAt (fun i _ => ξ i) 0 n ω),driverPrefixAt noise n ω)) =ᵐ[P]
        X.continuousPath

end InterlacingDiffusions.Stochastic.ScalarStartLaw
