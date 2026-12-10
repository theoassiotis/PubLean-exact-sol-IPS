module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelAdjacentInput
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGlueTransport
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalSDER
public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonIndependence

/-! The exact initial Gibbs and driver inputs on the canonical measure
of a same-basis adjacent row bundle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {I : Set ℝ} {n : ℕ}

abbrev GTAdjacentBundle (n : ℕ) := C(ℝ≥0, ReflectedPathValues (Fin (n+2)) (Fin (n+1)))

/-- The literal initial upper observation in the canonical joint record. -/
def gtCanonicalUpperInitial (z : GTInteriorRow I (n+1)) (f : GTAdjacentBundle n) :
    GTInteriorRow I (n+1) := observationIn z Prod.fst (f 0).1

theorem measurable_gtCanonicalUpperInitial (hI : IsOpen I) (z : GTInteriorRow I (n+1)) :
    Measurable (gtCanonicalUpperInitial z) :=
  (measurable_observationIn (isOpen_interiorStrictChamber hI (n+2)).measurableSet
    z measurable_fst).comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))

/-- The canonical physical lower path, read from the same joint record. -/
def gtCanonicalLowerPath (f : GTAdjacentBundle n) : GTPhysicalPath n :=
  canonicalReflectedLowerRow.comp f

theorem measurable_gtCanonicalLowerPath :
    Measurable (gtCanonicalLowerPath (n := n)) :=
  (canonicalReflectedLowerRow.continuous_postcomp (X := ℝ≥0)).measurable

/-- All original drivers are read from the same continuous record. -/
def gtCanonicalDrivers (f : GTAdjacentBundle n) (i : Fin (n+2)) : C(ℝ≥0,ℝ) :=
  (canonicalReflectedDriver i).comp f

theorem measurable_gtCanonicalDrivers :
    Measurable (gtCanonicalDrivers (n := n)) :=
  Measurable.of_eval fun i => ((canonicalReflectedDriver i).continuous_postcomp (X := ℝ≥0)).measurable

/-- The actual adjacent pair's initial and driver laws after mapping to
the common continuous canonical bundle. -/
structure GTCanonicalAdjacentInput
    (hI : IsOpen I) (z : ∀ n, GTInteriorRow I n)
    (ξ : ∀ n, Ω → GTInteriorRow I n)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n)) [∀ n, IsMarkovKernel (link n)]
    (L : GTLiveReferenceRow μ ℱ n) (F : Ω → GTAdjacentBundle n) : Prop where
  label : gtCanonicalUpperInitial (z (n+1)) ∘ F =ᵐ[μ] ξ (n+1)
  lower_path : gtCanonicalLowerPath ∘ F =ᵐ[μ] L.continuousPath
  lower_markov : HasNaturalMarkovProperty ((μ.map F).map gtCanonicalLowerPath)
    (fun t f => observationIn (z n) id (f t))
    (fun t => (measurable_gtObservePath (z n) hI t).stronglyMeasurable) (K n)
  forward : HasCondDistrib (fun f : GTAdjacentBundle n => observationIn (z n) id (f 0).1.2)
    (gtCanonicalUpperInitial (z (n+1))) (link n) (μ.map F)
  reverse : HasCondDistrib (gtCanonicalUpperInitial (z (n+1))) gtCanonicalLowerPath
    ((gtAdjacentReverse (μ := μ) hI z ξ link n).comap
      (fun f : GTPhysicalPath n => observationIn (z n) id (f 0))
      (measurable_gtObservePath (z n) hI 0)) (μ.map F)
  fresh : IndepFun gtCanonicalDrivers
    (fun f : GTAdjacentBundle n => (gtCanonicalUpperInitial (z (n+1)) f, gtCanonicalLowerPath f)) (μ.map F)
  independent : iIndepFun (fun (i : Fin (n+2)) (f : GTAdjacentBundle n) => gtCanonicalDrivers f i) (μ.map F)

/-- Pass the original Gibbs and driver laws to the continuous canonical
record built from the same upper and lower paths, the same pushes and
the same driver coordinates. -/
theorem gtCanonicalAdjacentInput_of_original
    (hI : IsOpen I) (z : ∀ n, GTInteriorRow I n)
    (ξ : ∀ n, Ω → GTInteriorRow I n)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n)) [∀ n, IsMarkovKernel (link n)]
    (noise : ∀ n, Ω → GTPhysicalPath n) (L : GTLiveReferenceRow μ ℱ n)
    (H : GTAdjacentInput hI z ξ K link noise n L)
    (X LP UP : ℝ≥0 → Ω → GTPhysicalRow (n+1))
    (B : Fin (n+2) → ℝ≥0 → Ω → ℝ)
    (F : Ω → GTAdjacentBundle n) (hF : Measurable F)
    (hBundle : ∀ᵐ ω ∂μ, ∀ t, F ω t = reflectedPathValues
      (fun t' ω' => (X t' ω',L.path t' ω')) LP UP B t ω)
    (hInit : ∀ᵐ ω ∂μ, X 0 ω = (ξ (n+1) ω).val)
    (hNoise : ∀ᵐ ω ∂μ, ∀ t, noise (n+1) ω t = fun i => B i t ω)
    (hDrivers : iIndepFun (fun i ω t => B i t ω) μ) :
    GTCanonicalAdjacentInput hI z ξ K link L F := by
  let label := gtCanonicalUpperInitial (z (n+1))
  let lower := gtCanonicalLowerPath (n := n)
  let driver := gtCanonicalDrivers (n := n)
  let start (f : GTPhysicalPath n) := observationIn (z n) id (f 0)
  let driverRead (β : GTPhysicalPath (n+1)) (i : Fin (n+2)) : C(ℝ≥0,ℝ) :=
    (ContinuousMap.eval i).comp β
  let origDriver := driverRead ∘ noise (n+1)
  have hmLabel : Measurable label := measurable_gtCanonicalUpperInitial hI _
  have hmLower : Measurable lower := measurable_gtCanonicalLowerPath
  have hmDriver : Measurable driver := measurable_gtCanonicalDrivers
  have hmStart : Measurable start := measurable_gtObservePath (z n) hI 0
  have hmRead : Measurable driverRead := Measurable.of_eval fun i =>
    ((ContinuousMap.eval i).continuous_postcomp (X := ℝ≥0)).measurable
  have hLabel : label ∘ F =ᵐ[μ] ξ (n+1) := by
    filter_upwards [hBundle,hInit] with ω he hi
    change observationIn (z (n+1)) Prod.fst (F ω 0).1 = ξ (n+1) ω
    rw [he 0]
    change observationIn (z (n+1)) id (X 0 ω) = ξ (n+1) ω
    rw [hi]
    exact Subtype.ext (observationIn_coe_of_mem (z (n+1)) id _ (ξ (n+1) ω).property)
  have hL : lower ∘ F =ᵐ[μ] L.continuousPath := by
    filter_upwards [hBundle,L.continuousPath_eq] with ω he hl
    apply ContinuousMap.ext
    intro t
    change (F ω t).1.2 = L.continuousPath ω t
    rw [he t,hl t]
    rfl
  have hD : driver ∘ F =ᵐ[μ] origDriver := by
    filter_upwards [hBundle,hNoise] with ω he hd
    funext i
    apply ContinuousMap.ext
    intro t
    change (F ω t).2.2.2 i = noise (n+1) ω t i
    rw [he t,hd t]
    rfl
  have hMarkov : HasNaturalMarkovProperty ((μ.map F).map lower)
      (fun t f => observationIn (z n) id (f t))
      (fun t => (measurable_gtObservePath (z n) hI t).stronglyMeasurable) (K n) := by
    rw [Measure.map_map hmLower hF,Measure.map_congr hL]
    exact H.lower_markov
  have hStart : (start ∘ lower) ∘ F =ᵐ[μ] start ∘ L.continuousPath :=
    hL.mono fun _ he => congrArg start he
  have hFwd := hasCondDistrib_map_of_readouts μ F hF label hmLabel (start ∘ lower)
    (hmStart.comp hmLower) (ξ (n+1)) (start ∘ L.continuousPath) hLabel hStart (link n) H.forward
  have hRev := hasCondDistrib_map_of_readouts μ F hF lower hmLower label hmLabel
    L.continuousPath (ξ (n+1)) hL hLabel _ H.reverse
  have hInd0 := H.fresh.comp hmRead measurable_id
  have hFresh := indepFun_map_of_readouts μ F hF driver hmDriver
    (fun f => (label f,lower f)) (hmLabel.prodMk hmLower) origDriver
    (fun ω => (ξ (n+1) ω,L.continuousPath ω)) hD (hLabel.prodMk hL) hInd0
  have hOrigInd : iIndepFun (fun i ω => origDriver ω i) μ := by
    apply (iIndepFun_continuousMap_iff_evaluations μ _).mpr
    exact hDrivers.congr fun i => hNoise.mono fun ω he => funext fun t =>
      (congrFun (he t) i).symm
  have hCanonicalInd := iIndepFun_map_of_readouts μ F hF
    (fun i f => driver f i) (fun i => (measurable_pi_apply i).comp hmDriver)
    (fun i ω => origDriver ω i) (fun i => hD.mono fun _ he => congrFun he i) hOrigInd
  exact ⟨hLabel,hL,hMarkov,hFwd,hRev,hFresh,hCanonicalInd⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
