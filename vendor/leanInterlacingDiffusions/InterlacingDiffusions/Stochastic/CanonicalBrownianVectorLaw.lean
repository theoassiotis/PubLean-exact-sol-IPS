module

public import InterlacingDiffusions.Stochastic.PositiveTimeNoiseLaw
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalSDER
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Scalar Wiener marginals and coordinate path independence determine
the joint continuous Brownian vector law, including under mixtures. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw
open ContinuousPathHorizon

variable {ι : Type*} [Fintype ι]
local notation "VectorPath" => C(ℝ≥0,ι → ℝ)
local notation "ScalarPath" => C(ℝ≥0,ℝ)

/-- Read a scalar continuous coordinate of the full driver. -/
def brownianVectorCoordinate (i : ι) (p : VectorPath) : ScalarPath :=
  (⟨fun z => z i,continuous_apply i⟩ : C(ι → ℝ,ℝ)).comp p

@[fun_prop] theorem measurable_brownianVectorCoordinate (i : ι) :
    Measurable (brownianVectorCoordinate i) := ContinuousMap.measurable_iff_eval.mpr fun t =>
  (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t)

/-- On any two probability spaces, continuous driver vectors with
independent Brownian coordinate paths have the same whole vector law. -/
theorem brownianVector_map_eq_of_coordinate_paths
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (B : Ω → VectorPath) (D : Ω' → VectorPath) (hB : Measurable B) (hD : Measurable D)
    (hBrownB : ∀ i, IsBrownianReal (fun (t : ℝ≥0) p => B p t i) P)
    (hBrownD : ∀ i, IsBrownianReal (fun (t : ℝ≥0) p => D p t i) Q)
    (hIndB : iIndepFun (fun i => brownianVectorCoordinate i ∘ B) P)
    (hIndD : iIndepFun (fun i => brownianVectorCoordinate i ∘ D) Q) :
    P.map B = Q.map D := by
  let F (i : ι) := brownianVectorCoordinate i ∘ B
  let G (i : ι) := brownianVectorCoordinate i ∘ D
  have hF (i : ι) : Measurable (F i) := (measurable_brownianVectorCoordinate i).comp hB
  have hG (i : ι) : Measurable (G i) := (measurable_brownianVectorCoordinate i).comp hD
  have hScalar (i : ι) : P.map (F i) = Q.map (G i) := by
    let : IsProbabilityMeasure (P.map (F i)) :=
      (Measure.isProbabilityMeasure_map_iff (hF i).aemeasurable).2 inferInstance
    apply measure_eq_of_finite_evaluations_eq
    intro A
    let E (p : ScalarPath) (t : A) := p t.val
    have hE : Measurable E := Measurable.of_eval fun t => ContinuousMap.measurable_eval t.val
    rw [Measure.map_map hE (hF i),Measure.map_map hE (hG i)]
    exact ((hBrownB i).hasLaw A).map_eq.trans ((hBrownD i).hasLaw A).map_eq.symm
  have hProd := hIndB.map_fun_eq_pi_map (fun i => (hF i).aemeasurable)
  rw [funext hScalar,← hIndD.map_fun_eq_pi_map (fun i => (hG i).aemeasurable)] at hProd
  let join (p : ι → ScalarPath) : VectorPath :=
    ⟨fun t i => p i t,continuous_pi fun i => (p i).continuous⟩
  have hj : Measurable join := ContinuousMap.measurable_iff_eval.mpr fun t =>
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  have hJ := congrArg (fun (ν : Measure (ι → ScalarPath)) => ν.map join) hProd
  rw [Measure.map_map hj (Measurable.of_eval hF),Measure.map_map hj (Measurable.of_eval hG)] at hJ
  exact hJ

variable {α κ : Type*} [MeasurableSpace α] [Fintype κ]
local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)

/-- One vector path law works in every row of a Borel reflected restart
kernel and after any probability mixture of its starting points. -/
theorem exists_canonicalReflectedDriverVector_mixture_law_of_brownian
    (Q : Kernel α Path) [IsMarkovKernel Q] (x : α)
    (hW : ∀ y i, IsBrownianReal
      (fun (t : ℝ≥0) (p : Path) => canonicalReflectedDriver i (p t)) (Q y))
    (hInd : ∀ y, iIndepFun (fun i (p : Path) => (canonicalReflectedDriver i).comp p) (Q y)) :
    ∃ μ : Measure VectorPath, IsProbabilityMeasure μ ∧
      (∀ᵐ p ∂μ, p 0 = 0) ∧
      (∀ i, IsBrownianReal (fun (t : ℝ≥0) (p : VectorPath) => p t i) μ) ∧
      (∀ y, (Q y).map (fun p : Path => canonicalReflectedDriverVector.comp p) = μ) ∧
      (∀ η : Measure α, IsProbabilityMeasure η →
        (Q ∘ₘ η).map (fun p : Path => canonicalReflectedDriverVector.comp p) = μ) ∧
      (∀ s : ℝ≥0, μ.map (elapsedAdditive s) = μ) := by
  let B (p : Path) : VectorPath := canonicalReflectedDriverVector.comp p
  have hB : Measurable B := ContinuousMap.measurable_iff_eval.mpr fun t =>
    canonicalReflectedDriverVector.continuous.measurable.comp (ContinuousMap.measurable_eval t)
  let μ := (Q x).map B
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
  have hId : IdentDistrib B (id : VectorPath → VectorPath) (Q x) μ :=
    ⟨hB.aemeasurable,measurable_id.aemeasurable,Measure.map_id.symm⟩
  have hBrown (i : ι) : IsBrownianReal (fun (t : ℝ≥0) (p : VectorPath) => p t i) μ := by
    refine ⟨⟨fun A => ?_⟩,Eventually.of_forall fun p => (continuous_apply i).comp p.continuous⟩
    let E (p : VectorPath) (t : A) := p t.val i
    have hE : Measurable E := Measurable.of_eval fun t =>
      (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t.val)
    exact (hId.comp hE).hasLaw ((hW x i).hasLaw A)
  have hStart : ∀ᵐ p ∂μ, p 0 = 0 := by
    filter_upwards [ae_all_iff.mpr fun i => (hBrown i).eval_zero_ae_eq_zero] with p hp
    exact funext hp
  have hSame (y : α) : (Q y).map B = μ :=
    brownianVector_map_eq_of_coordinate_paths (Q y) (Q x) B B hB hB (hW y) (hW x) (hInd y) (hInd x)
  refine ⟨μ,inferInstance,hStart,hBrown,hSame,?_,?_⟩
  · intro η hη
    let : IsProbabilityMeasure η := hη
    have he : Q.map B = Kernel.const α μ := by
      apply Kernel.ext
      intro y
      rw [Kernel.map_apply Q hB,Kernel.const_apply]
      exact hSame y
    rw [Measure.map_comp _ _ hB,he]
    ext A hA
    rw [Measure.bind_apply hA (Kernel.aemeasurable (Kernel.const α μ))]
    simp
  · intro s
    let D := elapsedAdditive s ∘ B
    have hD : Measurable D := (measurable_elapsedAdditive s).comp hB
    have hWD (i : ι) : IsBrownianReal (fun (t : ℝ≥0) p => D p t i) (Q x) := by
      have hBase : IsBrownianReal (fun (t : ℝ≥0) (p : Path) => B p t i) (Q x) := hW x i
      have h := hBase.shift s
      simpa only [D,Function.comp_apply,elapsedAdditive_apply,Pi.sub_apply] using h
    have hDI : iIndepFun (fun i => brownianVectorCoordinate i ∘ D) (Q x) := by
      have hi : iIndepFun (fun i => brownianVectorCoordinate i ∘ B) (Q x) := hInd x
      have h := hi.comp (fun _ => elapsedAdditive s) (fun _ => measurable_elapsedAdditive s)
      convert h using 1
      funext i p
      apply ContinuousMap.ext
      intro t
      simp only [Function.comp_apply,D,elapsedAdditive_apply,brownianVectorCoordinate,
        ContinuousMap.comp_apply,ContinuousMap.coe_mk,Pi.sub_apply]
    rw [show μ = (Q x).map B from rfl,Measure.map_map (measurable_elapsedAdditive s) hB]
    exact brownianVector_map_eq_of_coordinate_paths (Q x) (Q x) D B hD hB hWD (hW x) hDI (hInd x)

/-- A canonical reflected family supplies the hypotheses for the common driver law. -/
theorem exists_canonicalReflectedDriverVector_mixture_law [LT κ]
    (Q : Kernel α Path) [IsMarkovKernel Q] (x : α)
    {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices ι κ}
    (hSDER : ∀ y, HasCanonicalReflectedSDER (Q y) a b I w)
    (hInd : ∀ y, iIndepFun (fun i (p : Path) => (canonicalReflectedDriver i).comp p) (Q y)) :
    ∃ μ : Measure VectorPath, IsProbabilityMeasure μ ∧
      (∀ᵐ p ∂μ, p 0 = 0) ∧
      (∀ i, IsBrownianReal (fun (t : ℝ≥0) (p : VectorPath) => p t i) μ) ∧
      (∀ y, (Q y).map (fun p : Path => canonicalReflectedDriverVector.comp p) = μ) ∧
      (∀ η : Measure α, IsProbabilityMeasure η →
        (Q ∘ₘ η).map (fun p : Path => canonicalReflectedDriverVector.comp p) = μ) ∧
      (∀ s : ℝ≥0, μ.map (elapsedAdditive s) = μ) :=
  exists_canonicalReflectedDriverVector_mixture_law_of_brownian Q x
    (fun y i => (hSDER y i).choose) hInd

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
