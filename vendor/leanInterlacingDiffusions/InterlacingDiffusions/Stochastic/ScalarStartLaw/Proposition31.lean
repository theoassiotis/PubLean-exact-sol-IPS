module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceAssembly
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelNonregularSourceData
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelOneRegularSourceData
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularSourceData
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomFixedStartDoob
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomPhysicalFamily

/-! Proposition 3.1 of arXiv:1607.07182v3, with the bottom
compatibility in (34). The endpoint alternatives store the literal
source kernels, their weights, and their matching equations. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon InterlacingDiffusions.Analysis InterlacingDiffusions.Multilevel
  ScalarTwoRegularSiegmundFamily

universe u₀

variable {Ω₀ : Type u₀} {m₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}

variable {I : Set ℝ}
  {K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n)}
  {link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n)}
  {C : ℕ → MultilevelUpperCoefficients} {n : ℕ} {R : GTSourceRowRegularity I (C n)}

/-- The physical endpoint cases for an adjacent source row. The
constructors have literal kernel and coefficient fields, without a
premise giving the adjacent law or the lower survival conclusion. -/
inductive GTLiteralSourceAdjacent
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n))
    (C : ℕ → MultilevelUpperCoefficients) (n : ℕ) (R : GTSourceRowRegularity I (C n)) : Prop where
  | nonregular (D : GTNonregularSourceData B₀ hB₀ ℱ₀ hBa₀ hind₀ C K link n R)
  | oneRegular (D : GTOneRegularSourceData (hB₀ := hB₀) (hBa₀ := hBa₀) (hind₀ := hind₀) I n K link C)
  | twoRegular (l u : ℝ) (h : I = Ioo l u)
      (D : GTTwoRegularSourceData.{u₀} l u (h ▸ K) (h ▸ link) C n)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}
  {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ}
  {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω-B n i s ω) inferInstance) (ℱ s) μ}

set_option maxHeartbeats 2800000 in
/-- Discharge both stochastic consequences of one row's literal
source data, with the actual lower marginal in the Gibbs initial law. -/
theorem GTLiteralSourceAdjacent.discharge
    [∀ j, IsMarkovKernel (link j)]
    (D : GTLiteralSourceAdjacent (hB₀ := hB₀) (hBa₀ := hBa₀) (hind₀ := hind₀) K link C n R)
    (z : ∀ j, GTInteriorRow I j) (hI : IsOpen I) (ξ : ∀ j, Ω → GTInteriorRow I j)
    (hξ : ∀ j, Measurable (ξ j))
    (N : ℕ) (hn : n < N) (ν : Measure (GTInteriorRow I N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω,lowerRowsAt (fun j _ => ξ j) 0 N ω)) = ν ⊗ₘ lowerRowsLink link N) :
    GTSourceAdjacentIdentification (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z hI K link ξ C n ∧
      Nonempty (GTCompatibleBarrierLaw (z n) (K n) (μ.map (ξ n))) := by
  have hMarg := gtInitialLowerLaw_of_gibbs ξ hξ link N ν hInit n hn
  have hMeasure : IsProbabilityMeasure (μ.map (ξ (n+1))) :=
    (Measure.isProbabilityMeasure_map_iff (hξ (n+1)).aemeasurable).mpr inferInstance
  let _ := hMeasure
  cases D with
  | nonregular D =>
      exact D.adjacentIdentification_and_compatibleBarrier_of_gibbs z hI ξ hξ N hn ν hInit
  | oneRegular D =>
      refine ⟨D.identification (B := B) (hB := hB) (hBa := hBa) (hind := hind) z ξ,?_⟩
      rw [hMarg]
      exact D.compatible z (μ.map (ξ (n+1)))
  | twoRegular l u h D =>
      subst I
      refine ⟨D.adjacentIdentification (B := B) (hB := hB) (hBa := hBa) (hind := hind) z ξ,?_⟩
      rw [hMarg]
      exact D.compatibleBarrier z (μ.map (ξ (n+1)))

set_option maxHeartbeats 2400000 in
/-- At (34) for the bottom row, the actual killed lower h-transform
supplies a continuous interior law from every deterministic start. -/
theorem GTLiteralSourceAdjacent.fixed_bottom_lower_reference
    {R₁ : GTSourceRowRegularity I (C 0)}
    (D : GTLiteralSourceAdjacent (hB₀ := hB₀) (hBa₀ := hBa₀) (hind₀ := hind₀) K link C 0 R₁)
    (z : GTInteriorRow I 0) (x : I) :
    ∃ Q : Measure (GTPhysicalPath 0), IsProbabilityMeasure Q ∧
      (∀ᵐ f ∂Q, ∀ t, f t ∈ (interiorStrictChamber I 1 : Set _)) ∧
      HasMarkovFiniteDimensionalLaws Q (fun t f => observationIn z id (f t))
        (Measure.dirac (scalarBottomRowEquiv I x)) (K 0) := by
  cases D with
  | nonregular D =>
      exact exists_fixedStart_bottomDoob_path D.dual R₁.regular.dual D.null_complete R₁.c_mem
        (one_div_pos.mpr (mul_pos (R₁.regular.positive R₁.c R₁.c_mem) R₁.k_pos))
        z D.lower_weight D.lower_weight_measurable D.lower_weight_pos_fin (fellerDoobEigenvalue D.rate)
        (fellerDoobEigenvalue_zero _) (fellerDoobEigenvalue_pos_finite _) (fellerDoobEigenvalue_add _)
        D.lower_eigen (K 0) D.lower_kernel x
  | oneRegular D =>
      exact exists_fixedStart_bottomDoob_path D.Y₀ D.R.dual D.hNull D.hc
        (one_div_pos.mpr (mul_pos (D.R.positive D.c D.hc) D.hk))
        z D.h D.hh D.hPos (fellerDoobEigenvalue D.rate)
        (fellerDoobEigenvalue_zero _) (fellerDoobEigenvalue_pos_finite _) (fellerDoobEigenvalue_add _)
        D.hEigen (K 0) D.hLowerK x
  | twoRegular l u he D =>
      subst I
      let _ := D.probability
      exact exists_fixedStart_bottomDoob_path D.dualFamily (dualInteriorRegular (E := D.extension))
        D.nulls D.anchor_mem (one_div_pos.mpr (mul_pos (D.extension.regular.positive D.c (mem_univ D.c)) one_pos))
        z D.h D.measurable_h D.positive_finite_h (fellerDoobEigenvalue D.rate)
        (fellerDoobEigenvalue_zero _) (fellerDoobEigenvalue_pos_finite _) (fellerDoobEigenvalue_add _)
        D.eigenrelation (K 0) D.lower_kernel x


set_option maxHeartbeats 3600000 in
/-- The literal adjacent kernel assumptions of (33)–(34) give the full
supplied-array conclusion once the scalar base is identified with its
conservative interior kernel. -/
theorem proposition31_of_interior_scalar_base
    (z : ∀ n, GTInteriorRow I n)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n)) [∀ n, IsMarkovKernel (link n)]
    (ξ : ∀ n, Ω → GTInteriorRow I n) (C : ℕ → MultilevelUpperCoefficients) (N : ℕ)
    {a₀ b₀ : ℝ → ℝ} {c₀ : ℝ} {E₀ : ScalarInteriorExhaustion I c₀}
    (F₀ : LifetimeScalarKernelFamily a₀ b₀ E₀ (hB 0 0) ℱ (hBa 0 0) (hind 0 0))
    (R₀ : ScalarDiffusionRegularOn a₀ b₀ I)
    (hOne : ∀ t x, F₀.interiorTransition R₀ t x univ = 1)
    (hK₀ : ∀ s t, s ≤ t → (K 0).kernel s t = scalarBottomRowKernel (F₀.interiorTransition R₀ (t-s)))
    (R : ∀ n < N, GTSourceRowRegularity I (C n))
    (rows : ∀ n (hn : n < N), GTLiteralSourceAdjacent (hB₀ := hB₀) (hBa₀ := hBa₀) (hind₀ := hind₀)
      K link C n (R n hn))
    (hξ : ∀ n, Measurable[ℱ 0] (ξ n))
    (ν : Measure (GTInteriorRow I N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω)) = ν ⊗ₘ lowerRowsLink link N)
    (hDriverInd : iIndepFun (fun (i : Σ j : Fin (N+1), Fin (j.val+1)) ω t => B i.1.val i.2 t ω) μ)
    (hInitialDrivers : IndepFun (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω))
      (fun ω (i : Σ j : Fin (N+1), Fin (j.val+1)) t => B i.1.val i.2 t ω) μ)
    (hNull : ∀ Z : Set Ω, μ Z = 0 → MeasurableSet[ℱ 0] Z)
    (X LP UP : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n)
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind) ξ C N a₀ b₀ X LP UP) :
    GTProposition31Conclusion (μ := μ) z K link N ν X
      (fun n t => ((S.adapted n t).mono (ℱ.le t))) := by
  have hRow (n : ℕ) (hn : n < N) :=
    (rows n hn).discharge (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z R₀.isOpen ξ (fun j => (hξ j).mono (ℱ.le 0) le_rfl) N hn ν hInit
  exact proposition31_of_verified_source_kernels (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    z R₀.isOpen K link ξ C N F₀ R₀ hOne hK₀ R
    (fun n hn => (hRow n hn).1) (fun n hn => (hRow n hn).2)
    hξ ν hInit hDriverInd hInitialDrivers hNull X LP UP S

/-- Source form of Proposition 3.1 for two or more rows. The actual
scalar family describes the original bottom diffusion. The adjacent
assumptions express the source normalizations and both kernel
equalities, with their all-time killed eigenrelations. -/
theorem proposition31
    (z : ∀ n, GTInteriorRow I n)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n)) [∀ n, IsMarkovKernel (link n)]
    (ξ : ∀ n, Ω → GTInteriorRow I n) (C : ℕ → MultilevelUpperCoefficients) (N : ℕ) (hN : 0 < N)
    {a₀ b₀ : ℝ → ℝ} (R₀ : ScalarDiffusionRegularOn a₀ b₀ I)
    (M₀ : MarkovTransitionFamily (GTInteriorRow I 0))
    (base : GTPhysicalScalarFamily μ (B 0 0) (hB 0 0) ℱ (hBa 0 0) (hind 0 0) a₀ b₀ I M₀)
    (hBase : ∀ s t, s ≤ t → (K 0).kernel s t = M₀.kernel s t)
    (R : ∀ n < N, GTSourceRowRegularity I (C n))
    (rows : ∀ n (hn : n < N), GTLiteralSourceAdjacent (hB₀ := hB₀) (hBa₀ := hBa₀) (hind₀ := hind₀)
      K link C n (R n hn))
    (hξ : ∀ n, Measurable[ℱ 0] (ξ n))
    (ν : Measure (GTInteriorRow I N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω)) = ν ⊗ₘ lowerRowsLink link N)
    (hDriverInd : iIndepFun (fun (i : Σ j : Fin (N+1), Fin (j.val+1)) ω t => B i.1.val i.2 t ω) μ)
    (hInitialDrivers : IndepFun (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω))
      (fun ω (i : Σ j : Fin (N+1), Fin (j.val+1)) t => B i.1.val i.2 t ω) μ)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (X LP UP : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n)
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind) ξ C N a₀ b₀ X LP UP) :
    GTProposition31Conclusion (μ := μ) z K link N ν X
      (fun n t => (S.adapted n t).mono (ℱ.le t)) := by
  let c₀ := (z 0).val 0
  have hc₀ : c₀ ∈ I := (z 0).property.2 0
  obtain ⟨E₀⟩ := exists_scalarInteriorExhaustion R₀.isOpen R₀.ordConnected hc₀
  obtain ⟨F₀⟩ := exists_lifetimeScalarKernelFamily_of_regular (hB 0 0) ℱ (hBa 0 0) (hind 0 0)
    (fun A _ hA => hNull A hA) R₀ hc₀ E₀
  obtain ⟨hOne,hK₀⟩ := (base.congrTransitions (N := K 0) hBase).bottomInteriorTransition_eq_of_compatibility
    F₀ R₀ (z 0) ((rows 0 hN).fixed_bottom_lower_reference (z 0))
  exact proposition31_of_interior_scalar_base (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    z K link ξ C N F₀ R₀ hOne hK₀ R rows hξ ν hInit hDriverInd hInitialDrivers hNull X LP UP S

end InterlacingDiffusions.Stochastic.ScalarStartLaw
