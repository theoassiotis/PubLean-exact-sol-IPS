import Section6DonorBasis
import Section6DonorReference

/-! Constructing the Section 6.5 array on an independently initialized
completed Brownian basis from an arbitrary strict top law. -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory InterlacingDiffusions
open LaguerreGeneral.Internal InterlacingDiffusions.Multilevel
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}

/-- An arbitrary strict initial top law extends to the Gibbs array.
Only the source scalar and adjacent kernel identifications are supplied. -/
theorem section6ExistsReference_on_canonical_basis
    {I : Set ℝ} (z : ∀ n, GTInteriorRow I n)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n))
    [∀ n, IsMarkovKernel (link n)]
    (C : ℕ → MultilevelUpperCoefficients)
    (N : ℕ) (hN : 0 < N) {a b : ℝ → ℝ} (R₀ : ScalarDiffusionRegularOn a b I)
    (R : ∀ n < N, GTSourceRowRegularity I (C n))
    (rows : ∀ n (hn : n < N),
      GTLiteralSourceAdjacent (hB₀ := hB₀) (hBa₀ := hBa₀) (hind₀ := hind₀) K link C n (R n hn))
    (ν : Measure (GTInteriorRow I N)) [IsProbabilityMeasure ν] :
    let m := ν ⊗ₘ lowerRowsLink link N
    let c := section6CanonicalDriver_contract m
    let d := section6CanonicalInitial_contract m z
    let B := section6CanonicalDriver m
    let ℱ := section6CanonicalFiltration m
    let ξ := section6CanonicalInitial m z
    GTPhysicalBottomSource (B 0 0) (c.1 0 0) ℱ (c.2.1 0 0) (c.2.2.1 0 0) R₀
        d.2.2.2.2 (z 0) (K 0) →
      ∃ (noise : ∀ n, Section6CanonicalSample m → GTPhysicalPath n)
        (ref : GTReferenceFamily (section6CanonicalMeasure m) ℱ),
        GTReferenceThrough (B := B) (hB := c.1) (hBa := c.2.1) (hind := c.2.2.1)
          z R₀.isOpen K link ξ noise C N N ref ∧
        GTProposition31Conclusion (μ := section6CanonicalMeasure m) z K link N ν ref.raw
          (fun n t => ((ref n).adapted t).mono (ℱ.le t)) ∧
        ∀ T, Nonempty (GTSuppliedBottomPrefix (section6CanonicalMeasure m) (B 0 0) (c.1 0 0)
          ℱ (c.2.1 0 0) (c.2.2.1 0 0) a b (ref 0).path (ref 0).lowerPush (ref 0).upperPush (fun _ => T)) := by
  intro m c d B ℱ ξ base
  exact section6ExistsReference_of_source (B := B) (hB := c.1) (hBa := c.2.1) (hind := c.2.2.1)
    z K link ξ C N hN R₀ d.2.2.2.2 base R rows d.1 ν d.2.1 d.2.2.1 d.2.2.2.1

end ExactSolIPS.Reuse
