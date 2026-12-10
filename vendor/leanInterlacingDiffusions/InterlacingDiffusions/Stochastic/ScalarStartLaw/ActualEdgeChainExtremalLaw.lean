module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeChainTransition
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeExtremalLaw

/-! The source Corollary 4.3 for the recursively constructed edge chains. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeChain

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B i t sample-B i s sample) inferInstance) (ℱ s) P}
  {I : Set ℝ} {a : ℝ → ℝ} {d : Fin (n+1) → ℝ → ℝ}
  {side : Bool} {x : Fin (n+1) → ℝ}
  (W : ActualEdgeChain hB hBa hind I a d side (fun _ => x))
  (regular : ∀ i, ScalarDiffusionRegularOn a (d i) I)
  {anchor : ℝ} (E : ScalarInteriorExhaustion I anchor) (hanchor : anchor ∈ I)
  (hx : ∀ i, x i ∈ I)
  (hInd : ∀ i : Fin n, IndepFun (fun sample r => B i.succ r sample)
    (fun sample r => B i.castSucc r sample) P)
  {B₀ : ℝ≥0 → Ω → ℝ} {hB₀ : IsBrownianReal B₀ P}
  {hB₀a : StronglyAdapted ℱ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B₀ t sample-B₀ s sample) inferInstance) (ℱ s) P}
  (families : ∀ i, LifetimeScalarKernelFamily a (d i) E hB₀ ℱ hB₀a hind₀)
  (dual : ∀ i : Fin n,
    LifetimeScalarKernelFamily a (fun z => deriv a z - d i.succ z) E hB₀ ℱ hB₀a hind₀)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  {scale : ℝ} (hscale : 0 < scale)
  (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
  (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
  (hb : ∀ i, ∀ z ∈ I, d i z = b₁ i*z+b₀ i)
  (hAdj : ∀ i : Fin n, d i.castSucc = fun z => deriv a z + d i.succ z)
  (v : I)
  (hL : ∀ i : Fin n, scalarFellerLowerSigma a (d i.succ) I anchor scale v.val = ⊤)
  (hU : ∀ i : Fin n, scalarFellerUpperSigma a (d i.succ) I anchor scale v.val = ⊤)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun sample => B i t sample - B i s sample)
      (fun sample => B j t sample - B j s sample) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => (B i t sample - B i s sample,B j t sample - B j s sample))
      inferInstance) (ℱ s) P)

include E hanchor hx hInd families dual hNull hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU hcross hjoint in
/-- The Corollary 4.3 tail probabilities of the actual edge chain. The
scalar polynomial moments and the finite-horizon SDER path envelope
are derived in the transition law. -/
theorem extremal_probability (T : ℝ≥0) (hT : 0 < T) {z : ℝ} (hz : z ∈ I) :
    P.real {sample | if side then z ≤ W.path T sample (Fin.last n)
      else W.path T sample (Fin.last n) ≤ z} =
      edgeExtremalDeterminant side I (actualEdgeRankDensity d families regular hNull hanchor hscale)
        T x z := by
  obtain ⟨hNN, hLaw⟩ := W.determinant_law regular E hanchor hx hInd families dual hNull hscale
    a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU hcross hjoint T hT
  exact actualEdge_extremal_probability_of_transition d families regular hNull hanchor hscale
    a₂ a₁ a₀ b₁ b₀ ha hb side (NNReal.coe_pos.mpr hT) x hx hz
    (W.path T) ((W.adapted T).measurable.mono (ℱ.le T) le_rfl) hNN hLaw

end InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeChain
