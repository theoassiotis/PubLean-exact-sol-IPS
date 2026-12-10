module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeStoppedBackward
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeBackwardDeterminantActual

/-! The compact stopped Itô step with the scalar entry jets discharged by
the actual Section 4 kernels. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open Analysis

variable {Ω A : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  {n : ℕ} {B₀ : ℝ≥0 → Ω → ℝ} {hB₀ : IsBrownianReal B₀ P}
  {ℱ : Filtration ℝ≥0 mΩ} {hB₀a : StronglyAdapted ℱ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  (d : Fin (n+1) → ℝ → ℝ)
  (families : ∀ i, LifetimeScalarKernelFamily a (d i) E hB₀ ℱ hB₀a hind₀)
  (dual : ∀ i : Fin n,
    LifetimeScalarKernelFamily a (fun z => deriv a z - d i.succ z) E hB₀ ℱ hB₀a hind₀)
  (regular : ∀ i, ScalarDiffusionRegularOn a (d i) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)
  (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
  (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
  (hb : ∀ i, ∀ z ∈ I, d i z = b₁ i*z+b₀ i)
  (hAdj : ∀ i : Fin n, d i.castSucc = fun z => deriv a z + d i.succ z)
  (v : I)
  (hL : ∀ i : Fin n, scalarFellerLowerSigma a (d i.succ) I anchor scale v.val = ⊤)
  (hU : ∀ i : Fin n, scalarFellerUpperSigma a (d i.succ) I anchor scale v.val = ⊤)

local notation "p" => actualEdgeRankDensity d families regular hNull hanchor hscale
local notation "E₁" => fun upper (i : Fin (n+1)) => edgeScalarEntryBySide upper I (p i)

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
/-- The stopped expectation for the literal Section 4 transition
determinant follows from the verified actual entry equations. The
stochastic assumptions concern only the genuine reflected prefixes. -/
theorem actualEdgeDeterminant_stopped_setIntegral_increment_zero (side : Bool)
    (B : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        (B i t ω - B i s ω,B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    {lower upper : Fin (n+1) → Ω → C(ℝ≥0, ℝ)} {κ : Ω → ℝ≥0}
    (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun x => Real.sqrt (2*a x)) (d i) (lower i) (upper i) κ)
    (μ : Measure A) [IsFiniteMeasure μ] (f : A → ℝ) (hf : Continuous f)
    (y : A → Fin (n+1) → I) (hy : ∀ j, Continuous (fun z => y z j))
    (θ : ℝ) (C : Set (ℝ × (Fin (n+1) → ℝ))) (hC : IsCompact C)
    (hCU : ∀ q ∈ C, 0 < θ-q.1 ∧ ∀ i, q.2 i ∈ I)
    (htrace : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ((r : ℝ),fun i => (S i).path r ω) ∈ C)
    (hcontact : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ i,
      (S i).path r ω = lower i ω r ∨ (S i).path r ω = upper i ω r →
      ∃ k : Fin n, i = k.succ ∧ (S i).path r ω = (S k.castSucc).path r ω)
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun r => q r ω)) (T s t : ℝ≥0) (hst : s ≤ t)
    (hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q T ω) ≤ κ ω)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let Q (r : ℝ) (w : Fin (n+1) → ℝ) :=
      ∫ z, f z * edgeDeterminant (E₁ side) (θ-r) w (fun j => (y z j).val) ∂μ
    let ρ (r : ℝ≥0) (ω : Ω) := min r (boundedClosedExitTime q T ω)
    let W (r : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (S i).path r ω
    let Δ (ω : Ω) := Q (ρ t ω) (W (ρ t ω) ω) - Q (ρ s ω) (W (ρ s ω) ω)
    Integrable Δ P ∧ (∫ ω in A₀, Δ ω ∂P) = 0 := by
  obtain ⟨J,hJ⟩ := exists_actualEdgeRank_backward_parametricJets d families dual regular hNull
    hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side
  exact actualEdgeDeterminant_stopped_setIntegral_increment_zero_of_entry_jets
    d families dual regular hNull hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU
    side J (fun y i j => hJ i j y) B hB hBa hind hcross hjoint S μ f hf y hy θ C hC hCU
    htrace hcontact q hqa hqc T s t hst hcut A₀ hA₀

end InterlacingDiffusions.Stochastic.ScalarStartLaw
