module

public import InterlacingDiffusions.Stochastic.C12IntegratedJoinedBlockMean
public import InterlacingDiffusions.Analysis.RegularNeumannEvenJets

/-! Stopped conditional means with genuine moving-wall cancellation and a
physical Neumann wall. Scalar row equations are used only on the actual compact
physical trace; no equation on the reflected continuation is imposed. -/
set_option maxSynthPendingDepth 4
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology NNReal BigOperators
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Analysis
namespace C12RowDeterminant
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Only the scalar equations at the current source coordinates are needed. -/
lemma backward_generator_at (K : I → ℝ → ℝ → I → ℝ) (D : I → Set (ℝ × ℝ))
    (hD : ∀ i, IsOpen (D i)) (J : ∀ i j, C12JetsOn (D i) (fun t r => K i t r j))
    (a b : I → ℝ → ℝ)
    (t : ℝ) (w : I → ℝ) (hw : (t,w) ∈ domain D)
    (hPDE : ∀ i j, (J i j).time t (w i) =
      a i (w i) * (J i j).hessian t (w i) 1 1 + b i (w i) * (J i j).space t (w i) 1) :
    (jets K D J).time t w = ∑ i,
      (a i (w i) * (jets K D J).hessian t w (Pi.single i 1) (Pi.single i 1) +
        b i (w i) * (jets K D J).space t w (Pi.single i 1)) := by
  have htime (i j : I) : HasDerivAt (fun s => K i s (w i) j)
      (a i (w i) * deriv (deriv (fun u => K i t u j)) (w i) +
        b i (w i) * deriv (fun u => K i t u j) (w i)) t := by
    rw [((J i j).scalar_hasDerivAt_space (hw i)).deriv,
      ((J i j).scalar_hasDerivAt_second (hD i) (hw i)).deriv,
      ← hPDE i j]
    exact (J i j).hasDerivAt_time t (w i) (hw i)
  have hd := hasDerivAt_rowKernelDet_diffusion_local K a b t w
    (scalar_first_eventually K D hD J t w hw)
    (fun i j => ((J i j).scalar_hasDerivAt_second (hD i) (hw i)).differentiableAt) htime
  have he := ((jets K D J).hasDerivAt_time t w hw).unique hd
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  rw [(jets K D J).coordinate_eq_deriv t w i hw,
    (jets K D J).coordinate_diag_eq_deriv_deriv (isOpen_domain D hD) t w i hw]

end C12RowDeterminant
namespace C12Block
/-- A physical-trace row equation suffices even when the continuation outside
that trace does not obey the diffusion equation. -/
lemma backward_generator_zero_at {nx ny : ℕ} (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ)
    (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JetsOn (D i) (fun τ r => diffusionBlockRows B p F phat mhat xp yp i τ r j))
    (a drift ahat drifthat : ℝ → ℝ) (θ t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ)
    (hw : (θ-t,w) ∈ C12RowDeterminant.domain D)
    (hPDE : ∀ i j, (J i j).time (θ-t) (w i) =
      diffusionBlockRowCoefficient a ahat i (w i) * (J i j).hessian (θ-t) (w i) 1 1 +
      diffusionBlockRowCoefficient drift drifthat i (w i) * (J i j).space (θ-t) (w i) 1) :
    (backwardJets B p F phat mhat xp yp D hD J θ).time t w + ∑ i,
      (diffusionBlockRowCoefficient a ahat i (w i) *
        (backwardJets B p F phat mhat xp yp D hD J θ).secondPartial i i t w +
       diffusionBlockRowCoefficient drift drifthat i (w i) *
        (backwardJets B p F phat mhat xp yp D hD J θ).partial i t w) = 0 := by
  change -(C12RowDeterminant.jets _ D J).time (θ-t) w + _ = 0
  rw [C12RowDeterminant.backward_generator_at _ D hD J
    (diffusionBlockRowCoefficient a ahat) (diffusionBlockRowCoefficient drift drifthat) (θ-t) w hw hPDE]
  change -_ + (∑ i, (diffusionBlockRowCoefficient a ahat i (w i) *
    (C12RowDeterminant.jets _ D J).hessian (θ-t) w (Pi.single i 1) (Pi.single i 1) +
    diffusionBlockRowCoefficient drift drifthat i (w i) *
    (C12RowDeterminant.jets _ D J).space (θ-t) w (Pi.single i 1))) = 0
  exact neg_add_cancel _
end C12Block

namespace C12IntegratedBlock
section CompactTerminal
variable {A : Type*} [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
variable {nx ny : ℕ} (μ : Measure A) [IsFiniteMeasure μ] (B : Matrix (Fin nx) (Fin ny) ℝ)
variable (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
variable (xp : A → Fin nx → ℝ) (yp : A → Fin ny → ℝ)
variable (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
variable (J : ∀ z i j, C12JetsOn (D i)
  (fun τ r => diffusionBlockRows B p F phat mhat (xp z) (yp z) i τ r j))
variable (θ : ℝ) (C : ContinuousFamily B p F phat mhat xp yp D hD J θ)
variable (f : A → ℝ) (hf : Continuous f)

/-- The genuine first coordinate of the signed integrated determinant is zero
when the actual scalar spatial jet of every entry in that row is zero. -/
lemma neumann_row (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) (hw : (t,w) ∈ domain D θ)
    (i : Fin nx ⊕ Fin ny)
    (hrow : ∀ z k, (J z i k).space (θ-t) (w i) 1 = 0) :
    (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).partial i t w = 0 := by
  rw [weightedJets_partial μ B p F phat mhat xp yp D hD J θ C f hf i t w hw]
  have hz (z : A) : (family B p F phat mhat xp yp D hD J θ z).partial i t w = 0 := by
    change (C12RowDeterminant.jets _ D (J z)).space (θ-t) w (Pi.single i 1) = 0
    exact C12RowDeterminant.first_coordinate_eq_zero_of_neumann_row _ D (J z) (θ-t) w hw.2 i (hrow z)
  simp_rw [hz,mul_zero]
  exact integral_zero _ _

omit [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] in
/-- Actual zero Neumann derivatives of the primal density and full CDF give
zero scalar jets in the entire upper block row, including its speed factor. -/
lemma primal_row_space_eq_zero (τ r : ℝ) (i : Fin nx) (hr : (τ,r)∈D (.inl i))
    (hp : ∀ z k, HasDerivAt (fun x => p τ x (xp z k)) 0 r)
    (hF : ∀ z k, HasDerivAt (fun x => F τ x (yp z k)) 0 r) :
    ∀ z k, (J z (.inl i) k).space τ r 1 = 0 := by
  intro z k
  have hj := (J z (.inl i) k).scalar_hasDerivAt_space hr
  cases k with
  | inl k => exact hj.unique (hp z k)
  | inr k =>
    have hd := ((hF z k).sub_const (B i k)).const_mul (mhat (yp z k))
    apply hj.unique
    convert hd using 1 <;> simp [diffusionBlockRows]

/-- Scalar A/B Neumann conditions at a physical wall cancel the actual
spatial term of the signed integrated determinant. -/
lemma primal_neumann (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) (hw : (t,w)∈domain D θ)
    (i : Fin nx)
    (hp : ∀ z k, HasDerivAt (fun r => p (θ-t) r (xp z k)) 0 (w (.inl i)))
    (hF : ∀ z k, HasDerivAt (fun r => F (θ-t) r (yp z k)) 0 (w (.inl i))) :
    (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).partial (.inl i) t w = 0 :=
  neumann_row μ B p F phat mhat xp yp D hD J θ C f hf t w hw (.inl i)
    (primal_row_space_eq_zero B p F phat mhat xp yp D J (θ-t) (w (.inl i)) i (hw.2 (.inl i)) hp hF)

/-- Actual signed integration preserves the row equation at this source point. -/
lemma generator_zero_at (a drift ahat drifthat : ℝ → ℝ)
    (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) (hw : (t,w) ∈ domain D θ)
    (hPDE : ∀ z i j, (J z i j).time (θ-t) (w i) =
      diffusionBlockRowCoefficient a ahat i (w i) * (J z i j).hessian (θ-t) (w i) 1 1 +
      diffusionBlockRowCoefficient drift drifthat i (w i) * (J z i j).space (θ-t) (w i) 1) :
    (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).time t w + ∑ i,
      (diffusionBlockRowCoefficient a ahat i (w i) *
        (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).secondPartial i i t w +
       diffusionBlockRowCoefficient drift drifthat i (w i) *
        (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).partial i t w) = 0 := by
  apply C12JetsOn.weightedIntegral_generator_zero μ
    (family B p F phat mhat xp yp D hD J θ) (isOpen_domain D hD θ)
    C.value C.time C.space C.hessian f hf
    (fun i => diffusionBlockRowCoefficient a ahat i (w i))
    (fun i => diffusionBlockRowCoefficient drift drifthat i (w i)) hw
  intro z
  exact C12Block.backward_generator_zero_at B p F phat mhat (xp z) (yp z) D hD (J z)
    a drift ahat drifthat θ t w hw.2 (hPDE z)

end CompactTerminal
end C12IntegratedBlock
end InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic
open Analysis
/-- The original sqrt(2a) generator uses scalar equations only at the current
physical source coordinates. -/
lemma integratedBlock_prefix_generator_zero_at
    {A : Type*} [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    {nx ny : ℕ} (μ : Measure A) [IsFiniteMeasure μ] (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : A → Fin nx → ℝ) (yp : A → Fin ny → ℝ)
    (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ z i j, C12JetsOn (D i) (fun τ r => diffusionBlockRows B p F phat mhat (xp z) (yp z) i τ r j))
    (θ : ℝ) (C : C12IntegratedBlock.ContinuousFamily B p F phat mhat xp yp D hD J θ)
    (f : A → ℝ) (hf : Continuous f) (a drift ahat drifthat : ℝ → ℝ)
    (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) (hw : (t,w) ∈ C12IntegratedBlock.domain D θ)
    (hPDE : ∀ z i j, (J z i j).time (θ-t) (w i) =
      diffusionBlockRowCoefficient a ahat i (w i) * (J z i j).hessian (θ-t) (w i) 1 1 +
      diffusionBlockRowCoefficient drift drifthat i (w i) * (J z i j).space (θ-t) (w i) 1)
    (ha : ∀ i, 0 ≤ diffusionBlockRowCoefficient a ahat i (w i)) :
    c12OnPrefixGenerator (C12IntegratedBlock.weightedJets μ B p F phat mhat xp yp D hD J θ C f hf)
      (fun i => diffusionBlockRowCoefficient drift drifthat i (w i))
      (fun i => diffusionBlockRowCoefficient (fun r => Real.sqrt (2*a r))
        (fun r => Real.sqrt (2*ahat r)) i (w i)) t w = 0 := by
  apply c12OnPrefixGenerator_eq_zero_of_diagonal
  have h := C12IntegratedBlock.generator_zero_at μ B p F phat mhat xp yp D hD J θ C f hf
    a drift ahat drifthat t w hw hPDE
  convert h using 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases i with
  | inl i =>
    change (1/2:ℝ)*(Real.sqrt (2*a (w (.inl i))))^2*_+_ = a (w (.inl i))*_+_
    rw [C12Block.half_sqrt_two_sq _ (show 0 ≤ a (w (.inl i)) from ha (.inl i))]
  | inr i =>
    change (1/2:ℝ)*(Real.sqrt (2*ahat (w (.inr i))))^2*_+_ = ahat (w (.inr i))*_+_
    rw [C12Block.half_sqrt_two_sq _ (show 0 ≤ ahat (w (.inr i)) from ha (.inr i))]

/-- Actual stopped increments have zero integral on every earlier event.
Moving contacts use differentiated cumulative duality and speed symmetry;
physical contacts use the genuine zero spatial row. PDEs are required only
on the actual compact prefix trace, including its physical wall. -/
theorem joinedPrefix_integrated_regular_block_closed_exit_setIntegral_increment_zero
    {Ω A : Type*} {mΩ : MeasurableSpace Ω}
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {nx ny : ℕ}
    (brownian : (Fin nx ⊕ Fin ny) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (brownian i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (brownian i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => brownian i t ω - brownian i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => brownian i t ω - brownian i s ω) (fun ω => brownian j t ω - brownian j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        (brownian i t ω - brownian i s ω,brownian j t ω - brownian j s ω)) inferInstance) (ℱ s) P)
    (a drift ahat drifthat : ℝ → ℝ)
    (lower upper : Fin nx → Ω → C(ℝ≥0, ℝ))
    (cutX : Fin nx → Ω → ℝ≥0) (cutY : Fin ny → Ω → ℝ≥0)
    (X : ∀ i, ReflectedPrefixEquation P (brownian (.inl i)) (hB (.inl i)) ℱ (hBa (.inl i)) (hind (.inl i))
      (fun r => Real.sqrt (2*a r)) drift (lower i) (upper i) (cutX i))
    (Y : ∀ j, UnreflectedPrefixEquation P (brownian (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
      (fun r => Real.sqrt (2*ahat r)) drifthat (cutY j))
    (κ : Ω → ℝ≥0) (hκX : ∀ i, ∀ᵐ ω ∂P, κ ω ≤ cutX i ω)
    (hκY : ∀ j, ∀ᵐ ω ∂P, κ ω ≤ cutY j ω)
    (μ : Measure A) [IsFiniteMeasure μ] (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : A → Fin nx → ℝ) (yp : A → Fin ny → ℝ)
    (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ z i j, C12JetsOn (D i) (fun τ r => diffusionBlockRows B p F phat mhat (xp z) (yp z) i τ r j))
    (θ : ℝ)
    (hv : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × A =>
      diffusionBlockRows B p F phat mhat (xp q.2) (yp q.2) i q.1.1 q.1.2 j) (D i ×ˢ univ))
    (hjt : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × A => (J q.2 i j).time q.1.1 q.1.2) (D i ×ˢ univ))
    (hjx : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × A => (J q.2 i j).space q.1.1 q.1.2) (D i ×ˢ univ))
    (hjxx : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × A => (J q.2 i j).hessian q.1.1 q.1.2) (D i ×ˢ univ))
    (f : A → ℝ) (hf : Continuous f)
    (C : Set (ℝ × ((Fin nx ⊕ Fin ny) → ℝ))) (hC : IsCompact C)
    (hCU : C ⊆ C12IntegratedBlock.domain D θ)
    (htrace : ∀ᵐ ω ∂P, ∀ s ≤ κ ω,
      ((s : ℝ),Sum.elim (fun i => (X i).path s ω) (fun j => (Y j).path s ω)) ∈ C)
    (hPDE : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ z i j,
      (J z i j).time (θ-s) (Sum.elim (fun k => (X k).path s ω) (fun l => (Y l).path s ω) i) =
        diffusionBlockRowCoefficient a ahat i
          (Sum.elim (fun k => (X k).path s ω) (fun l => (Y l).path s ω) i) *
          (J z i j).hessian (θ-s) (Sum.elim (fun k => (X k).path s ω) (fun l => (Y l).path s ω) i) 1 1 +
        diffusionBlockRowCoefficient drift drifthat i
          (Sum.elim (fun k => (X k).path s ω) (fun l => (Y l).path s ω) i) *
          (J z i j).space (θ-s) (Sum.elim (fun k => (X k).path s ω) (fun l => (Y l).path s ω) i) 1)
    (hcontactL : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, (X i).path s ω = lower i ω s →
      (∃ j, (X i).path s ω = (Y j).path s ω) ∨
        (∀ z k, (J z (.inl i) k).space (θ-s) ((X i).path s ω) 1 = 0))
    (hcontactU : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, (X i).path s ω = upper i ω s →
      (∃ j, (X i).path s ω = (Y j).path s ω) ∨
        (∀ z k, (J z (.inl i) k).space (θ-s) ((X i).path s ω) 1 = 0))
    (hapos : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i,
      0 ≤ diffusionBlockRowCoefficient a ahat i
        (Sum.elim (fun k => (X k).path s ω) (fun j => (Y j).path s ω) i))
    (hm : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ j, mhat ((Y j).path s ω) ≠ 0)
    (hCDF : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ j z k,
      HasDerivAt (fun r => F (θ-s) r (yp z k))
        (-phat (θ-s) (yp z k) ((Y j).path s ω)) ((Y j).path s ω))
    (hsym : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ j z k,
      phat (θ-s) (yp z k) ((Y j).path s ω) * mhat (yp z k) =
        phat (θ-s) ((Y j).path s ω) (yp z k) * mhat ((Y j).path s ω))
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T s t : ℝ≥0) (hst : s ≤ t)
    (hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q T ω) ≤ κ ω)
    (N : (Fin nx ⊕ Fin ny) → ℝ≥0)
    (hnoise : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ κ ω,
      ‖diffusionBlockRowCoefficient (fun r => Real.sqrt (2*a r)) (fun r => Real.sqrt (2*ahat r)) i
        (Sum.elim (fun k => (X k).path s ω) (fun j => (Y j).path s ω) i)‖ ≤ (N i : ℝ))
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let Q : ℝ → ((Fin nx ⊕ Fin ny) → ℝ) → ℝ := fun s w =>
      ∫ z, f z * C12Block.test B p F phat mhat (xp z) (yp z) (θ-s) w ∂μ
    let ρ (r : ℝ≥0) (ω : Ω) := min r (boundedClosedExitTime q T ω)
    let W (r : ℝ≥0) (ω : Ω) := Sum.elim (fun i => (X i).path r ω) (fun j => (Y j).path r ω)
    let D₀ (ω : Ω) := Q (ρ t ω) (W (ρ t ω) ω) - Q (ρ s ω) (W (ρ s ω) ω)
    Integrable D₀ P ∧ (∫ ω in A₀, D₀ ω ∂P) = 0 := by
  let Cj := C12IntegratedBlock.continuousFamily_of_rows B p F phat mhat xp yp D hD J θ hv hjt hjx hjxx
  let K := C12IntegratedBlock.weightedJets μ B p F phat mhat xp yp D hD J θ Cj f hf
  let σ : (Fin nx ⊕ Fin ny) → ℝ → ℝ := diffusionBlockRowCoefficient (fun r => Real.sqrt (2*a r)) (fun r => Real.sqrt (2*ahat r))
  let b : (Fin nx ⊕ Fin ny) → ℝ → ℝ := diffusionBlockRowCoefficient drift drifthat
  have hNX (ω : Ω) (s : ℝ≥0)
      (hs : ((s : ℝ),Sum.elim (fun i => (X i).path s ω) (fun j => (Y j).path s ω)) ∈ C)
      (hmω : ∀ j, mhat ((Y j).path s ω) ≠ 0)
      (hCDFω : ∀ j z k, HasDerivAt (fun r => F (θ-s) r (yp z k))
        (-phat (θ-s) (yp z k) ((Y j).path s ω)) ((Y j).path s ω))
      (hsymω : ∀ j z k, phat (θ-s) (yp z k) ((Y j).path s ω) * mhat (yp z k) =
        phat (θ-s) ((Y j).path s ω) (yp z k) * mhat ((Y j).path s ω))
      (i : Fin nx) (j : Fin ny) (hxy : (X i).path s ω = (Y j).path s ω) :
      K.partial (.inl i) s (Sum.elim (fun k => (X k).path s ω) (fun l => (Y l).path s ω)) = 0 := by
    apply C12IntegratedBlock.reflecting μ B p F phat mhat xp yp D hD J θ Cj f hf
      s (fun k => (X k).path s ω) (fun l => (Y l).path s ω) (hCU hs) i j hxy (hmω j)
    · intro z k
      rw [← hxy]
      have hrow := (J z (.inl i) (.inl k)).scalar_hasDerivAt_space
        ((hCU hs).2 (.inl i))
      exact hrow.differentiableAt
    · exact hCDFω j
    · exact hsymω j
  have hnL : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, (X i).path s ω = lower i ω s →
      K.partial (.inl i) s (Sum.elim (fun k => (X k).path s ω) (fun j => (Y j).path s ω)) = 0 := by
    filter_upwards [htrace,hcontactL,hm,hCDF,hsym] with ω htr hc hmω hfω hsω s hs i hwall
    rcases hc s hs i hwall with ⟨j,hxy⟩ | hzero
    · exact hNX ω s (htr s hs) (hmω s hs) (hfω s hs) (hsω s hs) i j hxy
    · exact C12IntegratedBlock.neumann_row μ B p F phat mhat xp yp D hD J θ Cj f hf
        s _ (hCU (htr s hs)) (.inl i) hzero
  have hnU : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, (X i).path s ω = upper i ω s →
      K.partial (.inl i) s (Sum.elim (fun k => (X k).path s ω) (fun j => (Y j).path s ω)) = 0 := by
    filter_upwards [htrace,hcontactU,hm,hCDF,hsym] with ω htr hc hmω hfω hsω s hs i hwall
    rcases hc s hs i hwall with ⟨j,hxy⟩ | hzero
    · exact hNX ω s (htr s hs) (hmω s hs) (hfω s hs) (hsω s hs) i j hxy
    · exact C12IntegratedBlock.neumann_row μ B p F phat mhat xp yp D hD J θ Cj f hf
        s _ (hCU (htr s hs)) (.inl i) hzero
  have hgen : ∀ᵐ ω ∂P, ∀ s ≤ κ ω,
      c12OnPrefixGenerator K (fun i => b i (Sum.elim (fun k => (X k).path s ω) (fun j => (Y j).path s ω) i))
        (fun i => σ i (Sum.elim (fun k => (X k).path s ω) (fun j => (Y j).path s ω) i)) s
        (Sum.elim (fun k => (X k).path s ω) (fun j => (Y j).path s ω)) = 0 := by
    filter_upwards [htrace,hapos,hPDE] with ω htr ha hpde s hs
    exact integratedBlock_prefix_generator_zero_at μ B p F phat mhat xp yp D hD J θ Cj f hf
      a drift ahat drifthat s _ (hCU (htr s hs)) (hpde s hs) (ha s hs)
  exact joinedPrefix_local_closed_exit_setIntegral_increment_zero brownian hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY
    K hcross hjoint (C12IntegratedBlock.isOpen_domain D hD θ) C hC hCU htrace hnL hnU hgen
    q hqa hqc T s t hst hcut N hnoise A₀ hA₀


end InterlacingDiffusions.Stochastic
