module

public import InterlacingDiffusions.Stochastic.C12IntegratedRegularBlockMean

/-! The signed compact Itô identity for a determinant with explicit scalar
rows and genuine reflecting prefixes in either level. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal Topology BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Analysis.C12RowDeterminant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A spatial coordinate derivative vanishes when the differentiated row
is proportional to a different row of the same determinant. -/
theorem first_coordinate_eq_zero_of_row_smul
    (K : ι → ℝ → ℝ → ι → ℝ) (D : ι → Set (ℝ × ℝ))
    (J : ∀ i j, C12JetsOn (D i) (fun t x => K i t x j))
    (t : ℝ) (x : ι → ℝ) (hx : (t,x) ∈ domain D) {i j : ι} (hij : i ≠ j)
    (k : ℝ) (hrow : ∀ c, (J i c).space t (x i) 1 = k * K j t (x j) c) :
    (jets K D J).space t x (Pi.single i 1) = 0 := by
  rw [first_coordinate K D J t x hx i]
  let M : Matrix ι ι ℝ := fun r c => K r t (x r) c
  have he : (fun c => deriv (fun r => K i t r c) (x i)) = k • M j := by
    funext c
    exact ((J i c).scalar_hasDerivAt_space (hx i)).deriv.trans (hrow c)
  change (M.updateRow i _).det = 0
  rw [he,Matrix.det_updateRow_smul,Matrix.det_updateRow_eq_zero hij.symm,mul_zero]

end InterlacingDiffusions.Analysis.C12RowDeterminant

namespace InterlacingDiffusions.Analysis.C12IntegratedRows
open InterlacingDiffusions.Stochastic

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace A]

/-- The common source domain of a determinant evaluated at remaining time. -/
def domain (D : ι → Set (ℝ × ℝ)) (θ : ℝ) : Set (ℝ × (ι → ℝ)) :=
  (fun p => (θ-p.1,p.2)) ⁻¹' C12RowDeterminant.domain D

theorem isOpen_domain (D : ι → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i)) (θ : ℝ) :
    IsOpen (domain D θ) :=
  C12JetsOn.isOpen_timeReverse_domain (C12RowDeterminant.isOpen_domain D hD) θ

variable (K : A → ι → ℝ → ℝ → ι → ℝ)
  (D : ι → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
  (J : ∀ i j, C12JointFamilyOn (D i) (fun z t x => K z i t x j)) (θ : ℝ)

/-- Use the canonical determinant jets while retaining their continuity in
the terminal parameter. -/
def backwardFamily : C12JointFamilyOn (domain D θ)
    (fun z t w => rowKernelDet (K z) (θ-t) w) :=
  ((C12JointFamilyOn.rowDeterminant K D hD J).timeReverse θ).replaceJets
    (isOpen_domain D hD θ) (fun z =>
      (C12RowDeterminant.jets (K z) D (fun i j => (J i j).jets z)).timeReverse θ)

section CompactTerminal
variable [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  (μ : Measure A) [IsFiniteMeasure μ] (f : A → ℝ) (hf : Continuous f)

local notation "H" => backwardFamily K D hD J θ

/-- The actual signed integral of the determinant against a continuous
test on the compact terminal space. -/
def weightedJets : C12JetsOn (domain D θ)
    (fun t w => ∫ z, f z * rowKernelDet (K z) (θ-t) w ∂μ) :=
  C12JetsOn.weightedIntegral μ (H).jets f hf (isOpen_domain D hD θ) (H).value (H).time (H).space (H).hessian

theorem weighted_partial_eq_zero {t : ℝ} {w : ι → ℝ} (hw : (t,w) ∈ domain D θ)
    (i : ι) (hrow : ∀ z, (∀ c, ((J i c).jets z).space (θ-t) (w i) 1 = 0) ∨
      ∃ j ≠ i, ∃ k : ℝ, ∀ c, ((J i c).jets z).space (θ-t) (w i) 1 = k * K z j (θ-t) (w j) c) :
    (weightedJets K D hD J θ μ f hf).partial i t w = 0 := by
  rw [weightedJets,C12JetsOn.weightedIntegral_partial μ (H).jets
    (isOpen_domain D hD θ) (H).value (H).time (H).space (H).hessian f hf i hw]
  have hz (z : A) : ((H).jets z).partial i t w = 0 := by
    change (C12RowDeterminant.jets (K z) D (fun j c => (J j c).jets z)).space
      (θ-t) w (Pi.single i 1) = 0
    rcases hrow z with hzero | ⟨j,hji,k,hscale⟩
    · exact C12RowDeterminant.first_coordinate_eq_zero_of_neumann_row
        (K z) D (fun j c => (J j c).jets z) (θ-t) w hw i hzero
    · exact C12RowDeterminant.first_coordinate_eq_zero_of_row_smul
        (K z) D (fun j c => (J j c).jets z) (θ-t) w hw (Ne.symm hji) k hscale
  simp_rw [hz,mul_zero]
  exact integral_zero _ _

theorem weighted_generator_zero {t : ℝ} {w : ι → ℝ}
    (hw : (t,w) ∈ domain D θ) (a b : ι → ℝ → ℝ)
    (ha : ∀ i, 0 ≤ a i (w i))
    (hPDE : ∀ z i j, ((J i j).jets z).time (θ-t) (w i) =
      a i (w i) * ((J i j).jets z).hessian (θ-t) (w i) 1 1 +
      b i (w i) * ((J i j).jets z).space (θ-t) (w i) 1) :
    c12OnPrefixGenerator (weightedJets K D hD J θ μ f hf)
      (fun i => b i (w i)) (fun i => Real.sqrt (2*a i (w i))) t w = 0 := by
  apply c12OnPrefixGenerator_eq_zero_of_diagonal
  simp only [C12Block.half_sqrt_two_sq _ (ha _)]
  apply C12JetsOn.weightedIntegral_generator_zero μ (H).jets
    (isOpen_domain D hD θ) (H).value (H).time (H).space (H).hessian f hf
    (fun i => a i (w i)) (fun i => b i (w i)) hw
  intro z
  let Q := C12RowDeterminant.jets (K z) D (fun i j => (J i j).jets z)
  change -Q.time (θ-t) w + ∑ i, (a i (w i) * Q.hessian (θ-t) w
    (Pi.single i 1) (Pi.single i 1) + b i (w i) * Q.space (θ-t) w (Pi.single i 1)) = 0
  rw [C12RowDeterminant.backward_generator_at (K z) D hD (fun i j => (J i j).jets z)
    a b (θ-t) w hw (hPDE z)]
  exact neg_add_cancel _

end CompactTerminal
end InterlacingDiffusions.Analysis.C12IntegratedRows

namespace InterlacingDiffusions.Stochastic

open Analysis

set_option maxHeartbeats 900000 in
/-- The compact backward determinant has zero stopped increment on every
past event. Contacts can occur in either level. Each contact is discharged
by a zero row derivative or by proportionality to a different row. -/
theorem reflectedPrefix_integrated_rows_closed_exit_setIntegral_increment_zero
    {ι A Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        (B i t ω - B i s ω,B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (a b : ι → ℝ → ℝ) {lower upper : ι → Ω → C(ℝ≥0, ℝ)} {κ : Ω → ℝ≥0}
    (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun x => Real.sqrt (2*a i x)) (b i) (lower i) (upper i) κ)
    (μ : Measure A) [IsFiniteMeasure μ] (f : A → ℝ) (hf : Continuous f)
    (K : A → ι → ℝ → ℝ → ι → ℝ) (D : ι → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JointFamilyOn (D i) (fun z t x => K z i t x j)) (θ : ℝ)
    (C : Set (ℝ × (ι → ℝ))) (hC : IsCompact C) (hCU : C ⊆ C12IntegratedRows.domain D θ)
    (htrace : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ((s : ℝ),fun i => (S i).path s ω) ∈ C)
    (ha : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, 0 ≤ a i ((S i).path s ω))
    (hPDE : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ z i j,
      ((J i j).jets z).time (θ-s) ((S i).path s ω) =
        a i ((S i).path s ω) * ((J i j).jets z).hessian (θ-s) ((S i).path s ω) 1 1 +
        b i ((S i).path s ω) * ((J i j).jets z).space (θ-s) ((S i).path s ω) 1)
    (hcontact : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i,
      (S i).path s ω = lower i ω s ∨ (S i).path s ω = upper i ω s →
      ∀ z, (∀ c, ((J i c).jets z).space (θ-s) ((S i).path s ω) 1 = 0) ∨
        ∃ j ≠ i, ∃ k : ℝ, ∀ c, ((J i c).jets z).space (θ-s) ((S i).path s ω) 1 =
          k * K z j (θ-s) ((S j).path s ω) c)
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T s t : ℝ≥0) (hst : s ≤ t)
    (hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q T ω) ≤ κ ω)
    (N : ι → ℝ≥0)
    (hnoise : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ‖Real.sqrt (2*a i ((S i).path s ω))‖ ≤ (N i : ℝ))
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let Q (s : ℝ) (w : ι → ℝ) := ∫ z, f z * rowKernelDet (K z) (θ-s) w ∂μ
    let ρ (r : ℝ≥0) (ω : Ω) := min r (boundedClosedExitTime q T ω)
    let W (r : ℝ≥0) (ω : Ω) (i : ι) := (S i).path r ω
    let Δ (ω : Ω) := Q (ρ t ω) (W (ρ t ω) ω) - Q (ρ s ω) (W (ρ s ω) ω)
    Integrable Δ P ∧ (∫ ω in A₀, Δ ω ∂P) = 0 := by
  let L := C12IntegratedRows.weightedJets K D hD J θ μ f hf
  have hn : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ i,
      (S i).path r ω = lower i ω r ∨ (S i).path r ω = upper i ω r →
        L.partial i r (fun j => (S j).path r ω) = 0 := by
    filter_upwards [htrace,hcontact] with ω htr hct r hr i hi
    exact C12IntegratedRows.weighted_partial_eq_zero K D hD J θ μ f hf
      (hCU (htr r hr)) i (hct r hr i hi)
  have hgen : ∀ᵐ ω ∂P, ∀ r ≤ κ ω,
      c12OnPrefixGenerator L (fun i => b i ((S i).path r ω))
        (fun i => Real.sqrt (2*a i ((S i).path r ω))) r (fun i => (S i).path r ω) = 0 := by
    filter_upwards [htrace,ha,hPDE] with ω htr hapos hEq r hr
    exact C12IntegratedRows.weighted_generator_zero K D hD J θ μ f hf
      (hCU (htr r hr)) a b (hapos r hr) (hEq r hr)
  exact reflectedPrefix_c12_local_closed_exit_setIntegral_increment_zero
    B hB ℱ hBa hind hcross hjoint S L (C12IntegratedRows.isOpen_domain D hD θ)
    C hC hCU htrace (hn.mono fun _ hw r hr i hi => hw r hr i (Or.inl hi))
    (hn.mono fun _ hw r hr i hi => hw r hr i (Or.inr hi)) hgen
    q hqa hqc T s t hst hcut N hnoise A₀ hA₀

end InterlacingDiffusions.Stochastic
