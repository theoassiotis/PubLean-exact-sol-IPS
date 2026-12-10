module

public import InterlacingDiffusions.Stochastic.C12IntegratedReflectedRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgePrimitiveSpatial
public import InterlacingDiffusions.Analysis.EdgeBackwardDeterminantParametric

/-! The compact stopped Itô step for both literal edge determinants.
The only permitted contacts before the stopping time are on predecessor
faces. Auxiliary walls are avoided by the choice of the compact prefix. -/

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
local notation "D₁" => Set.prod (Ioi (0 : ℝ)) I
local notation "E₁" => fun upper (i : Fin (n+1)) => edgeScalarEntryBySide upper I (p i)

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
set_option maxHeartbeats 1400000 in
/-- The exact compact-terminal edge determinant action has zero stopped
increment on each past event for genuine original-driver reflected prefixes. -/
theorem actualEdgeDeterminant_stopped_setIntegral_increment_zero_of_entry_jets
    (side : Bool) (J : ∀ i j : Fin (n+1), ParametricC12JetsOn D₁
      (fun (y : I) t x => E₁ side i ((i.val : ℤ)-j.val) t x y.val))
    (hPDE : ∀ (y : I) i j t, 0 < t → ∀ x ∈ I,
      ((J i j).jets y).time t x = a x * ((J i j).jets y).hessian t x 1 1 +
        d i x * ((J i j).jets y).space t x 1)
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
  let K (z : A) := edgeKernelRow (E₁ side) (fun j => (y z j).val)
  let D (_ : Fin (n+1)) := D₁
  have hD (i : Fin (n+1)) : IsOpen (D i) := isOpen_Ioi.prod (regular i).isOpen
  let H (i j : Fin (n+1)) : C12JointFamilyOn (D i) (fun z r x => K z i r x j) :=
    { jets := fun z => (J i j).jets (y z j)
      value := (J i j).continuous_value.comp (continuous_fst.prodMk ((hy j).comp continuous_snd)).continuousOn
        (fun _ hz => ⟨hz.1,mem_univ _⟩)
      time := (J i j).continuous_time.comp (continuous_fst.prodMk ((hy j).comp continuous_snd)).continuousOn
        (fun _ hz => ⟨hz.1,mem_univ _⟩)
      space := (J i j).continuous_space.comp (continuous_fst.prodMk ((hy j).comp continuous_snd)).continuousOn
        (fun _ hz => ⟨hz.1,mem_univ _⟩)
      hessian := (J i j).continuous_hessian.comp (continuous_fst.prodMk ((hy j).comp continuous_snd)).continuousOn
        (fun _ hz => ⟨hz.1,mem_univ _⟩) }
  have hCU' : C ⊆ C12IntegratedRows.domain D θ := fun w hw i =>
    ⟨(hCU w hw).1,(hCU w hw).2 i⟩
  have ha' : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ i, 0 ≤ a ((S i).path r ω) := by
    filter_upwards [htrace] with ω htr r hr i
    exact ((regular i).positive _ ((hCU _ (htr r hr)).2 i)).le
  have hPDE' : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ z i j,
      ((H i j).jets z).time (θ-r) ((S i).path r ω) =
        a ((S i).path r ω) * ((H i j).jets z).hessian (θ-r) ((S i).path r ω) 1 1 +
        d i ((S i).path r ω) * ((H i j).jets z).space (θ-r) ((S i).path r ω) 1 := by
    filter_upwards [htrace] with ω htr r hr z i j
    have hw := hCU _ (htr r hr)
    exact hPDE (y z j) i j (θ-r) hw.1 _ (hw.2 i)
  have hcontact' : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ i,
      (S i).path r ω = lower i ω r ∨ (S i).path r ω = upper i ω r →
      ∀ z, (∀ j, ((H i j).jets z).space (θ-r) ((S i).path r ω) 1 = 0) ∨
        ∃ j ≠ i, ∃ k : ℝ, ∀ c, ((H i c).jets z).space (θ-r) ((S i).path r ω) 1 =
          k * K z j (θ-r) ((S j).path r ω) c := by
    filter_upwards [htrace,hcontact] with ω htr hct r hr i hi z
    have hw := hCU _ (htr r hr)
    obtain ⟨k,rfl,he⟩ := hct r hr i hi
    right
    refine ⟨k.castSucc, fun h => ?_, -Real.exp (b₁ k.succ*(θ-r)),fun j => ?_⟩
    · have hh := congrArg Fin.val h
      simp only [Fin.val_castSucc,Fin.val_succ] at hh
      omega
    · have h1 := ((H k.succ j).jets z).scalar_hasDerivAt_space (t := θ-r)
        (x := (S k.succ).path r ω) ⟨hw.1,hw.2 k.succ⟩
      have h2 := actualEdgeScalarEntry_start_deriv d families dual regular hNull hanchor hscale
        a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side hw.1 (hw.2 k.succ) (y z j).prop k j
      rw [← he]
      exact h1.unique h2
  have hN (i : Fin (n+1)) : ∃ N : ℝ≥0, ∀ w ∈ C,
      ‖Real.sqrt (2*a (w.2 i))‖ ≤ (N : ℝ) := by
    have hc : ContinuousOn (fun w : ℝ × (Fin (n+1) → ℝ) => a (w.2 i)) C :=
      (regular i).diffusion.continuousOn.comp ((continuous_apply i).comp continuous_snd).continuousOn
        (fun w hw => (hCU w hw).2 i)
    obtain ⟨N,hN⟩ := hC.exists_bound_of_continuousOn ((continuousOn_const.mul hc).sqrt)
    exact ⟨(max N 0).toNNReal,fun w hw => (hN w hw).trans (by
      rw [Real.coe_toNNReal _ (le_max_right _ _)]
      exact le_max_left _ _)⟩
  choose N hN₁ using hN
  have hnoise (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ r ≤ κ ω,
      ‖Real.sqrt (2*a ((S i).path r ω))‖ ≤ (N i : ℝ) :=
    htrace.mono (fun ω htr r hr => hN₁ i _ (htr r hr))
  exact reflectedPrefix_integrated_rows_closed_exit_setIntegral_increment_zero B hB ℱ hBa hind
    hcross hjoint (fun _ => a) d S μ f hf K D hD H θ C hC hCU' htrace ha' hPDE' hcontact'
    q hqa hqc T s t hst hcut N hnoise A₀ hA₀

end InterlacingDiffusions.Stochastic.ScalarStartLaw
