module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularRandomInitialBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointRandomSourceLaw
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalFibreCharts
public import InterlacingDiffusions.Stochastic.RandomInitialDualLifetime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularInteriorChartPrefix

/-! Construct the actual strict-fibre reference on the completed
initial-state and Brownian product used for the lower Doob change of law. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option quotPrecheck false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology CompactlySupported
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
open ScalarStartLaw ScalarTwoRegularSiegmundFamily

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F₀ : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ E)
  (hlu : l < u)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hB₀a hind₀)
  (hc : c ∈ Ioo l u)
  {n : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
  (hBi : iIndepFun (fun i ω t => B i t ω) P)
  (x : interiorStrictChamber (Ioo l u) (n+2)) (μ₀ : Measure (StrictUnequalInitialFibre x))
  [IsProbabilityMeasure μ₀]

local notation "I" => Ioo l u
local notation "Ξ" => InitialProductSpace μ₀ P
local notation "Pj" => (μ₀.prod P).completion
local notation "ℱj" => initialProductCompleteFiltration μ₀ P (driverVectorNaturalFiltration B hBm)
local notation "ℱl" => initialProductCompleteFiltration μ₀ P
  (driverVectorNaturalFiltration (B ∘ Sum.inr) (fun i => hBm (.inr i)))
local notation "K" => F₀.actualTwoRegularUnequalSemigroupKernel (n := n+1) hlu hNull₀ Lb hb R G hc
local notation "w" => InterlacingWallIndices.unequal (n+1)

variable {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

include hB hBi Dₗ Dᵤ hρ hNoise in
/-- Construct the same-basis random-start reference with the actual block
transition and with the two individual upper regulators. -/
theorem exists_twoRegularUnequalProductCouplingBasis_withInteriorCharts
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I) :
    let _ : IsProbabilityMeasure Pj := completion_probability (μ₀.prod P)
    let C (i : Fin (n+2) ⊕ Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := B i t ω.2
    ∃ C₀ : TwoRegularUnequalCouplingBasis Pj ℱj ℱl
        (fun i => C (.inl i)) a b l u x (fun ω => ω.1.val) K,
      ∃ (hC : ∀ i, IsBrownianReal (C i) Pj) (hCa : ∀ i, StronglyAdapted ℱj (C i))
        (hInd : ∀ i s t, s ≤ t → Indep
          (MeasurableSpace.comap (fun ω => C i t ω-C i s ω) inferInstance) (ℱj s) Pj)
        (κ : ℕ → Ξ → ℝ≥0), ∀ {r s : ℝ}, Icc r s ⊆ I → (∀ i, x.val i ∈ Ioo r s) →
          ∀ {T : ℝ≥0}, 0 < T → Nonempty (TwoLevelInteriorChartPrefixData Pj ℱj C hC hCa hInd
            a b w C₀.observation C₀.lowerPush C₀.upperPush κ C₀.lifetime r s T) := by
  let _ : IsProbabilityMeasure Pj := completion_probability (μ₀.prod P)
  let C (i : Fin (n+2) ⊕ Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := B i t ω.2
  let BL := B ∘ Sum.inr
  let hBLm : ∀ i t, Measurable (BL i t) := fun i => hBm (.inr i)
  have hLe : ℱl ≤ ℱj := initialProductComplete_driverFiltration_precomp_le μ₀ P B hBm Sum.inr
  obtain ⟨hC,hCa,hInd,hCross,hJoint⟩ := initialProductComplete_driverVector_contract μ₀ P B hB hBm hBi
  obtain ⟨_,hLCa,hLInd,_,_⟩ := initialProductComplete_driverVector_contract μ₀ P BL
    (fun i => hB (.inr i)) hBLm (hBi.precomp Sum.inr_injective)
  have hNullJ (N : Set Ξ) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ₀ P _ N hN
  have hNullL (N : Set Ξ) (hN : Pj N = 0) : MeasurableSet[ℱl 0] N :=
    initialProductCompleteFiltration_null_initial μ₀ P _ N hN
  have hPathInd (i : Fin (n+2)) (j : Fin (n+1)) :
      IndepFun (fun ω t => C (.inl i) t ω) (fun ω t => C (.inr j) t ω) Pj := by
    have hs := initialProductComplete_indepFun_snd_initial_snd μ₀ P
      (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω)
      (Measurable.of_eval (hBm (.inl i))) (Measurable.of_eval (hBm (.inr j)))
      (hBi.indepFun (show Sum.inl i ≠ Sum.inr j from Sum.inl_ne_inr))
    exact hs.comp measurable_id measurable_snd
  let y (ω : Ξ) : Fin (n+1) → ℝ := ω.1.val
  have hyA : StronglyMeasurable[ℱl 0] y :=
    (measurable_subtype_coe.comp (initialProductCompleteFiltration_initial_measurable μ₀ P _)).stronglyMeasurable
  let charts := (exists_unequalInitialCharts R.ordConnected D x).some
  have hLower (i : Fin (n+1)) :
      Nonempty (RandomInitialInteriorFamily Pj (C (.inr i)) (hC (.inr i)) ℱl (hLCa i) (hLInd i)
        a (fun r => deriv a r-b r) charts.dual (fun ω => y ω i)) :=
    exists_randomInitialInteriorFamily_yw (hC (.inr i)) ℱl (hLCa i) (hLInd i)
      (fun N _ => hNullL N) R.dual Ly hyb hρ 2 (sqrt_two_noise_bound hNoise) charts.dual _
      ((continuous_apply i).comp_stronglyMeasurable hyA) (fun ω => charts.lower_mem_dual 0 ω.1 i)
  let FL := fun i => (hLower i).some
  let Rlow (i : Fin (n+1)) : RandomInitialInteriorFamily Pj (C (.inr i)) (hC (.inr i)) ℱj
      (hCa (.inr i)) (hInd (.inr i)) a (fun r => deriv a r-b r) charts.dual (fun ω => y ω i) :=
    (FL i).enlargeFiltration hLe
  have hy (ω : Ξ) : StrictMono (y ω) := ω.1.strictMono
  obtain ⟨A⟩ := exists_stageConstruction (XB := fun i => C (.inl i))
    (hXB := fun i => hC (.inl i)) (hXBa := fun i => hCa (.inl i)) (hindX := fun i => hInd (.inl i))
    Rlow w x.val R hlu Dₗ Dᵤ hNullJ Lb hb hy
    (fun i => Ioo_subset_Icc_self (x.property.2 i))
    (fun ω => (ω.1.weak_incidence).1) (fun ω => (ω.1.weak_incidence).2)
  have hSum : Sum.elim (fun i => C (.inl i)) (fun i => C (.inr i)) = C := by
    funext i
    cases i <;> rfl
  let J := TwoRegularUnequalCouplingBasis.of_stageConstruction
    C hC ℱj ℱl hCa hInd hLCa hLInd hLe x (fun ω => ω.1) FL A K
  let C₀ := J (by
    intro z₀ s t hst U hU
    exact unequal_killedLaw_eq_bind F₀ hlu hNull₀ Lb hb R G hc Rlow x.val A hy hPathInd
      (by rw [hSum]; exact hCross) (by rw [hSum]; exact hJoint)
      z₀ hst U hU)
  refine ⟨C₀,hC,hCa,hInd,RandomInitialDualClock.stageClock (RandomInitialDualClock.prefixes Rlow),?_⟩
  intro r s hI hX T hT
  exact A.exists_interiorChartPrefixData hy (fun N _ => hNullJ N) hI hX
    (fun ω i => ⟨(hX 0).1.trans_le (ω.1.hull i).1,(ω.1.hull i).2.trans_lt (hX (Fin.last (n+1))).2⟩)
    hT

include hB hBi Dₗ Dᵤ hρ hNoise in
/-- Construct the original strict-fibre killed source on the completed product. -/
theorem exists_twoRegularUnequalProductCouplingBasis
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I) :
    let _ : IsProbabilityMeasure Pj := completion_probability (μ₀.prod P)
    Nonempty (TwoRegularUnequalCouplingBasis Pj ℱj ℱl
      (fun i t (ω : Ξ) => B (.inl i) t ω.2) a b l u x (fun ω => ω.1.val) K) := by
  obtain ⟨A,_⟩ := exists_twoRegularUnequalProductCouplingBasis_withInteriorCharts
    F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc P B hB hBm hBi x μ₀ hρ hNoise Ly hyb
  exact ⟨A⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
