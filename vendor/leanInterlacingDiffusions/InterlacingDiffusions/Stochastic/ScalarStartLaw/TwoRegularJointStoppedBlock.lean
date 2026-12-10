module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointHealthy
public import InterlacingDiffusions.Stochastic.C12IntegratedRegularBlockMean

/-! Compact-time stopped determinant calculation on the genuine two-wall
stage, with its exact open lower and closed upper carriers. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {nx n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion (Ioo l u) (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices (Fin nx) (Fin (n+1))) (δ : ℕ → ℝ) (x : Fin nx → ℝ)
  {XB : Fin nx → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX (fun z => Real.sqrt (2*a z)) b
    l u (scalarInteriorHorizon j) (lower F w δ j) (upper F w δ j) (fun i _ => x i))

set_option quotPrecheck false
local notation "Idx" => (Fin nx ⊕ Fin (n+1))
local notation "σ" => (fun r => Real.sqrt (2*a r))
local notation "bhat" => (fun r => deriv a r-b r)
local notation "κ" => (fun j => DualInterlacingClock.stageClock F (δ j) j)
local notation "Z" => (rawState F w δ x S)

/-- The compact terminal block has zero increment on every earlier
filtration event once its scalar row jets are known. Moving contacts
cancel by differentiated cumulative duality and speed symmetry. At the
left and right physical contacts the respective Neumann rows cancel. -/
theorem stoppedBlock_setIntegral_increment_zero
    (hcross : ∀ i k : Idx, i ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω - (Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB k) t ω - (Sum.elim XB YB k) s ω) P)
    (hjoint : ∀ i k : Idx, i ≠ k → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω - (Sum.elim XB YB i) s ω,
         (Sum.elim XB YB k) t ω - (Sum.elim XB YB k) s ω)) inferInstance) (ℱ s) P)
    (G : ScalarTwoRegularExtension a b l u)
    {A : Type*} [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] (rank : Matrix (Fin nx) (Fin (n+1)) ℝ)
    (p cdf phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : A → Fin nx → ℝ) (yp : A → Fin (n+1) → ℝ)
    (hyp : ∀ z k, yp z k ∈ Ioo l u)
    (U : Set ℝ) (hU : IsOpen U) (hIU : Icc l u ⊆ U)
    (J : ∀ i k : Idx, C12JointFamilyOn
      (Ioi (0 : ℝ) ×ˢ (Sum.elim (fun _ : Fin nx => U) (fun _ : Fin (n+1) => Ioo l u) i))
      (fun z : A => fun r v => diffusionBlockRows rank p cdf phat mhat (xp z) (yp z) i r v k))
    (hPDE : ∀ (z : A) (i k : Idx) r v, 0 < r →
      v ∈ Sum.elim (fun _ : Fin nx => Icc l u) (fun _ : Fin (n+1) => Ioo l u) i →
      ((J i k).jets z).time r v =
        a v * ((J i k).jets z).hessian r v 1 1 +
        diffusionBlockRowCoefficient b bhat i v * ((J i k).jets z).space r v 1)
    (hWallL : ∀ (z : A) (i : Fin nx) (k : Idx) r, 0 < r →
      ((J (.inl i) k).jets z).space r l 1 = 0)
    (hWallU : ∀ (z : A) (i : Fin nx) (k : Idx) r, 0 < r →
      ((J (.inl i) k).jets z).space r u 1 = 0)
    (hm : ∀ v ∈ Ioo l u, mhat v ≠ 0)
    (hCDF : ∀ (z : A) (k : Fin (n+1)) r v, 0 < r → v ∈ Ioo l u →
      HasDerivAt (fun h => cdf r h (yp z k)) (-phat r (yp z k) v) v)
    (hsym : ∀ r v v', 0 < r → v ∈ Ioo l u → v' ∈ Ioo l u →
      phat r v v' * mhat v = phat r v' v * mhat v')
    (f : A → ℝ) (hf : Continuous f)
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) (j : ℕ) :
    let Q (s' : ℝ≥0) (v : Idx → ℝ) :=
      ∫ z, f z * C12Block.test rank p cdf phat mhat (xp z) (yp z) (θ-s') v ∂μ
    let r (t' : ℝ≥0) (ω : Ω) := min t' (κ j ω)
    let D (ω : Ω) := Q (r t ω) (Z j (r t ω) ω) - Q (r s ω) (Z j (r s ω) ω)
    Integrable D P ∧ (∫ ω in A₀, D ω ∂P) = 0 := by
  let C₀ : Idx → Set ℝ := Sum.elim (fun _ => Icc l u) (fun k => Icc ((E k).lower j) ((E k).upper j))
  let C : Set (ℝ × (Idx → ℝ)) := Icc 0 (t : ℝ) ×ˢ univ.pi C₀
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_univ_pi fun i => by cases i <;> exact isCompact_Icc)
  let Dom : Idx → Set (ℝ × ℝ) :=
    fun i => Ioi 0 ×ˢ (Sum.elim (fun _ : Fin nx => U) (fun _ : Fin (n+1) => Ioo l u) i)
  have hD (i : Idx) : IsOpen (Dom i) := by
    cases i with
    | inl i => exact isOpen_Ioi.prod hU
    | inr k => exact isOpen_Ioi.prod isOpen_Ioo
  have hCU : C ⊆ C12IntegratedBlock.domain Dom θ := by
    intro v hv
    have htime : 0 < θ-v.1 := sub_pos.mpr (hv.1.2.trans_lt htθ)
    refine ⟨htime,fun i => ⟨htime,?_⟩⟩
    cases i with
    | inl i => exact hIU (mem_univ_pi.mp hv.2 (.inl i))
    | inr k => exact (E k).inside j (mem_univ_pi.mp hv.2 (.inr k))
  let q := DualInterlacingClock.stageSensor F (δ j) j
  let H := scalarInteriorHorizon j
  let κ' (ω : Ω) := min t (κ j ω)
  let X (i : Fin nx) := (S j).equation i
  let Y := DualInterlacingClock.equations F (δ j) j
  have hκ (ω : Ω) : κ' ω ≤ κ j ω := min_le_right _ _
  have hT (ω : Ω) : κ' ω ≤ scalarInteriorHorizon j :=
    (hκ ω).trans (DualInterlacingClock.stageClock_le_horizon F (δ j) j ω)
  have hTrace (ω : Ω) (r : ℝ≥0) (hr : r ≤ κ' ω) : ((r : ℝ), Z j r ω) ∈ C := by
    refine ⟨⟨r.coe_nonneg, by exact_mod_cast hr.trans (min_le_left _ _)⟩,mem_univ_pi.mpr ?_⟩
    intro i
    have hm0 := rawState_mem F w δ x S j ω r (hr.trans (hκ ω))
    cases i with
    | inl i => exact hm0.1 i
    | inr k => exact hm0.2 k
  let brownian : Idx → ℝ≥0 → Ω → ℝ := Sum.elim XB YB
  let hBrownian : ∀ i, IsBrownianReal (brownian i) P := fun i => by cases i with
    | inl i => exact hXB i
    | inr i => exact hYB i
  let hAdapted : ∀ i, StronglyAdapted ℱ (brownian i) := fun i => by cases i with
    | inl i => exact hXBa i
    | inr i => exact hYBa i
  let hInd : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => brownian i t ω-brownian i s ω) inferInstance) (ℱ s) P :=
    fun i => by cases i with
    | inl i => exact hindX i
    | inr i => exact hindY i
  let K (z : A) (i k : Idx) := (J i k).jets z
  have hPos (ω : Ω) (r : ℝ≥0) (hr : r ≤ κ' ω) : 0 < θ-(r : ℝ) :=
    (hCU (hTrace ω r hr)).1
  have hYmem (ω : Ω) (r : ℝ≥0) (hr : r ≤ κ' ω) (k : Fin (n+1)) : Z j r ω (.inr k) ∈ Ioo l u :=
    (E k).inside j ((rawState_mem F w δ x S j ω r (hr.trans (hκ ω))).2 k)
  have hP (ω : Ω) (r : ℝ≥0) (hr : r ≤ κ' ω) (z : A) (i k : Idx) :
      (K z i k).time (θ-r) (Z j r ω i) =
        diffusionBlockRowCoefficient a a i (Z j r ω i) * (K z i k).hessian (θ-r) (Z j r ω i) 1 1 +
        diffusionBlockRowCoefficient b bhat i (Z j r ω i) * (K z i k).space (θ-r) (Z j r ω i) 1 := by
    cases i with
    | inl i => exact hPDE z (.inl i) k _ _ (hPos ω r hr) ((S j).domain i ω r)
    | inr i => exact hPDE z (.inr i) k _ _ (hPos ω r hr) (hYmem ω r hr i)
  have hContactL (ω : Ω) (r : ℝ≥0) (hr : r ≤ κ' ω) (i : Fin nx)
      (he : Z j r ω (.inl i) = lower F w δ j i ω r) :
      (∃ k, Z j r ω (.inl i) = Z j r ω (.inr k)) ∨
        (∀ z k, (K z (.inl i) k).space (θ-r) (Z j r ω (.inl i)) 1 = 0) := by
    rcases (contacts_are_ranked_or_physical F w δ x S j ω r (hr.trans (hκ ω)) i).1 he with ⟨_,h⟩ | ⟨k,_,h⟩
    · right
      change Z j r ω (.inl i) = l at h
      intro z k
      rw [h]
      exact hWallL z i k _ (hPos ω r hr)
    · exact Or.inl ⟨k,h⟩
  have hContactU (ω : Ω) (r : ℝ≥0) (hr : r ≤ κ' ω) (i : Fin nx)
      (he : Z j r ω (.inl i) = upper F w δ j i ω r) :
      (∃ k, Z j r ω (.inl i) = Z j r ω (.inr k)) ∨
        (∀ z k, (K z (.inl i) k).space (θ-r) (Z j r ω (.inl i)) 1 = 0) := by
    rcases (contacts_are_ranked_or_physical F w δ x S j ω r (hr.trans (hκ ω)) i).2 he with ⟨_,h⟩ | ⟨k,_,h⟩
    · right
      change Z j r ω (.inl i) = u at h
      intro z k
      rw [h]
      exact hWallU z i k _ (hPos ω r hr)
    · exact Or.inl ⟨k,h⟩
  have ha (v : ℝ) (hv : v ∈ Icc l u) : 0 ≤ a v := by
    rw [← G.diffusion_eq hv]
    exact (G.regular.positive v (mem_univ _)).le
  have hApos (ω : Ω) (r : ℝ≥0) (hr : r ≤ κ' ω) (i : Idx) :
      0 ≤ diffusionBlockRowCoefficient a a i (Z j r ω i) := by
    cases i with
    | inl i => exact ha _ ((S j).domain i ω r)
    | inr k => exact ha _ (Ioo_subset_Icc_self (hYmem ω r hr k))
  have hσ : ContinuousOn σ (Icc l u) :=
    ((continuousOn_const.mul (G.regular.diffusion.continuousOn.mono (subset_univ _))).sqrt).congr
      (fun r hr => congrArg (fun a : ℝ => Real.sqrt (2*a)) (G.diffusion_eq hr).symm)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ
  have hBdd (i : Idx) (ω : Ω) (r : ℝ≥0) (hr : r ≤ κ' ω) :
      ‖diffusionBlockRowCoefficient σ σ i (Z j r ω i)‖ ≤ (M.toNNReal : ℝ) := by
    cases i with
    | inl i => exact (hM _ ((S j).domain i ω r)).trans (Real.le_coe_toNNReal _)
    | inr k => exact (hM _ (Ioo_subset_Icc_self (hYmem ω r hr k))).trans (Real.le_coe_toNNReal _)
  have hCutEq (ω : Ω) : boundedClosedExitTime q H ω = κ j ω :=
    (DualInterlacingClock.stageClock_eq_boundedClosedExitTime F (δ j) j ω).symm
  have h := joinedPrefix_integrated_regular_block_closed_exit_setIntegral_increment_zero
    brownian hBrownian ℱ hAdapted hInd hcross hjoint a b a bhat
    (lower F w δ j) (upper F w δ j) (fun _ _ => scalarInteriorHorizon j) (fun _ => κ j)
    X Y κ' (fun _ => Eventually.of_forall hT) (fun _ => Eventually.of_forall hκ)
    μ rank p cdf phat mhat xp yp Dom hD K θ
    (fun i k => (J i k).value) (fun i k => (J i k).time)
    (fun i k => (J i k).space) (fun i k => (J i k).hessian) f hf C hC hCU
    (Eventually.of_forall hTrace) (Eventually.of_forall hP)
    (Eventually.of_forall hContactL) (Eventually.of_forall hContactU) (Eventually.of_forall hApos)
    (Eventually.of_forall fun ω r hr k => hm _ (hYmem ω r hr k))
    (Eventually.of_forall fun ω r hr k z m => hCDF z m _ _ (hPos ω r hr) (hYmem ω r hr k))
    (Eventually.of_forall fun ω r hr k z m => hsym _ _ _ (hPos ω r hr) (hyp z m) (hYmem ω r hr k))
    q (DualInterlacingClock.stageSensor_adapted F (δ j) j)
    (Eventually.of_forall (DualInterlacingClock.stageSensor_continuous F (δ j) j)) H
    s t hst (Eventually.of_forall fun ω => by rw [hCutEq])
    (fun _ => M.toNNReal) (fun i => Eventually.of_forall (hBdd i)) A₀ hA₀
  have hCut : boundedClosedExitTime q H = κ j := funext hCutEq
  dsimp only at h
  rw [hCut] at h
  exact h

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
