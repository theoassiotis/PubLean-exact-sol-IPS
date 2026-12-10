module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedPredeathSystem
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUnequalSemigroup
public import InterlacingDiffusions.Stochastic.RandomInitialDualTraceGeometry

/-! The supplied unequal SDER at a regular reflecting primal endpoint
has the actual source block transitions on the original filtration. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {mΩ₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion I isLower wall} {E₀ : ScalarInteriorExhaustion I c}
  (X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hB₀a hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)
  {n : ℕ}
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)

local notation "weak" => {z : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) | unequalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (insert wall I) I
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "Q" => actualOneWallUnequalSemigroupKernel (n := n)
  X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v

variable (z : interlacingLiveSet
    {p : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) | unequalInterlaces p.1 p.2} (insert wall I) I)
  (S : SuppliedOneWallPredeathSystem P B hB ℱ hBa hind a b I
    (InterlacingWallIndices.unequal (n+1)) isLower wall z.val.1 (fun _ => z.val.2))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)

include q₀ huv hSigma hNull hInd hcross hjoint hyb in
set_option maxHeartbeats 1500000 in
/-- Proposition 5.6 for a supplied unequal reflected system from a fixed
weakly interlacing live start. Both observations use the supplied strict
lower lifetime and the transition holds on every earlier event. -/
theorem suppliedFixedUnequalRegular_killedLaw_eq_bind
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    nnrealKilledCarrierMeasure (P.restrict A) z S.observation S.lifetime t =
      (nnrealKilledCarrierMeasure (P.restrict A) z S.observation S.lifetime s).bind (Q (t-s)) := by
  rcases hst.eq_or_lt with rfl | hst
  · have hzero : Q (s-s) = Kernel.id := by
      rw [tsub_self s,actualOneWallUnequalSemigroupKernel_zero]
    rw [hzero,Measure.id_comp]
  obtain ⟨E,hE⟩ := ScalarInteriorExhaustion.exists_with_initial_compact E₀ (Set.finite_range z.val.2).isCompact
    (Set.range_subset_iff.mpr z.property.2.2.2)
  have hY (i : Fin (n+1)) : z.val.2 i ∈ Ioo (E.lower 0) (E.upper 0) := hE ⟨i,rfl⟩
  let F (i : Fin (n+1)) := (ScalarWeakLaw.exists_regular_family_for_exhaustion
    (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i)) (fun N _ hN => hNull N hN)
    R.dual (recenterLowerExhaustion E (hY i))).some
  obtain ⟨hL,hU⟩ := InterlacingWallIndices.unequal_weak_incidence z.property.1
  obtain ⟨C⟩ := exists_stageConstruction
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i))
    F w isLower wall z.val.1 R D hNull
    (OneWallLifetimeKernelFamily.physicalWall_mem_closure (W := W))
    (fun r hr => W.strict_side_of_mem R.ordConnected D.endpoint_outside hr)
    hc hk q₀.property hSigma L hb hρ hNoise z.property.2.1 z.property.2.2.1 hL hU
  obtain ⟨hLife,hLower⟩ := suppliedFixedLower_agrees_before_death
    E hY F C.delta z.property.2.1 C.delta_pos C.delta_zero C.gap
    S.lower S.lower_adapted S.lifetime S.lifetime_isStoppingTime S.lower_initial
    (fun N _ hN => hNull N hN) S.lower_live S.lower_death S.lower_prefix Ly hyb hρ hNoise
  obtain ⟨hlife,hObs⟩ :=
    suppliedOneWall_predeathAgreement_of_lowerStages S F C hLife hLower R D L hb hρ hNoise
  let τ := lifetime F w C.delta C.charts C.prefixes
  let Z := fun (u : ℝ≥0) (ω : Ω) =>
    (path F w C.delta C.charts C.prefixes u ω,DualInterlacingClock.path F u ω)
  have ht (u : ℝ≥0) : MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω} :=
    measurableSet_lt measurable_const (lifetime_isStoppingTime F w C.delta C.charts C.prefixes).measurable'
  have he (u : ℝ≥0) :
      nnrealKilledCarrierMeasure (P.restrict A) z S.observation S.lifetime u =
        nnrealKilledCarrierMeasure (P.restrict A) z Z τ u :=
    nnrealKilledCarrierMeasure_congr_live z hlife hObs A u
      (by simpa only [Real.toNNReal_coe] using ht u)
  have hSum : Sum.elim (fun i => B (.inl i)) (fun j => B (.inr j)) = B := by
    funext i
    cases i <;> rfl
  have hTrans := unequalRegular_killedLaw_eq_bind X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hSigma F z.val.1 C (by simpa only [hSum] using hcross)
    (by simpa only [hSum] using hjoint) hInd z.property.1 z.property.2.1 hNull hst A hA
  rw [he t,he s,actualOneWallUnequalSemigroupKernel_pos X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    u v (t-s) (tsub_pos_of_lt hst)]
  have hz : unequalRegularInitialState F z.val.1 C z.property.1 z.property.2.1 = z := Subtype.ext rfl
  simpa only [hz] using hTrans

include q₀ huv hSigma hNull hInd hcross hjoint hyb in
/-- The actual killed measure of the fixed-start supplied system is
the block-Karlin–McGregor transition at all nonnegative observation times. -/
theorem suppliedFixedUnequalRegular_killedLaw_eq_kernel (t : ℝ≥0) :
    nnrealKilledCarrierMeasure P z S.observation S.lifetime t = Q t z := by
  have hz : ∀ᵐ ω ∂P, S.observation 0 ω = z.val := by
    filter_upwards [S.upper_initial,S.lower_initial] with ω hx hy
    change (S.upper 0 ω,S.lower 0 ω) = z.val
    exact Prod.ext (funext hx) hy
  have h0 : nnrealKilledCarrierMeasure P z S.observation S.lifetime 0 = Measure.dirac z :=
    nnrealKilledCarrierMeasure_zero_eq_dirac P z S.observation S.lifetime hz S.ae_lifetime_pos
  rcases eq_zero_or_pos t with rfl | ht
  · rw [NNReal.coe_zero,h0,actualOneWallUnequalSemigroupKernel_zero,Kernel.id_apply]
  have h := suppliedFixedUnequalRegular_killedLaw_eq_bind X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hSigma B hB ℱ hBa hind z S hNull hInd hcross hjoint Ly hyb
    ht.le univ MeasurableSet.univ
  simp only [Measure.restrict_univ,NNReal.coe_zero,tsub_zero,h0] at h
  exact h.trans (Measure.dirac_bind (Kernel.measurable _) z)

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
