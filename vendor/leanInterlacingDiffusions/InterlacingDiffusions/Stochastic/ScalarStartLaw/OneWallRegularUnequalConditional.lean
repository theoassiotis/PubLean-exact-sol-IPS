module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularConditionalLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRankedInitialTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRankedCompactBoundOfSign
public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices
import Mathlib.Tactic

/-! The actual unequal regular block conditional compact-test law. All scalar
jets, cutoff limits, determinant bounds and the strict initial trace are proved;
no analytic epsilon-limit premise is supplied. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option quotPrecheck false
open Set Filter Matrix Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology CompactlySupported
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw
variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {mΩ₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}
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
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω - YB j s ω) inferInstance) (ℱ s) P}
  {y : Fin (n+1) → ℝ} {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (x : Fin (n+2) → ℝ)
  {XB : Fin (n+2) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω - XB i s ω) inferInstance) (ℱ s) P}
  (A : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) F (InterlacingWallIndices.unequal (n+1)) isLower wall x)

local notation "ι" => Fin (n+2) ⊕ Fin (n+1)
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "C" => A.charts
local notation "δ" => A.delta
local notation "S" => A.prefixes
local notation "τ" => lifetime F w δ C S
local notation "rnk" => unequalFlowRankEquiv (n+1)

include q₀ huv hSigma in
/-- The literal unequal ranked test is uniformly bounded on the weak
physical carrier and converges to its terminal test at strict interior
states. These analytic facts are independent of the initial law. -/
theorem actualUnequalRankedRegularBlockTest_bound_and_initial
    {K : Set (Fin (2*(n+1)+1) → ℝ)} (hK : IsCompact K)
    (hKI : K ⊆ scalarInteriorProduct I (2*(n+1)+1))
    (f : C_c((Fin (2*(n+1)+1) → ℝ),ℝ)) (hfK : tsupport f ⊆ K) :
    ( ∀ε>0,∀z∈regularRankedStateCarrier I wall rnk,
      ‖X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v rnk (K:=K) f ε z‖≤
        ‖f.toBoundedContinuousFunction‖) ∧
    ( ∀z : ι → ℝ,z ∘ rnk∈interiorStrictChamber I (2*(n+1)+1) →
      Tendsto (fun ε : ℝ => X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise
        u v rnk (K:=K) f ε z) (𝓝[>] (0:ℝ)) (𝓝 (f (z ∘ rnk)))) := by
  have hBound : ∀ε>0,∀z∈regularRankedStateCarrier I wall rnk,
      ‖X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v rnk (K:=K) f ε z‖≤
        ‖f.toBoundedContinuousFunction‖ := by
    intro ε hε z hz
    let zx : Fin (n+2) → ℝ := fun i => z (.inl i)
    let zy : Fin (n+1) → ℝ := fun j => z (.inr j)
    have heq : Sum.elim zx zy=z := by funext i; cases i <;> rfl
    have hxy : unequalInterlaces zx zy := by
      intro j
      constructor
      · have h := hz.1 (show (rnk).symm (.inl j.castSucc)≤(rnk).symm (.inr j) by
          simp only [Fin.le_def,unequalFlowRankEquiv_symm_val,unequalFlowRank,Fin.val_castSucc]; omega)
        simpa only [Function.comp_apply,Equiv.apply_symm_apply,InterlacingDiffusions.lower,InterlacingDiffusions.upper,zx,zy] using h
      · have h := hz.1 (show (rnk).symm (.inr j)≤(rnk).symm (.inl j.succ) by
          simp only [Fin.le_def,unequalFlowRankEquiv_symm_val,unequalFlowRank,Fin.val_succ]; omega)
        simpa only [Function.comp_apply,Equiv.apply_symm_apply,InterlacingDiffusions.lower,InterlacingDiffusions.upper,zx,zy] using h
    rw [← heq]
    exact X₀.norm_actualRankedRegularUnequalBlockTest_le Y₀ R D hNull₀ hc hk L hb hρ hNoise
      u v q₀ huv hSigma hK hKI f hfK hε zx zy hz.2.1 hz.2.2 hxy
  let U : LifetimeScalarKernelFamily a b E₀ hB₀ ℱ₀ hB₀a hind₀ :=
    (exists_lifetimeScalarKernelFamily_of_regular hB₀ ℱ₀ hB₀a hind₀
      (fun N _ hN => hNull₀ N hN) R hc E₀).some
  have hInit : ∀z : ι → ℝ,z ∘ rnk∈interiorStrictChamber I (2*(n+1)+1) →
      Tendsto (fun ε : ℝ => X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise
        u v rnk (K:=K) f ε z) (𝓝[>] (0:ℝ)) (𝓝 (f (z ∘ rnk))) := by
    intro z hz
    have hI (i : ι) : z i∈I := by
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hz.2 ((rnk).symm i)
    exact X₀.tendsto_actualRankedRegularBlockTest_initial_of_tendsto U Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv (Or.inl hSigma)
      ((tendsto_id : Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
      self_mem_nhdsWithin rnk hK hKI f f.continuous f.hasCompactSupport hfK hI hz.1 tendsto_const_nhds
  exact ⟨hBound,hInit⟩

include q₀ huv hSigma in
set_option maxHeartbeats 2200000 in
/-- The literal actual unequal regular block gives the conditional killed
compact-test identity on every earlier-filtration event. The retained physical
wall, true strict lifetime and canonical unequal ranks are unchanged. -/
theorem actualUnequalRegularKilledBlock_conditional_terminal_eq
    (hcross : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
         (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ s) P)
    (hInd : ∀i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    (hStart : unequalInterlaces x y)
    (hNull : ∀N : Set Ω,P N=0 → MeasurableSet[ℱ 0] N)
    {K : Set (Fin (2*(n+1)+1) → ℝ)} (hK : IsCompact K)
    (hKI : K⊆scalarInteriorProduct I (2*(n+1)+1))
    (f : C_c((Fin (2*(n+1)+1) → ℝ),ℝ)) (hfK : tsupport f⊆K)
    (s t : ℝ≥0) (hst : s<t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let State := state C F w δ S
    let Target := fun ω => if (t:WithTop ℝ≥0)<τ ω then f (State t ω ∘ rnk) else 0
    let Back := killedTest C F w δ S (fun _ z =>
      X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v rnk (K:=K) f ((t:ℝ)-s) z) s
    Integrable Target P ∧ Integrable Back P ∧
      (∫ω in A₀,Target ω ∂P)=(∫ω in A₀,Back ω ∂P) := by
  obtain ⟨hBound,hInit⟩ := actualUnequalRankedRegularBlockTest_bound_and_initial X₀ Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv hSigma hK hKI f hfK
  exact actualRankedRegularKilledBlock_conditional_terminal_eq X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hSigma F w x A rnk hK hKI f f.continuous hcross hjoint hInd
    (fun u v _ hL hU => InterlacingWallIndices.strictMono_unequal_rank_of_incidence u v hL hU)
    (monotone_unequalFlowRankEquiv hStart) hNull ‖f.toBoundedContinuousFunction‖ (norm_nonneg _) hBound hInit s t hst A₀ hA₀

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
