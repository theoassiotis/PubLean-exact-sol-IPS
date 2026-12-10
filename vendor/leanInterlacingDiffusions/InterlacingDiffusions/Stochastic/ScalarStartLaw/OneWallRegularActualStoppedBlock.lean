module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularActualKilledBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularIntegratedJoinedBlockMean
public import InterlacingDiffusions.Analysis.C12IntegralOn
import Mathlib.Tactic

/-! Actual conditional stopped means at every constructed regular stage.
The compact terminal subtype and the deterministic compact physical trace are
constructed here; no stopped-mean premise is supplied. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw

/-- A chart of a second same-wall exhaustion fits strictly inside one test
chart, both as a physical interval and inside its reflected open extension. -/
lemma exists_regular_test_chart {I : Set ℝ} {isLower : Bool} {wall : ℝ}
    (W V : ScalarOneWallExhaustion I isLower wall) (j : ℕ) :
    ∃ m, Icc (V.lower j) (V.upper j) ⊆ Icc (W.lower m) (W.upper m) ∧
      Icc (V.lower j) (V.upper j) ⊆
        ScalarStartLaw.OneWallLifetimeKernelFamily.oneWallRegularExtendedInterval isLower wall (W.cutoff m) := by
  obtain ⟨m,hm⟩ := W.covers (V.cutoff j) (V.cutoff_mem j)
  refine ⟨m,?_,?_⟩
  · intro x hx
    cases isLower
    · change W.cutoff m ≤ x ∧ x ≤ wall
      change V.cutoff j ≤ x ∧ x ≤ wall at hx
      change W.cutoff m < V.cutoff j at hm
      exact ⟨hm.le.trans hx.1,hx.2⟩
    · change wall ≤ x ∧ x ≤ W.cutoff m
      change wall ≤ x ∧ x ≤ V.cutoff j at hx
      change V.cutoff j < W.cutoff m at hm
      exact ⟨hx.1,hx.2.trans hm.le⟩
  · intro x hx
    cases isLower
    · change W.cutoff m < x ∧ x < 2*wall-W.cutoff m
      change V.cutoff j ≤ x ∧ x ≤ wall at hx
      change W.cutoff m < V.cutoff j at hm
      have hg : W.cutoff m<wall := W.wall_gap m
      constructor <;> linarith [hx.1,hx.2]
    · change 2*wall-W.cutoff m < x ∧ x < W.cutoff m
      change wall ≤ x ∧ x ≤ V.cutoff j at hx
      change V.cutoff j < W.cutoff m at hm
      have hg : wall<W.cutoff m := W.wall_gap m
      constructor <;> linarith [hx.1,hx.2]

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
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤))
  {nx n : ℕ} [Nonempty (Fin nx)]
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω - YB j s ω) inferInstance) (ℱ s) P}
  {y : Fin (n+1) → ℝ} {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices (Fin nx) (Fin (n+1))) (x : Fin nx → ℝ)
  {XB : Fin nx → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω - XB i s ω) inferInstance) (ℱ s) P}
  (A : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) F w isLower wall x)

local notation "ι" => Fin nx ⊕ Fin (n+1)
local notation "C" => A.charts
local notation "δ" => A.delta
local notation "S" => A.prefixes
local notation "κ" => clock F w δ C S
local notation "τ" => lifetime F w δ C S
local notation "raw" => rawState C F w δ S
local notation "Q" => X₀.actualProductBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v


include q₀ huv hEnd in
set_option maxHeartbeats 2500000 in
/-- The actual continuous compact-terminal block test has zero stopped
increment at every constructed regular stage, on every earlier event.
The opposite endpoint supplies the scalar Siegmund identity. -/
theorem actualProductBlockCutoff_setIntegral_increment_zero_of_endpoint
    (hcross : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
         (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ s) P)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX⊆I)
    (hKY : IsCompact KY) (hKYI : KY⊆I)
    (μ : Measure (ι → ℝ)) (hμ : μ≤volume.restrict (blockTerminalBox nx (n+1) KX KY))
    (rank : Matrix (Fin nx) (Fin (n+1)) ℝ) (f : (ι → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (s t : ℝ≥0) (hst : s≤t) (htθ : (t:ℝ)<θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) (j : ℕ) :
    Integrable (fun ω => cutoffTest C F w δ S (Q μ rank f θ) t j ω-
      cutoffTest C F w δ S (Q μ rank f θ) s j ω) P ∧
    (∫ω in A₀, cutoffTest C F w δ S (Q μ rank f θ) t j ω-
      cutoffTest C F w δ S (Q μ rank f θ) s j ω ∂P)=0 := by
  let H := blockTerminalBox nx (n+1) KX KY
  have hH : IsCompact H := isCompact_univ_pi fun i => by cases i <;> assumption
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have hμfin : μ univ<⊤ := (hμ univ).trans_lt (by simpa only [Measure.restrict_apply_univ] using hH.measure_lt_top (μ := volume))
  let _ : IsFiniteMeasure μ := ⟨hμfin⟩
  let ν : Measure H := μ.comap Subtype.val
  let _ : IsFiniteMeasure ν := isFiniteMeasure_compactSubtype μ hH
  have hsupp : ∀ᵐ z ∂μ,z∈H := ae_mono hμ (ae_restrict_mem hH.measurableSet)
  have hres : μ.restrict H=μ := Measure.restrict_eq_self_of_ae_mem hsupp
  let xp (z : H) (i : Fin nx) : I := ⟨z.val (.inl i),hKXI (mem_univ_pi.mp z.property (.inl i))⟩
  let yp (z : H) (i : Fin (n+1)) : I := ⟨z.val (.inr i),hKYI (mem_univ_pi.mp z.property (.inr i))⟩
  have hxp (i : Fin nx) : Continuous (fun z => xp z i) :=
    ((continuous_apply (Sum.inl i : ι)).comp continuous_subtype_val).subtype_mk _
  have hyp (i : Fin (n+1)) : Continuous (fun z => yp z i) :=
    ((continuous_apply (Sum.inr i : ι)).comp continuous_subtype_val).subtype_mk _
  obtain ⟨m,hmPhys,hmExt⟩ := exists_regular_test_chart W A.charts.inner j
  let Box : ι → Set ℝ := Sum.elim (fun _ => Icc (A.charts.inner.lower j) (A.charts.inner.upper j))
    (fun k => Icc ((E k).lower j) ((E k).upper j))
  let ZC : Set (ℝ × (ι → ℝ)) := Icc 0 (t:ℝ) ×ˢ (univ.pi Box)
  have hZC : IsCompact ZC := isCompact_Icc.prod (isCompact_univ_pi fun i => by cases i <;> exact isCompact_Icc)
  let Dom : ι → Set (ℝ × ℝ) := Sum.elim
    (fun _ => Ioi (0:ℝ) ×ˢ OneWallLifetimeKernelFamily.oneWallRegularExtendedInterval isLower wall (W.cutoff m))
    (fun _ => Ioi (0:ℝ) ×ˢ I)
  have hCU : ZC⊆C12IntegratedBlock.domain Dom θ := by
    intro z hz
    have htime : 0<θ-z.1 := by linarith [hz.1.2]
    refine ⟨htime,?_⟩
    intro i
    cases i with
    | inl i => exact ⟨htime,hmExt (mem_univ_pi.mp hz.2 (.inl i))⟩
    | inr i => exact ⟨htime,(E i).inside j (mem_univ_pi.mp hz.2 (.inr i))⟩
  have hCX : ∀z∈ZC,∀i : Fin nx,z.2 (.inl i)∈Icc (W.lower m) (W.upper m) :=
    fun z hz i => hmPhys (mem_univ_pi.mp hz.2 (.inl i))
  let κ' (ω : Ω) := min t (κ j ω)
  have hκ (ω : Ω) : κ' ω≤κ j ω := min_le_right _ _
  let brownian : ι → ℝ≥0 → Ω → ℝ := Sum.elim XB YB
  let hBrownian : ∀i,IsBrownianReal (brownian i) P := fun i => by cases i with
    | inl i => exact hXB i
    | inr i => exact hYB i
  let hAdapted : ∀i,StronglyAdapted ℱ (brownian i) := fun i => by cases i with
    | inl i => exact hXBa i
    | inr i => exact hYBa i
  let hInd : ∀i s t,s≤t → Indep
      (MeasurableSpace.comap (fun ω => brownian i t ω-brownian i s ω) inferInstance) (ℱ s) P :=
    fun i => by cases i with
    | inl i => exact hindX i
    | inr i => exact hindY i
  let X := fun i => (S j).equation i
  let Y := DualInterlacingClock.equations F (δ j) j
  have hκX (i : Fin nx) : ∀ᵐω ∂P, κ' ω≤scalarInteriorHorizon j :=
    Eventually.of_forall fun ω => (hκ ω).trans (clock_le_horizon F w δ C S j ω)
  have hκY (i : Fin (n+1)) : ∀ᵐω ∂P, κ' ω≤DualInterlacingClock.stageClock F (δ j) j ω :=
    Eventually.of_forall fun ω => (hκ ω).trans (clock_le_lower F w δ C S j ω)
  have htrace : ∀ᵐω ∂P,∀r≤κ' ω,
      ((r:ℝ),Sum.elim (fun i => (X i).path r ω) (fun k => (Y k).path r ω))∈ZC := by
    apply Eventually.of_forall
    intro ω r hr
    refine ⟨⟨r.coe_nonneg,by exact_mod_cast hr.trans (min_le_left _ _)⟩,mem_univ_pi.mpr ?_⟩
    intro i
    cases i with
    | inl i => exact rawX_mem_inner F w δ C S A.delta_pos A.gap j ω r (hr.trans (hκ ω)) i
    | inr i =>
      have hh := DualInterlacingClock.walls_bounds F (δ j) j ω r i
      rw [DualInterlacingClock.walls_eq_raw F (δ j) j ω ((hr.trans (hκ ω)).trans (clock_le_lower F w δ C S j ω))] at hh
      exact hh
  have hcontacts : ∀ω r, r≤κ' ω → ∀i : Fin nx,
      ((X i).path r ω=lower F w δ C j i ω r →
        (∃k,(X i).path r ω=(Y k).path r ω) ∨ (X i).path r ω=wall) ∧
      ((X i).path r ω=upper F w δ C j i ω r →
        (∃k,(X i).path r ω=(Y k).path r ω) ∨ (X i).path r ω=wall) := by
    intro ω r hr i
    have hh := contacts_are_ranked_or_physical F w δ C S A.delta_pos A.gap j ω r (hr.trans (hκ ω)) i
    constructor
    · intro hw
      rcases hh.1 hw with hp | ⟨k,hk,hxy⟩
      · exact Or.inr hp.2
      · exact Or.inl ⟨k,hxy⟩
    · intro hw
      rcases hh.2 hw with hp | ⟨k,hk,hxy⟩
      · exact Or.inr hp.2
      · exact Or.inl ⟨k,hxy⟩
  have hcut : ∀ᵐω ∂P,min t (boundedClosedExitTime (sensor F w δ C S j) (scalarInteriorHorizon j) ω)≤κ' ω :=
    Eventually.of_forall fun ω => le_rfl
  have hmean := X₀.actualRegular_joinedPrefix_integrated_block_closed_exit_setIntegral_increment_zero
    Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ hEnd u v huv m
    brownian hBrownian ℱ hAdapted hInd hcross hjoint
    (lower F w δ C j) (upper F w δ C j) (fun _ _ => scalarInteriorHorizon j)
    (fun _ => DualInterlacingClock.stageClock F (δ j) j) X Y κ' hκX hκY ν rank xp yp hxp hyp
    θ (fun z : H => f z.val) (hf.comp continuous_subtype_val) ZC hZC hCU hCX htrace
    (Eventually.of_forall fun ω r hr i => (hcontacts ω r hr i).1)
    (Eventually.of_forall fun ω r hr i => (hcontacts ω r hr i).2)
    (sensor F w δ C S j) (sensor_adapted F w δ C S j)
    (Eventually.of_forall (sensor_continuous F w δ C S j)) (scalarInteriorHorizon j) s t hst hcut A₀ hA₀
  have hQ (r : ℝ≥0) (z : ι → ℝ) :
      (∫z' : H,f z'.val*C12Block.test rank
        (fun η x y => X₀.averagedDensity Y₀ hNull₀ R D L hb hρ hNoise hc hk η.toNNReal u v x y)
        (fun η x y => X₀.absorbedRealCDF η.toNNReal x y)
        (actualLifetimeRegularDensityReal Y₀ R.dual hNull₀ hc (one_div_pos.mpr (mul_pos (R.positive c hc) hk)))
        (scalarScaleDensity a b c k) (fun i => (xp z' i).val) (fun i => (yp z' i).val) (θ-r) z ∂ν) =
      Q μ rank f θ r z := by
    let g (z' : ι → ℝ) := f z'*C12Block.test rank
      (fun η x y => X₀.averagedDensity Y₀ hNull₀ R D L hb hρ hNoise hc hk η.toNNReal u v x y)
      (fun η x y => X₀.absorbedRealCDF η.toNNReal x y)
      (actualLifetimeRegularDensityReal Y₀ R.dual hNull₀ hc (one_div_pos.mpr (mul_pos (R.positive c hc) hk)))
      (scalarScaleDensity a b c k) (fun i => z' (.inl i)) (fun i => z' (.inr i)) (θ-r) z
    change (∫z' : H,g z'.val ∂μ.comap Subtype.val)=_
    rw [integral_subtype_comap hH.measurableSet g]
    rw [show μ.restrict H=μ from hres]
    unfold OneWallLifetimeKernelFamily.actualProductBlockTest productBlockTest
    apply integral_congr_ae
    exact Eventually.of_forall fun z' => by
      dsimp only [g]
      congr 1
      rw [C12Block.test_eq_rowKernelDet]
      rfl

  dsimp only at hmean
  simp_rw [hQ] at hmean
  exact hmean

include q₀ huv hSigma in
set_option maxHeartbeats 2500000 in
/-- The compact stopped identity with infinite opposite primal Feller Sigma. -/
theorem actualProductBlockCutoff_setIntegral_increment_zero
    (hcross : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
         (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ s) P)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX⊆I)
    (hKY : IsCompact KY) (hKYI : KY⊆I)
    (μ : Measure (ι → ℝ)) (hμ : μ≤volume.restrict (blockTerminalBox nx (n+1) KX KY))
    (rank : Matrix (Fin nx) (Fin (n+1)) ℝ) (f : (ι → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (s t : ℝ≥0) (hst : s≤t) (htθ : (t:ℝ)<θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) (j : ℕ) :
    Integrable (fun ω => cutoffTest C F w δ S (Q μ rank f θ) t j ω-
      cutoffTest C F w δ S (Q μ rank f θ) s j ω) P ∧
    (∫ω in A₀, cutoffTest C F w δ S (Q μ rank f θ) t j ω-
      cutoffTest C F w δ S (Q μ rank f θ) s j ω ∂P)=0 :=
  actualProductBlockCutoff_setIntegral_increment_zero_of_endpoint X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv (Or.inl hSigma) F w x A hcross hjoint hKX hKXI hKY hKYI μ hμ rank f hf θ s t hst htθ A₀ hA₀ j

include q₀ huv hSigma in
/-- Positive-delay conditional block identity on the actual regular system,
with all compact stops removed. The compact stopped means, scalar envelope,
and killed traces are proved, rather than supplied as premises. -/
theorem actualProductKilledBlock_conditional_increment_zero
    (hcross : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
         (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX⊆I)
    (hKY : IsCompact KY) (hKYI : KY⊆I)
    (μ : Measure (ι → ℝ)) (hμ : μ≤volume.restrict (blockTerminalBox nx (n+1) KX KY))
    (rank : Matrix (Fin nx) (Fin (n+1)) ℝ) (hRank : ∀i j, rank i j∈Icc 0 1)
    (f : (ι → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (s t : ℝ≥0) (hst : s≤t) (htθ : (t:ℝ)<θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let V := killedTest C F w δ S (Q μ rank f θ)
    Integrable (fun ω => V t ω-V s ω) P ∧ (∫ω in A₀,V t ω-V s ω ∂P)=0 := by
  have hH : IsCompact (blockTerminalBox nx (n+1) KX KY) :=
    isCompact_univ_pi fun i => by cases i <;> assumption
  obtain ⟨M,hM⟩ := hH.exists_bound_of_continuousOn hf.continuousOn
  have hMf : 0≤max M 0 := le_max_right _ _
  have hfBound : ∀ᵐz ∂μ,|f z|≤max M 0 := by
    filter_upwards [ae_mono hμ (ae_restrict_mem hH.measurableSet)] with z hz
    exact (hM z hz).trans (le_max_left _ _)
  apply actualProductKilledBlock_setIntegral_increment_zero X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hSigma F w x A hNull hKX hKXI hKY hKYI μ hμ rank hRank f hMf hfBound θ s t hst htθ A₀
  intro j
  exact actualProductBlockCutoff_setIntegral_increment_zero X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hSigma F w x A hcross hjoint hKX hKXI hKY hKYI μ hμ rank f hf θ s t hst htθ A₀ hA₀ j

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
