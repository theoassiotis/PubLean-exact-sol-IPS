module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomEquations
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularActualStoppedBlock

/-! Actual stopped determinant means for the supplied regular system with
an initially random lower row. Compact bounds and the two genuine
reflection cancellations are read from its original equations. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option quotPrecheck false

open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.SuppliedRandomStageConstruction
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
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
      else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤
      else scalarFellerLowerN a b I c k q₀.val = ⊤))
  {nx n : ℕ} [Nonempty (Fin nx)]
  {B : (Fin nx ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {w : InterlacingWallIndices (Fin nx) (Fin (n+1))}
  {x : Fin nx → ℝ} {y : Ω → Fin (n+1) → ℝ}
  {E : ScalarInteriorExhaustion I c}
  {S : SuppliedOneWallPredeathSystem P B hB ℱ hBa hind a b I w isLower wall x y}
  {G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i))
    ℱ (hBa (.inr i)) (hind (.inr i)) a (fun z => deriv a z-b z) E (fun ω => y ω i)}
  (A : SuppliedRandomStageConstruction S G) (C : CommonLowerCharts n isLower wall E x)

local notation "ι" => Fin nx ⊕ Fin (n+1)
local notation "F" => RandomInitialDualClock.prefixes G
local notation "τY" => RandomInitialDualClock.stageClock F
local notation "κ" => A.clock C
local notation "Q" => X₀.actualProductBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v

include q₀ huv hEnd in
set_option maxHeartbeats 2500000 in
/-- Compact-terminal stopped block increments from the endpoint alternative
required by the actual scalar one-wall kernels. -/
theorem actualProductBlockCutoff_setIntegral_increment_zero_of_endpoint
    (hy : ∀ ω, StrictMono (y ω))
    (hcross : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (ι → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx (n+1) KX KY))
    (rank : Matrix (Fin nx) (Fin (n+1)) ℝ) (f : (ι → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) (j : ℕ) :
    Integrable (fun ω => A.cutoffTest C (Q μ rank f θ) t j ω -
      A.cutoffTest C (Q μ rank f θ) s j ω) P ∧
    (∫ ω in A₀, A.cutoffTest C (Q μ rank f θ) t j ω -
      A.cutoffTest C (Q μ rank f θ) s j ω ∂P) = 0 := by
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
  obtain ⟨m,hmPhys,hmExt⟩ := exists_regular_test_chart W C.inner j
  let Box : ι → Set ℝ := Sum.elim (fun _ => Icc (C.inner.lower j) (C.inner.upper j))
    (fun _ => Icc (E.lower j) (E.upper j))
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
    | inr i => exact ⟨htime,E.inside j (mem_univ_pi.mp hz.2 (.inr i))⟩
  have hCX : ∀z∈ZC,∀i : Fin nx,z.2 (.inl i)∈Icc (W.lower m) (W.upper m) :=
    fun z hz i => hmPhys (mem_univ_pi.mp hz.2 (.inl i))
  let κ' (ω : Ω) := min t (κ j ω)
  have hκ (ω : Ω) : κ' ω≤κ j ω := min_le_right _ _
  let lo := lowerWall (G := G) (w := w) C j
  let hi := upperWall (G := G) (w := w) C j
  let X := A.equation C hy j
  let Y := RandomInitialDualClock.equations F j
  have hκX (i : Fin nx) : ∀ᵐ ω ∂P, κ' ω ≤ κ j ω :=
    Eventually.of_forall hκ
  have hκY (i : Fin (n+1)) : ∀ᵐ ω ∂P, κ' ω ≤ τY j ω :=
    Eventually.of_forall fun ω => (hκ ω).trans (A.clock_le_lower C j ω)
  have htrace : ∀ᵐ ω ∂P, ∀ r ≤ κ' ω,
      ((r : ℝ), Sum.elim (fun i => (X i).path r ω) (fun k => (Y k).path r ω)) ∈ ZC := by
    filter_upwards [A.rawX_mem_inner C hy j] with ω hBox r hr
    refine ⟨⟨r.coe_nonneg, by exact_mod_cast hr.trans (min_le_left _ _)⟩, mem_univ_pi.mpr ?_⟩
    intro i
    cases i with
    | inl i => exact hBox r (hr.trans (hκ ω)) i
    | inr i =>
      change (Y i).path r ω ∈ Icc (E.lower j) (E.upper j)
      rw [show (Y i).path = _ from RandomInitialDualClock.equations_path F j i]
      exact rawY_mem_interiorBox hy j ω r ((hr.trans (hκ ω)).trans (A.clock_le_lower C j ω)) i
  have hcontacts : ∀ᵐ ω ∂P, ∀ r ≤ κ' ω, ∀ i : Fin nx,
      ((X i).path r ω = lo i ω r → (∃ k, (X i).path r ω = (Y k).path r ω) ∨ (X i).path r ω = wall) ∧
      ((X i).path r ω = hi i ω r → (∃ k, (X i).path r ω = (Y k).path r ω) ∨ (X i).path r ω = wall) := by
    filter_upwards [A.contacts_are_ranked_or_physical C hy j] with ω hc r hr i
    simpa only [X, Y, lo, hi, equation_path, RandomInitialDualClock.equations_path]
      using hc r (hr.trans (hκ ω)) i
  have hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime (A.sensor C j) (scalarInteriorHorizon j) ω) ≤ κ' ω :=
    Eventually.of_forall fun _ => le_rfl
  have hmean := X₀.actualRegular_joinedPrefix_integrated_block_closed_exit_setIntegral_increment_zero
    Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ hEnd u v huv m B hB ℱ hBa hind hcross hjoint
    lo hi (fun _ => κ j) (fun _ => τY j) X Y κ' hκX hκY ν rank xp yp hxp hyp
    θ (fun z : H => f z.val) (hf.comp continuous_subtype_val) ZC hZC hCU hCX htrace
    (hcontacts.mono fun _ h r hr i => (h r hr i).1)
    (hcontacts.mono fun _ h r hr i => (h r hr i).2)
    (A.sensor C j) (A.sensor_adapted C j) (A.sensor_ae_continuous C j)
    (scalarInteriorHorizon j) s t hst hcut A₀ hA₀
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

  have hClock (ω : Ω) : boundedClosedExitTime (A.sensor C j) (scalarInteriorHorizon j) ω = κ j ω := rfl
  simpa only [cutoffTest, rawState, X, Y, equation_path, RandomInitialDualClock.equations_path, hClock]
    using hmean

include q₀ huv hSigma in
set_option maxHeartbeats 2500000 in
/-- Compact-terminal stopped block increments on every earlier event of
the supplied solution's own filtration. -/
theorem actualProductBlockCutoff_setIntegral_increment_zero
    (hy : ∀ ω, StrictMono (y ω))
    (hcross : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (ι → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx (n+1) KX KY))
    (rank : Matrix (Fin nx) (Fin (n+1)) ℝ) (f : (ι → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) (j : ℕ) :
    Integrable (fun ω => A.cutoffTest C (Q μ rank f θ) t j ω -
      A.cutoffTest C (Q μ rank f θ) s j ω) P ∧
    (∫ ω in A₀, A.cutoffTest C (Q μ rank f θ) t j ω -
      A.cutoffTest C (Q μ rank f θ) s j ω ∂P) = 0 :=
  A.actualProductBlockCutoff_setIntegral_increment_zero_of_endpoint X₀ Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv (Or.inl hSigma) C hy hcross hjoint hKX hKXI hKY hKYI μ hμ
    rank f hf θ s t hst htθ A₀ hA₀ j

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.SuppliedRandomStageConstruction
