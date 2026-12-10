module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedRankedUpperComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedKilledLawTransfer

/-! Compare the full surviving pair on a single basis, using only its
actual upper equations on closed stopping prefixes strictly before death. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Original reflected upper equations on one closed stopping prefix.
The incidence and support below name real ranked lower coordinates. An
absent rank has no Stieltjes mass. The auxiliary wall objects in the
equations simply provide a continuous presentation of the prefix. -/
structure SuppliedRankedReflectedPrefix {Ω ι κ : Type*} [LT κ]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (w : InterlacingWallIndices ι κ)
    (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → κ → ℝ) (r : Ω → ℝ≥0) where
  lower : ι → Ω → C(ℝ≥0,ℝ)
  upper : ι → Ω → C(ℝ≥0,ℝ)
  equation : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    σ b (lower i) (upper i) r
  path_eq : ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (equation i).path t ω = X t ω i
  lower_rank : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂((equation i).lowerPush ω).measure.restrict (Iic (r ω)),
    ∃ k, w.lower i = some k ∧ X t ω i = Y t ω k
  upper_rank : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂((equation i).upperPush ω).measure.restrict (Iic (r ω)),
    ∃ k, w.upper i = some k ∧ X t ω i = Y t ω k

namespace RandomInitialTwoLevelCompactStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {y : Ω → Fin (n+1) → ℝ}
  {G : ∀ i : Fin (n+1), RandomInitialInteriorFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    a (fun r => deriv a r-b r) E (fun ω => y ω i)}
  {w : InterlacingWallIndices ι (Fin (n+1))} {x : ι → I}
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : InteriorStageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G w x)

set_option quotPrecheck false
local notation "F" => RandomInitialDualClock.prefixes G
local notation "τY" => RandomInitialDualClock.stageClock F
local notation "τ" => lifetime F w x C.outer C.inner C.prefixes
local notation "κ" => clock F w x C.outer C.inner C.prefixes
local notation "Xref" => path F w x C.outer C.prefixes
local notation "Yref" => RandomInitialDualClock.path G

/-- Once the supplied lower row identifies the lower stages and lifetime,
the actual original upper equations determine the entire paired path
strictly before that death, on the same basis. -/
theorem InteriorStageConstruction.supplied_pair_agreement_of_lower_stages
    (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (ζ : Ω → WithTop ℝ≥0)
    (hx : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = (x i).val)
    (hy : ∀ ω, StrictMono (y ω))
    (hlife : ζ =ᵐ[P] RandomInitialDualClock.lifetime G)
    (hLower : ∀ j, ∀ᵐ ω ∂P, (τY j ω : WithTop ℝ≥0) < ζ ω ∧
      ∀ t ≤ τY j ω, Y t ω = RandomInitialDualClock.raw F j t ω)
    (hInc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
      (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k))
    (hUpper : ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
      (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < ζ ω) →
      Nonempty (SuppliedRankedReflectedPrefix P XB hXB ℱ hXBa hindX
        (fun v => Real.sqrt (2*a v)) b w X Y r))
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|) :
    ζ =ᵐ[P] τ ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      (X t ω,Y t ω) = (Xref t ω,Yref t ω) := by
  have hlife' := hlife.trans C.lifetime_eq.symm
  refine ⟨hlife',?_⟩
  have hStage (j : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, (X t ω,Y t ω) = (Xref t ω,Yref t ω) := by
    obtain ⟨U⟩ := hUpper (τY j) (RandomInitialDualClock.stageClock_isStoppingTime F j)
      ⟨scalarInteriorHorizon j,RandomInitialDualClock.stageClock_le_horizon F j⟩
      ((hLower j).mono fun _ he => he.1)
    let v := C.suppliedUpperClock j (fun t ω i => (U.equation i).path t ω)
    have hv (ω : Ω) : v ω ≤ τY j ω := C.suppliedUpperClock_le_stageClock j _
      ω
    have hInit : ∀ i, (U.equation i).path 0 =ᵐ[P] fun _ => (x i).val := by
      intro i
      filter_upwards [U.path_eq,hx] with ω hp h
      exact (hp 0 bot_le i).trans (h i)
    have hRank : ∀ᵐ ω ∂P, ∀ t ≤ v ω,
        (∀ i k, w.lower i = some k → RandomInitialDualClock.raw F j t ω k ≤ (U.equation i).path t ω) ∧
        (∀ i k, w.upper i = some k → (U.equation i).path t ω ≤ RandomInitialDualClock.raw F j t ω k) := by
      filter_upwards [U.path_eq,hLower j,hInc] with ω hp hY hi t ht
      have htY := ht.trans (hv ω)
      have hl := (WithTop.coe_le_coe.mpr htY).trans_lt hY.1
      exact ⟨fun i k hk => by
        rw [hp t htY i,← hY.2 t htY]
        exact (hi t hl).1 i k hk,
        fun i k hk => by
          rw [hp t htY i,← hY.2 t htY]
          exact (hi t hl).2 i k hk⟩
    have hL (i : ι) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U.equation i).lowerPush ω).measure.restrict (Iic (v ω)),
        ∃ k, w.lower i = some k ∧ (U.equation i).path t ω = RandomInitialDualClock.raw F j t ω k := by
      filter_upwards [U.lower_rank i,U.path_eq,hLower j] with ω hc hp hY
      have hc' := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hv ω)) hc
      filter_upwards [hc',ae_restrict_mem measurableSet_Iic] with t h htv
      obtain ⟨k,hk,he⟩ := h
      have htY := htv.trans (hv ω)
      exact ⟨k,hk,(hp t htY i).trans (he.trans (congrFun (hY.2 t htY) k))⟩
    have hU (i : ι) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U.equation i).upperPush ω).measure.restrict (Iic (v ω)),
        ∃ k, w.upper i = some k ∧ (U.equation i).path t ω = RandomInitialDualClock.raw F j t ω k := by
      filter_upwards [U.upper_rank i,U.path_eq,hLower j] with ω hc hp hY
      have hc' := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hv ω)) hc
      filter_upwards [hc',ae_restrict_mem measurableSet_Iic] with t h htv
      obtain ⟨k,hk,he⟩ := h
      have htY := htv.trans (hv ω)
      exact ⟨k,hk,(hp t htY i).trans (he.trans (congrFun (hY.2 t htY) k))⟩
    have hComp := C.supplied_ranked_prefix_agreement U.equation hy L K hb hρ hnoise j
      (fun _ => Eventually.of_forall hv) hInit hRank hL hU
    filter_upwards [hComp,C.patch,U.path_eq,hLower j,
      RandomInitialDualClock.path_eq_raw_on_common_prefix G] with ω hc hp hU hY hRaw t ht
    have htv := ht.trans_eq hc.1
    have htY := htv.trans (hv ω)
    exact Prod.ext (funext fun i =>
      (hU t htY i).symm.trans ((hc.2 t htv i).1.symm.trans (hp j t ht i).1))
      ((hY.2 t htY).trans (hRaw j t (htY.trans
        (RandomInitialDualClock.stageClock_le_physical F j ω))).symm)
  filter_upwards [ae_all_iff.mpr hStage] with ω hs t ht
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x C.outer C.inner C.prefixes ω t).mp ht
  exact hs j t hj.le

end RandomInitialTwoLevelCompactStage
end InterlacingDiffusions.Stochastic
