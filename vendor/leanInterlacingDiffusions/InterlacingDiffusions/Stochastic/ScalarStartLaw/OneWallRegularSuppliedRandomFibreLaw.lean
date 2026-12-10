module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomSourceLaw

/-! The literal supplied source law on an arbitrary measurable strict
initial fibre. The interior upper row gives a common compact lower hull. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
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

variable (x : interiorStrictChamber I (n+2)) (initialFibre : Ω → StrictUnequalInitialFibre x)
  (z₀ : interlacingLiveSet
    {p : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) | unequalInterlaces p.1 p.2} (insert wall I) I)
  (S : SuppliedOneWallPredeathSystem P B hB ℱ hBa hind a b I
    (InterlacingWallIndices.unequal (n+1)) isLower wall x.val (fun ω => (initialFibre ω).val))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (hInit : Measurable[ℱ 0] initialFibre)
  (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)

/-- The actual initial pair injected into the half-closed live carrier. -/
def regularStrictFibrePair (hConn : OrdConnected I) (y : StrictUnequalInitialFibre x) : Live :=
  ⟨(x.val,y.val),y.interlaces,y.strictMono,fun i => mem_insert_of_mem wall (x.property.2 i),
    y.mem_interval hConn⟩

theorem regularStrictFibrePair_measurable (hConn : OrdConnected I) :
    Measurable (regularStrictFibrePair (wall := wall) x hConn) := by
  exact (measurable_const.prodMk measurable_subtype_coe).subtype_mk

include q₀ huv hSigma hNull hInd hcross hjoint hInit hyb in
set_option maxHeartbeats 2200000 in
/-- The supplied unequal regular SDER has the literal conditional killed
source law from any measurable point of the strict initial fibre. -/
theorem suppliedFibreUnequalRegular_killedLaw_eq_bind
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    nnrealKilledCarrierMeasure (P.restrict A) z₀ S.observation S.lifetime t =
      (nnrealKilledCarrierMeasure (P.restrict A) z₀ S.observation S.lifetime s).bind (Q (t-s)) := by
  let y := fun ω => (initialFibre ω).val
  have hy : ∀ ω, StrictMono (y ω) := fun ω => (initialFibre ω).strictMono
  have hs : ∀ ω, unequalInterlaces x.val (y ω) := fun ω => (initialFibre ω).interlaces
  have hya : StronglyMeasurable[ℱ 0] y :=
    (measurable_subtype_coe.comp hInit).stronglyMeasurable
  obtain ⟨U⟩ := exists_unequalInitialCharts R.ordConnected E₀ x
  let E := U.dual
  have hG (i : Fin (n+1)) : Nonempty (RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i))
      ℱ (hBa (.inr i)) (hind (.inr i)) a (fun z => deriv a z-b z) E (fun ω => y ω i)) :=
    exists_randomInitialInteriorFamily_yw (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
      (fun N _ => hNull N) R.dual Ly hyb hρ 2 (sqrt_two_noise_bound hNoise) E _
      ((continuous_apply i).comp_stronglyMeasurable hya) (fun ω => U.lower_mem_dual 0 (initialFibre ω) i)
  let G := fun i => (hG i).some
  obtain ⟨A'⟩ := exists_suppliedRandomStageConstruction S G hy (fun N _ => hNull N) Ly hyb hρ hNoise
  let C : CommonLowerCharts n isLower wall E x.val :=
    (exists_charts (fun _ : Fin (n+1) => E) x.val R.ordConnected
      (OneWallLifetimeKernelFamily.physicalWall_mem_closure (W := W)) (fun z hz => W.strict_side_of_mem R.ordConnected D.endpoint_outside hz)
      (fun i => mem_insert_of_mem wall (x.property.2 i))).some
  exact suppliedRandomUnequalRegular_killedLaw_eq_bind_of_stages X₀ Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv hSigma B hB ℱ hBa hind z₀ S hInd hcross hjoint A' C hy hs hst A hA

/-- The time-zero killed measure is the law of the actual initial pair. -/
theorem suppliedFibreUnequalRegular_killedLaw_zero (A : Set Ω) :
    nnrealKilledCarrierMeasure (P.restrict A) z₀ S.observation S.lifetime 0 =
      (P.restrict A).map (fun ω => regularStrictFibrePair (wall := wall) x R.ordConnected (initialFibre ω)) := by
  have hLife : ∀ᵐ ω ∂P.restrict A, ω ∈ {ω | ((0 : ℝ).toNNReal : WithTop ℝ≥0) < S.lifetime ω} := by
    exact (ae_restrict_of_ae S.ae_lifetime_pos).mono fun _ h => by
      simpa only [mem_ofPred_eq,Real.toNNReal_zero,WithTop.coe_zero] using h
  unfold nnrealKilledCarrierMeasure
  rw [Measure.restrict_eq_self_of_ae_mem hLife]
  apply Measure.map_congr
  filter_upwards [ae_restrict_of_ae S.upper_initial,ae_restrict_of_ae S.lower_initial] with ω hX hY
  have he : S.observation 0 ω = (x.val,(initialFibre ω).val) := Prod.ext (funext hX) hY
  have hObs : S.observation (0 : ℝ).toNNReal ω ∈ Live := by
    rw [Real.toNNReal_zero,he]
    exact (regularStrictFibrePair (wall := wall) x R.ordConnected (initialFibre ω)).property
  apply Subtype.ext
  rw [liveCarrierPath_coe_of_mem _ _ _ _ hObs,Real.toNNReal_zero,he]
  rfl

include q₀ huv hSigma hNull hInd hcross hjoint hInit hyb in
/-- All-time strict-fibre version of the source law, expressed as the
initial pair law followed by the genuine killed kernel. -/
theorem suppliedFibreUnequalRegular_killedLaw_eq_initial_bind (t : ℝ≥0) :
    nnrealKilledCarrierMeasure P z₀ S.observation S.lifetime t =
      (P.map (fun ω => regularStrictFibrePair (wall := wall) x R.ordConnected (initialFibre ω))).bind (Q t) := by
  have h := suppliedFibreUnequalRegular_killedLaw_eq_bind X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hSigma B hB ℱ hBa hind x initialFibre z₀ S hNull hInd hcross hjoint hInit Ly hyb
    (show (0 : ℝ≥0) ≤ t from bot_le) univ MeasurableSet.univ
  have h₀ := suppliedFibreUnequalRegular_killedLaw_zero R B hB ℱ hBa hind x initialFibre z₀ S univ
  simp only [Measure.restrict_univ,tsub_zero,NNReal.coe_zero] at h
  rw [Measure.restrict_univ] at h₀
  exact h.trans (congrArg (fun μ => μ.bind (Q t)) h₀)

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
