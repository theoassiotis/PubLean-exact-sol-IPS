module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRankedCutoffLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRankedCompactContinuity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularStageHealthy
public import InterlacingDiffusions.Kernel.ConditionalKilledBackwardLimit
import Mathlib.Tactic

/-! Conditional epsilon removal for actual one-wall regular compact tests.
Positive-delay means and individual measurability are derived from the actual
system. The initial trace and uniform tested bound remain named analytic inputs
for the final source orientation to discharge. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option quotPrecheck false
open Set Filter Matrix Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw

/-- The physical half-closed ranked state carrier. The primal reflecting
wall is retained, the dual coordinates are interior, and ranks are weak. -/
def regularRankedStateCarrier {nx ny m : ℕ} (I : Set ℝ) (wall : ℝ)
    (r : Fin m ≃ (Fin nx ⊕ Fin ny)) : Set ((Fin nx ⊕ Fin ny) → ℝ) :=
  {z | z ∘ r∈weakChamber m ∧ (∀i,z (.inl i)∈insert wall I) ∧ ∀j,z (.inr j)∈I}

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
local notation "τ" => lifetime F w δ C S

variable {m : ℕ} (r : Fin m ≃ (Fin nx ⊕ Fin (n+1))) {K : Set (Fin m → ℝ)}
  (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
  (f : (Fin m → ℝ) → ℝ) (hf : Continuous f)

local notation "Q" =>
  fun (θ : ℝ) (t : ℝ≥0) z => X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise
    u v r (K := K) f (θ-(t : ℝ)) z


include hK hKI hf q₀ huv hEnd in
set_option maxHeartbeats 2200000 in
/-- Release the remaining positive time using the uniform row bound,
strict interior initial trace and the conditional positive-delay identity. -/
theorem actualRankedRegularKilledBlock_conditional_terminal_eq_of_positive_delay
    (hDelay : ∀ (θ : ℝ) (s t : ℝ≥0), s ≤ t → (t : ℝ) < θ →
      ∀ A₀ : Set Ω, MeasurableSet[ℱ s] A₀ →
      let V := killedTest C F w δ S (Q θ)
      Integrable (fun ω => V t ω-V s ω) P ∧ (∫ ω in A₀, V t ω-V s ω ∂P) = 0)
    (hInd : ∀i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    (hRank : ∀(u : Fin nx → ℝ) (v : Fin (n+1) → ℝ), StrictMono v →
      (∀i k,w.lower i=some k → v k<u i) → (∀i k,w.upper i=some k → u i<v k) →
      StrictMono (Sum.elim u v ∘ r))
    (hStart : Sum.elim x y ∘ r∈weakChamber m)
    (C₀ : ℝ) (hC₀ : 0≤C₀)
    (hBound : ∀ε>0,∀z∈regularRankedStateCarrier I wall r,
      ‖X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v r (K:=K) f ε z‖≤C₀)
    (hInit : ∀z : ι → ℝ,z ∘ r∈interiorStrictChamber I m →
      Tendsto (fun ε : ℝ => X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise
        u v r (K:=K) f ε z) (𝓝[>] (0:ℝ)) (𝓝 (f (z ∘ r))))
    (s t : ℝ≥0) (hst : s<t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let State := state C F w δ S
    let Target := fun ω => if (t : WithTop ℝ≥0)<τ ω then f (State t ω ∘ r) else 0
    let Back := killedTest C F w δ S (fun _ z =>
      X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v r (K:=K) f ((t:ℝ)-s) z) s
    Integrable Target P ∧ Integrable Back P ∧
      (∫ω in A₀,Target ω ∂P)=(∫ω in A₀,Back ω ∂P) := by
  classical
  let Z := state C F w δ S
  let τR := fun ω => nnrealClockToReal (τ ω)
  let ZR := fun u : ℝ => Z u.toNNReal
  let g (z : ι → ℝ) := f (z ∘ r)
  let Q₀ (ε : ℝ) (z : ι → ℝ) :=
    X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v r (K:=K) f ε z
  let Carrier := regularRankedStateCarrier I wall r
  let Qg (ε : ℝ) (z : ι → ℝ) := if z∈Carrier then Q₀ ε z else 0
  have hLife : ∀ᵐω ∂P,(0:WithTop ℝ≥0)<τ ω :=
    lifetime_pos_of_dual C F w δ S (A.delta_pos 0) (A.gap 0) A.lifetime_eq
  have hZ0 (ω : Ω) : Z 0 ω=Sum.elim x y := state_initial C F w δ S ω
  have hStartCarrier : Sum.elim x y∈Carrier := by
    refine ⟨hStart,?_,?_⟩
    · intro i
      exact A.charts.inner.chart_subset_state 0 (A.charts.x_mem_inner 0 i)
    · intro k
      exact (E k).inside 0 ⟨((E k).lower_initial 0).le,((E k).upper_initial 0).le⟩
  have hHealthy (u : ℝ≥0) (hu : 0<u) : ∀ᵐω ∂P,(u:WithTop ℝ≥0)<τ ω → Z u ω ∘ r∈interiorStrictChamber I m :=
    fixedTime_live_rank_interior_of_bcPlus C F w δ S A.delta_pos A.gap A.patch R D hInd r hRank hu
  have hCarrier (u : ℝ≥0) : ∀ᵐω ∂P,(u:WithTop ℝ≥0)<τ ω → Z u ω∈Carrier := by
    by_cases hu : u=0
    · subst u
      exact Eventually.of_forall fun ω _ => by simpa only [hZ0 ω] using hStartCarrier
    · filter_upwards [hHealthy u (pos_iff_ne_zero.mpr hu)] with ω hh hLive
      have h := hh hLive
      refine ⟨h.1.monotone,?_,?_⟩
      · intro i
        exact mem_insert_of_mem wall (by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h.2 (r.symm (.inl i)))
      · intro j
        simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h.2 (r.symm (.inr j))
  have hGate (ε : ℝ) (u : ℝ≥0) :
      killedTerminalTest τR ZR (Qg ε) (u:ℝ) =ᵐ[P]
        killedTest C F w δ S (fun _ z => Q₀ ε z) u := by
    filter_upwards [hCarrier u] with ω hh
    have he := lt_nnrealClockToReal_iff u.coe_nonneg (τ ω)
    dsimp only [killedTerminalTest,killedTest,τR,ZR]
    simp only [he,Real.toNNReal_coe]
    by_cases hLive : (u:WithTop ℝ≥0)<τ ω
    · simp only [ite_eq_left hLive,Qg,ite_eq_left (hh hLive)]
      rfl
    · simp only [ite_eq_right hLive]
  have hInt (θ : ℝ) (obs : ℝ≥0) (huθ : (obs:ℝ)<θ) :
      Integrable (killedTest C F w δ S (fun v z => Q₀ (θ-v) z) obs) P := by
    have hd := hDelay θ 0 obs (show (0:ℝ≥0)≤obs from bot_le) huθ univ MeasurableSet.univ
    have hz : killedTest C F w δ S (fun v z => Q₀ (θ-v) z) 0 =ᵐ[P] fun _ => Q₀ θ (Sum.elim x y) := by
      filter_upwards [hLife] with ω hω
      change (if (0:WithTop ℝ≥0)<τ ω then Q₀ (θ-(0:ℝ)) (Z 0 ω) else 0)=Q₀ θ (Sum.elim x y)
      rw [sub_zero,ite_eq_left hω,hZ0 ω]
    have hi := hd.1.add (integrable_const (Q₀ θ (Sum.elim x y)))
    apply hi.congr
    filter_upwards [hz] with ω hω
    change killedTest C F w δ S (fun v z => Q₀ (θ-v) z) obs ω-
      killedTest C F w δ S (fun v z => Q₀ (θ-v) z) 0 ω+Q₀ θ (Sum.elim x y)=
      killedTest C F w δ S (fun v z => Q₀ (θ-v) z) obs ω
    rw [hω]
    ring
  have hPlainInt (ε : ℝ) (hε : 0<ε) (obs : ℝ≥0) :
      Integrable (killedTest C F w δ S (fun _ z => Q₀ ε z) obs) P := by
    have h := hInt ((obs:ℝ)+ε) obs (by linarith)
    apply h.congr
    exact Eventually.of_forall fun ω => by
      simp only [killedTest,add_sub_cancel_left]
  have hrem : 0<(t:ℝ)-s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  have hBack : ∀ε>0,
      (∫ω in A₀,killedTerminalTest τR ZR (Qg ε) (t:ℝ) ω ∂P) =
        ∫ω in A₀,killedTerminalTest τR ZR (Qg ((t:ℝ)-s+ε)) (s:ℝ) ω ∂P := by
    intro ε hε
    have hiT := hPlainInt ε hε t
    have hiS := hPlainInt ((t:ℝ)-s+ε) (add_pos hrem hε) s
    have hd := hDelay ((t:ℝ)+ε) s t hst.le (by linarith) A₀ hA₀
    have hzt : (t:ℝ)+ε-t=ε := by ring
    have hzs : (t:ℝ)+ε-s=(t:ℝ)-s+ε := by ring
    have hz := hd.2
    simp only [killedTest,hzt,hzs] at hz
    change (∫ω in A₀,killedTest C F w δ S (fun _ z => Q₀ ε z) t ω-
      killedTest C F w δ S (fun _ z => Q₀ ((t:ℝ)-s+ε) z) s ω ∂P)=0 at hz
    rw [integral_sub hiT.integrableOn hiS.integrableOn,sub_eq_zero] at hz
    exact (integral_congr_ae (ae_restrict_of_ae (hGate ε t))).trans
      (hz.trans (integral_congr_ae (ae_restrict_of_ae (hGate ((t:ℝ)-s+ε) s))).symm)
  have hRight : ∀z, Tendsto (fun ε => Qg ε z) (𝓝[>] ((t:ℝ)-s)) (𝓝 (Qg ((t:ℝ)-s) z)) := by
    intro z
    by_cases hz : z∈Carrier
    · have hh := X₀.tendsto_actualRankedRegularBlockTest_right_pos Y₀ R D hNull₀ hc hk L hb hρ hNoise
        u v huv q₀ hEnd r hKI hK f hf z hz.2.1 hz.2.2 hrem
      simpa only [Qg,ite_eq_left hz] using hh
    · simpa only [Qg,ite_eq_right hz] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) _ (𝓝 0))
  let good := {z : ι → ℝ | z ∘ r∈interiorStrictChamber I m}
  have hInitG : ∀z∈good,Tendsto (fun ε => Qg ε z) (𝓝[>] (0:ℝ)) (𝓝 (g z)) := by
    intro z hz
    have hzc : z∈Carrier := by
      refine ⟨hz.1.monotone,?_,?_⟩
      · intro i
        exact mem_insert_of_mem wall (by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hz.2 (r.symm (.inl i)))
      · intro j
        simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hz.2 (r.symm (.inr j))
    simpa only [Qg,ite_eq_left hzc] using hInit z hz
  have hGood : ∀ᵐω ∂P,(t:ℝ) < τR ω → ZR (t:ℝ) ω∈good := by
    filter_upwards [hHealthy t ((show (0:ℝ≥0)≤s from bot_le).trans_lt hst)] with ω hh hLive
    have hτ : (t:WithTop ℝ≥0)<τ ω := by
      simpa only [Real.toNNReal_coe] using ((lt_nnrealClockToReal_iff t.coe_nonneg (τ ω)).mp hLive)
    change Z (t:ℝ).toNNReal ω ∘ r∈interiorStrictChamber I m
    simpa only [Real.toNNReal_coe] using hh hτ
  have hMeas : ∀ε>0,AEStronglyMeasurable (killedTerminalTest τR ZR (Qg ε) (t:ℝ)) P ∧
      AEStronglyMeasurable (killedTerminalTest τR ZR (Qg ((t:ℝ)-s+ε)) (s:ℝ)) P := by
    intro ε hε
    exact ⟨(hPlainInt ε hε t).aestronglyMeasurable.congr (hGate ε t).symm,
      (hPlainInt ((t:ℝ)-s+ε) (add_pos hrem hε) s).aestronglyMeasurable.congr (hGate ((t:ℝ)-s+ε) s).symm⟩
  have hQgBound (ε : ℝ) (hε : 0<ε) (z : ι → ℝ) : ‖Qg ε z‖≤C₀ := by
    by_cases hz : z∈Carrier
    · simpa only [Qg,ite_eq_left hz] using hBound ε hε z hz
    · simpa only [Qg,ite_eq_right hz,norm_zero] using hC₀
  have hDom : ∀ᶠε in 𝓝[>] (0:ℝ),∀ᵐω ∂P,
      ‖killedTerminalTest τR ZR (Qg ε) (t:ℝ) ω‖≤C₀ ∧
      ‖killedTerminalTest τR ZR (Qg ((t:ℝ)-s+ε)) (s:ℝ) ω‖≤C₀ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Eventually.of_forall fun ω => by
      constructor
      · dsimp only [killedTerminalTest]
        split_ifs <;> first | exact hQgBound ε hε _ | simpa only [norm_zero] using hC₀
      · dsimp only [killedTerminalTest]
        split_ifs <;> first | exact hQgBound ((t:ℝ)-s+ε) (add_pos hrem hε) _ | simpa only [norm_zero] using hC₀
  have hlim := killedTerminal_setIntegral_eq_of_conditional_backward_at_good_time
    A₀ τR ZR g Qg good hRight hBack hInitG hGood hMeas (fun _ => C₀) (integrable_const _) hDom
  have hTarget : killedTerminalTest τR ZR g (t:ℝ) =
      (fun ω => if (t:WithTop ℝ≥0)<τ ω then f (Z t ω ∘ r) else 0) := by
    funext ω
    simp only [killedTerminalTest,τR,ZR,g,lt_nnrealClockToReal_iff t.coe_nonneg,Real.toNNReal_coe]
  refine ⟨hlim.1.congr (Eventually.of_forall (congrFun hTarget)),hlim.2.1.congr (hGate ((t:ℝ)-s) s),?_⟩
  rw [← integral_congr_ae (ae_restrict_of_ae (Eventually.of_forall (congrFun hTarget))),
    ← integral_congr_ae (ae_restrict_of_ae (hGate ((t:ℝ)-s) s))]
  exact hlim.2.2

include hK hKI hf q₀ huv hSigma in
set_option maxHeartbeats 2200000 in
/-- Conditional terminal identity with the constructed nonarrival cutoffs
and infinite opposite primal Feller Sigma. -/
theorem actualRankedRegularKilledBlock_conditional_terminal_eq
    (hcross : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
         (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ s) P)
    (hInd : ∀i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    (hRank : ∀(u : Fin nx → ℝ) (v : Fin (n+1) → ℝ), StrictMono v →
      (∀i k,w.lower i=some k → v k<u i) → (∀i k,w.upper i=some k → u i<v k) →
      StrictMono (Sum.elim u v ∘ r))
    (hStart : Sum.elim x y ∘ r∈weakChamber m)
    (hNull : ∀N : Set Ω,P N=0 → MeasurableSet[ℱ 0] N)
    (C₀ : ℝ) (hC₀ : 0≤C₀)
    (hBound : ∀ε>0,∀z∈regularRankedStateCarrier I wall r,
      ‖X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v r (K:=K) f ε z‖≤C₀)
    (hInit : ∀z : ι → ℝ,z ∘ r∈interiorStrictChamber I m →
      Tendsto (fun ε : ℝ => X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise
        u v r (K:=K) f ε z) (𝓝[>] (0:ℝ)) (𝓝 (f (z ∘ r))))
    (s t : ℝ≥0) (hst : s<t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let State := state C F w δ S
    let Target := fun ω => if (t : WithTop ℝ≥0)<τ ω then f (State t ω ∘ r) else 0
    let Back := killedTest C F w δ S (fun _ z =>
      X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v r (K:=K) f ((t:ℝ)-s) z) s
    Integrable Target P ∧ Integrable Back P ∧
      (∫ω in A₀,Target ω ∂P)=(∫ω in A₀,Back ω ∂P) :=
  actualRankedRegularKilledBlock_conditional_terminal_eq_of_positive_delay
    X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv (Or.inl hSigma) F w x A r hK hKI f hf
    (fun θ p q hp hq A₀ hA₀ => actualRankedRegularKilledBlock_conditional_increment_zero
      X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv hSigma F w x A r hK hKI f
      hcross hjoint hNull hf θ p q hp hq A₀ hA₀)
    hInd hRank hStart C₀ hC₀ hBound hInit s t hst A₀ hA₀

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
