module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointCutoffLimit
public import InterlacingDiffusions.Kernel.ConditionalKilledBackwardLimit

/-! Zero-delay identification on the strictly surviving two-wall pair.
The initial trace is used only at strictly interior positive-time
observations. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

/-- Initial upper wall contacts and weak ranks are allowed. A live
lower coordinate is strictly in the source interval. -/
def rankedStateCarrier {ι : Type*} {k m : ℕ} (l u : ℝ)
    (r : Fin m ≃ ι ⊕ Fin k) : Set ((ι ⊕ Fin k) → ℝ) :=
  {z | z ∘ r ∈ weakChamber m ∧ StrictMono (fun j => z (.inr j)) ∧
    (∀ i, z (.inl i) ∈ Icc l u) ∧ ∀ j, z (.inr j) ∈ Ioo l u}

variable {Ω ι : Type*} [Fintype ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion (Ioo l u) (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → ℝ)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (A : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) F w x)

local notation "Idx" => (ι ⊕ Fin (n+1))
local notation "Z" => state F w A.delta x A.prefixes
local notation "τ" => DualInterlacingClock.lifetime F A.delta
local notation "kill" => killedTest F w A.delta x A.prefixes

/-- Pass from the positive-delay stopped block to the strict
terminal test on every earlier-filtration event. The analytic inputs
are the compact initial trace, positive-time continuity and a uniform
bound on the actual ranked carrier. -/
theorem conditional_terminal_eq_of_positiveDelay {m : ℕ} (r : Fin m ≃ Idx)
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    (hRank : ∀ (z : ι → ℝ) (v : Fin (n+1) → ℝ),
      StrictMono v → (∀ i k, w.lower i = some k → v k < z i) →
      (∀ i k, w.upper i = some k → z i < v k) → StrictMono (Sum.elim z v ∘ r))
    (hStart : Sum.elim x y ∈ rankedStateCarrier l u r)
    (Q : ℝ → (Idx → ℝ) → ℝ) (f : (Fin m → ℝ) → ℝ)
    (hDelay : ∀ (θ : ℝ) (s t : ℝ≥0), s ≤ t → (t : ℝ) < θ →
      ∀ A₀ : Set Ω, MeasurableSet[ℱ s] A₀ →
      let V := kill (fun v z => Q (θ-(v : ℝ)) z)
      Integrable (fun ω => V t ω - V s ω) P ∧
        (∫ ω in A₀, V t ω - V s ω ∂P) = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ ε > 0, ∀ z ∈ rankedStateCarrier l u r, ‖Q ε z‖ ≤ M)
    (hInit : ∀ z : Idx → ℝ, z ∘ r ∈ interiorStrictChamber (Ioo l u) m →
      Tendsto (fun ε : ℝ => Q ε z) (𝓝[>] (0 : ℝ)) (𝓝 (f (z ∘ r))))
    (hRight : ∀ ε > 0, ∀ z ∈ rankedStateCarrier l u r, ContinuousAt (fun v : ℝ => Q v z) ε)
    {s t : ℝ≥0} (hst : s < t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let Target := fun ω => if (t : WithTop ℝ≥0) < τ ω then f (Z t ω ∘ r) else 0
    let Back := kill (fun _ z => Q ((t : ℝ)-s) z) s
    Integrable Target P ∧ Integrable Back P ∧
      (∫ ω in A₀, Target ω ∂P) = ∫ ω in A₀, Back ω ∂P := by
  classical
  let τR := fun ω => nnrealClockToReal (τ ω)
  let ZR := fun v : ℝ => Z v.toNNReal
  let g (z : Idx → ℝ) := f (z ∘ r)
  let Carrier := rankedStateCarrier l u r
  let Qg (ε : ℝ) (z : Idx → ℝ) := if z ∈ Carrier then Q ε z else 0
  have hLife : ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < τ ω := by
    exact ae_of_all _ fun ω =>
      DualInterlacingClock.lifetime_pos F A.delta (A.delta_pos 0) (A.gap 0) ω
  have hZ0 (ω : Ω) : Z 0 ω = Sum.elim x y := state_initial F w A.delta x A.prefixes ω
  have hHealthy (v : ℝ≥0) (hv : 0 < v) :
      ∀ᵐ ω ∂P, (v : WithTop ℝ≥0) < τ ω →
        Z v ω ∘ r ∈ interiorStrictChamber (Ioo l u) m ∧
        StrictMono (fun j => Z v ω (.inr j)) := by
    filter_upwards [fixedTime_live_state_healthy_of_bcPlus F w A.delta x A.prefixes
      A.delta_pos A.gap A.patch R hlu Dₗ Dᵤ hInd hv] with ω h hLive
    obtain ⟨hI,hOrd,hL,hU⟩ := h hLive
    have he : Sum.elim (fun i => Z v ω (.inl i)) (fun j => Z v ω (.inr j)) = Z v ω := by
      funext i
      cases i <;> rfl
    refine ⟨⟨?_, fun i => hI (r i)⟩,hOrd⟩
    rw [← he]
    exact hRank _ _ hOrd hL hU
  have hStrictIn (z : Idx → ℝ) (hz : z ∘ r ∈ interiorStrictChamber (Ioo l u) m)
      (hyz : StrictMono (fun j => z (.inr j))) :
      z ∈ Carrier := by
    have hzI (i : Idx) : z i ∈ Ioo l u := by
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hz.2 (r.symm i)
    exact ⟨hz.1.monotone,hyz,fun i => Ioo_subset_Icc_self (hzI (.inl i)),fun j => hzI (.inr j)⟩
  have hCarrier (v : ℝ≥0) : ∀ᵐ ω ∂P, (v : WithTop ℝ≥0) < τ ω → Z v ω ∈ Carrier := by
    rcases eq_zero_or_pos v with rfl | hv
    · exact ae_of_all _ fun ω _ => (hZ0 ω).symm ▸ hStart
    · exact (hHealthy v hv).mono fun _ hw h => hStrictIn _ (hw h).1 (hw h).2
  have hGate (ε : ℝ) (v : ℝ≥0) :
      killedTerminalTest τR ZR (Qg ε) (v : ℝ) =ᵐ[P] kill (fun _ z => Q ε z) v := by
    filter_upwards [hCarrier v] with ω hw
    simp only [killedTerminalTest,killedTest,τR,ZR,lt_nnrealClockToReal_iff v.coe_nonneg,
      Real.toNNReal_coe]
    by_cases h : (v : WithTop ℝ≥0) < τ ω
    · simp only [ite_eq_left h,Qg,ite_eq_left (hw h)]
    · simp only [ite_eq_right h]
  have hInt (ε : ℝ) (hε : 0 < ε) (v : ℝ≥0) :
      Integrable (kill (fun _ z => Q ε z) v) P := by
    let θ := (v : ℝ)+ε
    have hz : kill (fun s z => Q (θ-(s : ℝ)) z) 0 =ᵐ[P] fun _ => Q θ (Sum.elim x y) := by
      filter_upwards [hLife] with ω hw
      have hw' : ((0 : ℝ≥0) : WithTop ℝ≥0) < τ ω := by simpa using hw
      simp only [killedTest,NNReal.coe_zero,sub_zero,ite_eq_left hw',hZ0]
    have h := (hDelay θ 0 v zero_le (by dsimp [θ]; linarith) univ MeasurableSet.univ).1
    have hT : θ-(v : ℝ) = ε := by dsimp [θ]; ring
    refine (h.add (integrable_const (Q θ (Sum.elim x y)))).congr ?_
    filter_upwards [hz] with ω hw
    rw [Pi.add_apply,hw,sub_add_cancel]
    simp only [killedTest,hT]
  have hg : 0 < (t : ℝ)-s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  have hBack : ∀ ε > 0,
      (∫ ω in A₀, killedTerminalTest τR ZR (Qg ε) (t : ℝ) ω ∂P) =
        ∫ ω in A₀, killedTerminalTest τR ZR (Qg ((t : ℝ)-s+ε)) (s : ℝ) ω ∂P := by
    intro ε hε
    have hθ : (t : ℝ) < (t : ℝ)+ε := by linarith
    have hiT := hInt ε hε t
    have hiS := hInt ((t : ℝ)-s+ε) (add_pos hg hε) s
    have hD := (hDelay ((t : ℝ)+ε) s t hst.le hθ A₀ hA₀).2
    have hzt : (t : ℝ)+ε-t = ε := by ring
    have hzs : (t : ℝ)+ε-s = (t : ℝ)-s+ε := by ring
    change (∫ ω in A₀, kill (fun v z => Q ((t : ℝ)+ε-(v : ℝ)) z) t ω -
      kill (fun v z => Q ((t : ℝ)+ε-(v : ℝ)) z) s ω ∂P) = 0 at hD
    simp only [killedTest,hzt,hzs] at hD
    change (∫ ω in A₀, kill (fun _ z => Q ε z) t ω -
      kill (fun _ z => Q ((t : ℝ)-s+ε) z) s ω ∂P) = 0 at hD
    rw [integral_sub hiT.integrableOn hiS.integrableOn,sub_eq_zero] at hD
    exact (integral_congr_ae (ae_restrict_of_ae (hGate ε t))).trans
      (hD.trans (integral_congr_ae (ae_restrict_of_ae (hGate ((t : ℝ)-s+ε) s))).symm)
  have hCont : ∀ z, Tendsto (fun ε => Qg ε z) (𝓝[>] ((t : ℝ)-s)) (𝓝 (Qg ((t : ℝ)-s) z)) := by
    intro z
    by_cases h : z ∈ Carrier
    · simpa only [Qg,ite_eq_left h] using (hRight _ hg z h).tendsto.mono_left nhdsWithin_le_nhds
    · simp only [Qg,ite_eq_right h]
      exact tendsto_const_nhds
  let good := {z : Idx → ℝ | z ∘ r ∈ interiorStrictChamber (Ioo l u) m ∧
    StrictMono (fun j => z (.inr j))}
  have hInit' : ∀ z ∈ good, Tendsto (fun ε => Qg ε z) (𝓝[>] (0 : ℝ)) (𝓝 (g z)) := by
    intro z hz
    simpa only [Qg,ite_eq_left (hStrictIn z hz.1 hz.2)] using hInit z hz.1
  have hGood : ∀ᵐ ω ∂P, (t : ℝ) < τR ω → ZR (t : ℝ) ω ∈ good := by
    filter_upwards [hHealthy t (zero_le.trans_lt hst)] with ω hw h
    have hl : (t : WithTop ℝ≥0) < τ ω := by
      simpa only [Real.toNNReal_coe] using (lt_nnrealClockToReal_iff t.coe_nonneg (τ ω)).mp h
    change ZR (t : ℝ) ω ∘ r ∈ interiorStrictChamber (Ioo l u) m ∧
      StrictMono (fun j => ZR (t : ℝ) ω (.inr j))
    simpa only [ZR,Real.toNNReal_coe] using hw hl
  have hMeas : ∀ ε > 0, AEStronglyMeasurable (killedTerminalTest τR ZR (Qg ε) (t : ℝ)) P ∧
      AEStronglyMeasurable (killedTerminalTest τR ZR (Qg ((t : ℝ)-s+ε)) (s : ℝ)) P := by
    intro ε hε
    exact ⟨(hInt ε hε t).aestronglyMeasurable.congr (hGate ε t).symm,
      (hInt ((t : ℝ)-s+ε) (add_pos hg hε) s).aestronglyMeasurable.congr
        (hGate ((t : ℝ)-s+ε) s).symm⟩
  have hQgBound (ε : ℝ) (hε : 0 < ε) (z : Idx → ℝ) : ‖Qg ε z‖ ≤ M := by
    by_cases hz : z ∈ Carrier
    · simpa only [Qg,ite_eq_left hz] using hBound ε hε z hz
    · simpa only [Qg,ite_eq_right hz,norm_zero] using hM
  have hDom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂P,
      ‖killedTerminalTest τR ZR (Qg ε) (t : ℝ) ω‖ ≤ M ∧
      ‖killedTerminalTest τR ZR (Qg ((t : ℝ)-s+ε)) (s : ℝ) ω‖ ≤ M := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ae_of_all _ fun ω => by
      constructor
      · dsimp only [killedTerminalTest]
        split_ifs <;> first | exact hQgBound ε hε _ | simpa only [norm_zero] using hM
      · dsimp only [killedTerminalTest]
        split_ifs <;> first | exact hQgBound ((t : ℝ)-s+ε) (add_pos hg hε) _ |
          simpa only [norm_zero] using hM
  have hlim := killedTerminal_setIntegral_eq_of_conditional_backward_at_good_time
    A₀ τR ZR g Qg good hCont hBack hInit' hGood hMeas (fun _ => M) (integrable_const _) hDom
  have hTarget : killedTerminalTest τR ZR g (t : ℝ) =
      (fun ω => if (t : WithTop ℝ≥0) < τ ω then f (Z t ω ∘ r) else 0) := by
    funext ω
    simp only [killedTerminalTest,τR,ZR,g,lt_nnrealClockToReal_iff t.coe_nonneg,Real.toNNReal_coe]
  refine ⟨hTarget ▸ hlim.1,hlim.2.1.congr (hGate ((t : ℝ)-s) s),?_⟩
  rw [← hTarget, ← integral_congr_ae (ae_restrict_of_ae (hGate ((t : ℝ)-s) s))]
  exact hlim.2.2

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
