module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDensityJointJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRelativeDensityTimeJet

/-! Genuine interior joint jets of the literal scale-flux C row formed
from the actual continued one-wall primal density. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

variable {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {q : ℝ} (hq : q ∈ I)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
      else scalarFellerLowerSigma a b I c k q = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))

local notation "hkDual" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensityReal G R.dual hNull hc hkDual

include hq hEnd in
set_option backward.isDefEq.respectTransparency false in
/-- Interior C jets, jointly continuous in the interior terminal parameter,
for the literal C entry formed from the actual continued primal A entry. -/
theorem exists_averagedDensity_CEntry_joint_jets_oneWall (u v : I) (huv : u.val < v.val) :
    let Dom := Ioi (0 : ℝ) ×ˢ I
    let A (z : I) (t x : ℝ) := F.averagedDensity G hNull R D L hb hρ hnoise hc hk
      t.toNNReal u v x z.val
    let C (z : I) := scalarBlockCEntry a b c k (A z)
    ∃ Q : C12JointFamilyOn Dom C, ∀ (z : I) t x, (t,x) ∈ Dom →
      (Q.jets z).time t x = a x * (Q.jets z).hessian t x 1 1 +
        (deriv a x-b x) * (Q.jets z).space t x 1 := by
  let Dom := Ioi (0 : ℝ) ×ˢ I
  let A (z : I) (t x : ℝ) := F.averagedDensity G hNull R D L hb hρ hnoise hc hk
    t.toNNReal u v x z.val
  let C (z : I) := scalarBlockCEntry a b c k (A z)
  let first (t y x : ℝ) := -deriv (fun v => phat t v x) y
  let mixed (t y x : ℝ) := deriv (fun r => first r y x) t
  let W₁ (z : I) (t x : ℝ) := mixed t z.val x
  let m := scalarScaleDensity a b c k
  let w (x : ℝ) := a x*m x
  let δ (x : ℝ) := deriv a x-b x
  obtain ⟨J,hPDE⟩ := F.exists_averagedDensity_joint_backward_jets_oneWall
    G R hNull hc hk D L hb hρ hnoise hq hEnd u v huv
  have hMixed := relativeDensityIntegrand_timeDerivative G R hNull hc hk
  have hFirstJoint : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => first p.1.1 p.1.2 p.2)
      ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) := hMixed.2.1
  have hMixedJoint : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => mixed p.1.1 p.1.2 p.2)
      ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) := hMixed.2.2
  let e (q : (ℝ × ℝ) × I) : (ℝ × ℝ) × ℝ := ((q.1.1,q.2.val),q.1.2)
  have he : Continuous e :=
    (continuous_fst.fst.prodMk (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst.snd
  have hw : ContinuousOn (fun q : (ℝ × ℝ) × I => W₁ q.2 q.1.1 q.1.2) (Dom ×ˢ univ) :=
    hMixedJoint.comp (f := e) he.continuousOn (fun q h => ⟨⟨h.1.1,q.2.property⟩,h.1.2⟩)
  have hwSlice (z : I) : ContinuousOn (uncurry (W₁ z)) Dom :=
    hw.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,mem_univ _⟩)
  have hFirst (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (A z t) (first t z.val x) x :=
    F.averagedDensity_start_deriv G hNull R D L hb hρ hnoise hc hk hq hEnd
      (Real.toNNReal_pos.mpr ht) u v ⟨x,hx⟩ z huv
  have hDW (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt ((J.jets z).time t) (W₁ z t x) x := by
    let f (x r : ℝ) := A z r x
    let e₀ (p : ℝ × ℝ) : (ℝ × ℝ) × ℝ := ((p.2,z.val),p.1)
    have he₀ : Continuous e₀ := (continuous_snd.prodMk continuous_const).prodMk continuous_fst
    have hMap : MapsTo e₀ (I ×ˢ Ioi (0 : ℝ)) ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) :=
      fun p hp => ⟨⟨hp.2,z.property⟩,hp.1⟩
    have hFirstSwap : ContinuousOn (fun p : ℝ × ℝ => first p.2 z.val p.1) (I ×ˢ Ioi (0 : ℝ)) := by
      have h := hFirstJoint.comp (f := e₀) he₀.continuousOn hMap
      exact h
    have hMixedSwap : ContinuousOn (fun p : ℝ × ℝ => mixed p.2 z.val p.1) (I ×ˢ Ioi (0 : ℝ)) := by
      have h := hMixedJoint.comp (f := e₀) he₀.continuousOn hMap
      exact h
    have hSwap := hasDerivAt_time_of_space_derivative R.isOpen R.ordConnected isOpen_Ioi
      (p := f) (pt := fun x r => first r z.val x)
      (px := fun x r => deriv (fun s => A z s x) r)
      (ptx := fun x r => mixed r z.val x)
      (fun x hx r hr => hFirst z r hr x hx)
      (fun x hx r hr => ((J.jets z).hasDerivAt_time r x ⟨hr,hx⟩).differentiableAt.hasDerivAt)
      (fun x hx r hr => hMixed.1 r hr z.val z.property x hx)
      hFirstSwap hMixedSwap hx ht
    apply hSwap.congr_of_eventuallyEq
    filter_upwards [R.isOpen.mem_nhds hx] with y hy
    exact ((J.jets z).hasDerivAt_time t y ⟨ht,hy⟩).deriv.symm
  have hCj (z : I) :=
    R.exists_scalarBlockCEntry_jets_with_formulas isOpen_Ioi (ordConnected_Ioi (a := (0 : ℝ)))
      hc hk (J.jets z) (fun t ht x hx => hPDE z t x ⟨ht,hx⟩) (hDW z) (hwSlice z)
  let Q (z : I) : C12JetsOn Dom (C z) := (hCj z).choose
  have hFormula (z : I) (t x : ℝ) (h : (t,x) ∈ Dom) :
      (Q z).space t x 1 = -(J.jets z).time t x / w x ∧
      (Q z).hessian t x 1 1 =
        (-W₁ z t x * w x - -(J.jets z).time t x * (δ x*m x)) / w x ^ 2 ∧
      (Q z).time t x = -W₁ z t x / m x ∧
      (Q z).time t x = a x * (Q z).hessian t x 1 1 + δ x * (Q z).space t x 1 :=
    (hCj z).choose_spec t h.1 x h.2
  let g (q : (ℝ × ℝ) × I) := q.1.2
  have hg : Continuous g := continuous_fst.snd
  have hm : MapsTo g (Dom ×ˢ univ) I := fun _ h => h.1.2
  have hM : ContinuousOn (fun q => m (g q)) (Dom ×ˢ univ) :=
    (R.scaleDensity_continuousOn hc k).comp hg.continuousOn hm
  have hM₀ (q : (ℝ × ℝ) × I) (_h : q ∈ Dom ×ˢ univ) : m (g q) ≠ 0 :=
    (scalarScaleDensity_pos a b c hk (g q)).ne'
  have hδ : ContinuousOn (fun q => δ (g q)) (Dom ×ˢ univ) :=
    R.dual.drift.comp hg.continuousOn hm
  have ha : ContinuousOn (fun q => a (g q)) (Dom ×ˢ univ) :=
    R.diffusion.continuousOn.comp hg.continuousOn hm
  have hV : ContinuousOn (fun q => w (g q)) (Dom ×ˢ univ) := ha.mul hM
  have hV₀ (q : (ℝ × ℝ) × I) (h : q ∈ Dom ×ˢ univ) : w (g q) ≠ 0 :=
    mul_ne_zero (R.positive _ h.1.2).ne' (hM₀ q h)
  have hx0 := J.space.clm_apply (continuousOn_const (c := (1 : ℝ)))
  have hValue : ContinuousOn (fun q : (ℝ × ℝ) × I => C q.2 q.1.1 q.1.2) (Dom ×ˢ univ) := by
    apply ((hM.inv₀ hM₀).neg.mul hx0).congr
    intro q h
    change -(m q.1.2)⁻¹ * deriv (A q.2 q.1.1) q.1.2 =
      -(m q.1.2)⁻¹ * (J.jets q.2).space q.1.1 q.1.2 1
    rw [((J.jets q.2).scalar_hasDerivAt_space h.1).deriv]
  have hQTime : ContinuousOn (fun q : (ℝ × ℝ) × I => (Q q.2).time q.1.1 q.1.2) (Dom ×ˢ univ) :=
    (hw.neg.div hM hM₀).congr (fun q h => (hFormula q.2 q.1.1 q.1.2 h.1).2.2.1)
  have hQx : ContinuousOn (fun q : (ℝ × ℝ) × I => (Q q.2).space q.1.1 q.1.2 1) (Dom ×ˢ univ) :=
    (J.time.neg.div hV hV₀).congr (fun q h => (hFormula q.2 q.1.1 q.1.2 h.1).1)
  have hQxx : ContinuousOn (fun q : (ℝ × ℝ) × I => (Q q.2).hessian q.1.1 q.1.2 1 1) (Dom ×ˢ univ) :=
    (((hw.neg.mul hV).sub (J.time.neg.mul (hδ.mul hM))).div
      (hV.pow 2) (fun q h => pow_ne_zero 2 (hV₀ q h))).congr
      (fun q h => (hFormula q.2 q.1.1 q.1.2 h.1).2.1)
  exact ⟨C12JointFamilyOn.of_scalar_evaluations Q hValue hQTime hQx hQxx,
    fun z t x hx => (hFormula z t x hx).2.2.2⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
