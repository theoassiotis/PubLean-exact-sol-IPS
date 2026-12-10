module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointDualTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRelativeDensityTimeJet

/-! Interior backward jets for the lower C and D rows of the two finite
regular reflecting primal model. No dual derivative at an absorbing
endpoint is needed in the stopped determinant calculation. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u c : ℝ} {E : ScalarTwoRegularExtension a b l u}
  {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ Ioo l u) {k : ℝ} (hk : 0 < k)

set_option quotPrecheck false
local notation "I" => Ioo l u
local notation "Dom" => (Ioi (0 : ℝ) ×ˢ I)
local notation "hKhat" => (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ _)) hk))
local notation "phat" => actualLifetimeRegularDensityReal G (dualInteriorRegular (E := E)) hNull hc hKhat
local notation "bhat" => (fun r => deriv a r-b r)

/-- The actual killed dual density gives all lower D row jets with the
original source diffusion and dual drift on the open interval. -/
theorem exists_actualTwoRegularDualD_joint_backward_jets :
    ∃ J : C12JointFamilyOn Dom (fun z : I => fun t x => phat t x z.val),
      ∀ (z : I) t x, (t,x) ∈ Dom →
        (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + bhat x * (J.jets z).space t x 1 := by
  obtain ⟨J,_,hPDE⟩ := exists_actualLifetimeRegularDensityReal_joint_backward_jets
    G (dualInteriorRegular (E := E)) hNull hc hKhat
  refine ⟨J,fun z t x hx => ?_⟩
  have hd : E.dualDrift x = bhat x := E.dual_drift_eq hx.2
  simpa only [E.diffusion_eq (Ioo_subset_Icc_self hx.2),hd] using hPDE z t x hx

/-- Starting derivatives of the actual primal density, coupled with the
actual dual mixed derivative, give all interior C row jets. The only
primal inputs are its backward row jets and its mixed CDF derivative
identity. -/
theorem exists_actualTwoRegularDualC_joint_backward_jets
    (R : ScalarDiffusionRegularOn a b I) (p : ℝ → ℝ → ℝ → ℝ)
    (J : C12JointFamilyOn Dom (fun z : I => fun t x => p t x z.val))
    (hPDE : ∀ (z : I) t x, (t,x) ∈ Dom →
      (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1)
    (hStart : ∀ (z x : I) (t : ℝ), 0 < t →
      HasDerivAt (fun v => p t v z.val) (-deriv (fun v => phat t v x.val) z.val) x.val) :
    ∃ Q : C12JointFamilyOn Dom (fun z : I => scalarBlockCEntry a b c k (fun t x => p t x z.val)),
      ∀ (z : I) t x, (t,x) ∈ Dom →
        (Q.jets z).time t x = a x * (Q.jets z).hessian t x 1 1 + bhat x * (Q.jets z).space t x 1 := by
  let A (z : I) (t x : ℝ) := p t x z.val
  let C (z : I) := scalarBlockCEntry a b c k (A z)
  let first (t y x : ℝ) := -deriv (fun v => phat t v x) y
  let mixed (t y x : ℝ) := deriv (fun r => first r y x) t
  let W (z : I) (t x : ℝ) := mixed t z.val x
  let m := scalarScaleDensity a b c k
  let w (x : ℝ) := a x*m x
  let R₀ : ScalarDiffusionRegularOn E.diffusion E.drift I :=
    ⟨isOpen_Ioo,ordConnected_Ioo,E.regular.diffusion.mono (subset_univ _),
      fun z _ => E.regular.positive z (mem_univ _), E.regular.drift.mono (subset_univ _)⟩
  have hMixed := OneWallLifetimeKernelFamily.relativeDensityIntegrand_timeDerivative G R₀ hNull hc hk
  have hFirstJoint : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => first q.1.1 q.1.2 q.2)
      (Dom ×ˢ I) := hMixed.2.1
  have hMixedJoint : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => mixed q.1.1 q.1.2 q.2)
      (Dom ×ˢ I) := hMixed.2.2
  let e (q : (ℝ × ℝ) × I) : (ℝ × ℝ) × ℝ := ((q.1.1,q.2.val),q.1.2)
  have he : Continuous e :=
    (continuous_fst.fst.prodMk (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst.snd
  have hw : ContinuousOn (fun q : (ℝ × ℝ) × I => W q.2 q.1.1 q.1.2) (Dom ×ˢ univ) :=
    hMixedJoint.comp (f := e) he.continuousOn (fun q h => ⟨⟨h.1.1,q.2.property⟩,h.1.2⟩)
  have hwSlice (z : I) : ContinuousOn (uncurry (W z)) Dom :=
    hw.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,mem_univ _⟩)
  have hDW (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt ((J.jets z).time t) (W z t x) x := by
    let f (x r : ℝ) := A z r x
    let e₀ (q : ℝ × ℝ) : (ℝ × ℝ) × ℝ := ((q.2,z.val),q.1)
    have he₀ : Continuous e₀ := (continuous_snd.prodMk continuous_const).prodMk continuous_fst
    have hMap : MapsTo e₀ (I ×ˢ Ioi (0 : ℝ)) (Dom ×ˢ I) :=
      fun q hq => ⟨⟨hq.2,z.property⟩,hq.1⟩
    have hFirstSwap : ContinuousOn (fun q : ℝ × ℝ => first q.2 z.val q.1) (I ×ˢ Ioi (0 : ℝ)) :=
      hFirstJoint.comp (f := e₀) he₀.continuousOn hMap
    have hMixedSwap : ContinuousOn (fun q : ℝ × ℝ => mixed q.2 z.val q.1) (I ×ˢ Ioi (0 : ℝ)) :=
      hMixedJoint.comp (f := e₀) he₀.continuousOn hMap
    have hSwap := hasDerivAt_time_of_space_derivative R.isOpen R.ordConnected isOpen_Ioi
      (p := f) (pt := fun x r => first r z.val x)
      (px := fun x r => deriv (fun s => A z s x) r)
      (ptx := fun x r => mixed r z.val x)
      (fun x hx r hr => hStart z ⟨x,hx⟩ r hr)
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
        (-W z t x * w x - -(J.jets z).time t x * (bhat x*m x)) / w x ^ 2 ∧
      (Q z).time t x = -W z t x / m x ∧
      (Q z).time t x = a x * (Q z).hessian t x 1 1 + bhat x * (Q z).space t x 1 :=
    (hCj z).choose_spec t h.1 x h.2
  let g (q : (ℝ × ℝ) × I) := q.1.2
  have hg : Continuous g := continuous_fst.snd
  have hm : MapsTo g (Dom ×ˢ univ) I := fun _ h => h.1.2
  have hM : ContinuousOn (fun q => m (g q)) (Dom ×ˢ univ) :=
    (R.scaleDensity_continuousOn hc k).comp hg.continuousOn hm
  have hM₀ (q : (ℝ × ℝ) × I) (_h : q ∈ Dom ×ˢ univ) : m (g q) ≠ 0 :=
    (scalarScaleDensity_pos a b c hk (g q)).ne'
  have hδ : ContinuousOn (fun q => bhat (g q)) (Dom ×ˢ univ) :=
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

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
