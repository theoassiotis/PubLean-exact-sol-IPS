module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDensityBackward
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityJointFlux
public import InterlacingDiffusions.Analysis.C12JointScalarJets

/-! Joint interior backward jets for the actual one-wall transition density. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open InterlacingDiffusions InterlacingDiffusions.Analysis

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


include hq hEnd in
/-- Interior A jets of the literal continued density, jointly continuous
also in the interior terminal parameter. -/
theorem exists_averagedDensity_joint_backward_jets_oneWall (u v : I) (huv : u.val < v.val) :
    let Dom := Ioi (0 : ℝ) ×ˢ I
    let A (z : I) (t x : ℝ) := F.averagedDensity G hNull R D L hb hρ hnoise hc hk
      t.toNNReal u v x z.val
    ∃ J : C12JointFamilyOn Dom A, ∀ (z : I) t x, (t,x) ∈ Dom →
      (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1 := by
  let Dom := Ioi (0 : ℝ) ×ˢ I
  let A (z : I) (t x : ℝ) :=
    F.averagedDensity G hNull R D L hb hρ hnoise hc hk t.toNNReal u v x z.val
  obtain ⟨d,hd,hTime,hGen⟩ := F.exists_averagedDensity_backward G R hNull hc hk D L hb hρ hnoise
    hq hEnd u v huv
  let first (z : I) (t x : ℝ) := deriv (A z t) x
  let second (z : I) (t x : ℝ) := (d t x z.val-b x*first z t x)/a x
  let E (w : (ℝ × ℝ) × I) : ℝ × ℝ × ℝ := (w.1.1,w.1.2,w.2.val)
  have hE : Continuous E :=
    continuous_fst.fst.prodMk (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd))
  have hMap : MapsTo E (Dom ×ˢ univ) (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) :=
    fun w hw => ⟨hw.1.1,hw.1.2,w.2.property⟩
  have hVal : ContinuousOn (fun w : (ℝ × ℝ) × I => A w.2 w.1.1 w.1.2) (Dom ×ˢ univ) :=
    (F.averagedDensity_joint_continuousOn G hNull R D L hb hρ hnoise hc hk hq hEnd u v huv.le).comp
      hE.continuousOn hMap
  have hTimeJ : ContinuousOn (fun w : (ℝ × ℝ) × I => d w.1.1 w.1.2 w.2.val) (Dom ×ˢ univ) :=
    hd.comp hE.continuousOn hMap
  have hFirstJ : ContinuousOn (fun w : (ℝ × ℝ) × I => first w.2 w.1.1 w.1.2) (Dom ×ˢ univ) :=
    (F.averagedDensity_start_deriv_joint_continuousOn G hNull R D L hb hρ hnoise hc hk
      hq hEnd u v huv).comp hE.continuousOn hMap
  have hAt (w : (ℝ × ℝ) × I) (hw : w ∈ Dom ×ˢ univ) : w.1.2 ∈ I := hw.1.2
  have ha : ContinuousOn (fun w : (ℝ × ℝ) × I => a w.1.2) (Dom ×ˢ univ) :=
    R.diffusion.continuousOn.comp continuous_fst.snd.continuousOn hAt
  have hbJ : ContinuousOn (fun w : (ℝ × ℝ) × I => b w.1.2) (Dom ×ˢ univ) :=
    R.drift.comp continuous_fst.snd.continuousOn hAt
  have hSecondJ : ContinuousOn (fun w : (ℝ × ℝ) × I => second w.2 w.1.1 w.1.2) (Dom ×ˢ univ) :=
    (hTimeJ.sub (hbJ.mul hFirstJ)).div ha (fun w hw => (R.positive _ (hAt w hw)).ne')
  have hDeriv (z : I) (t x : ℝ) (hp : (t,x) ∈ Dom) :
      HasDerivAt (A z t) (first z t x) x :=
    (F.averagedDensity_start_deriv G hNull R D L hb hρ hnoise hc hk hq hEnd
      (Real.toNNReal_pos.mpr hp.1) u v ⟨x,hp.2⟩ z huv).differentiableAt.hasDerivAt
  have hSecond (z : I) (t x : ℝ) (hp : (t,x) ∈ Dom) :
      HasDerivAt (first z t) (second z t x) x := by
    have hC₂ := (hGen t hp.1 z.val z.property).1
    have hAt : ContDiffAt ℝ 1 (deriv (A z t)) x :=
      (hC₂.contDiffAt (R.isOpen.mem_nhds hp.2)).derivWithin (by norm_num)
    have hEq := (hGen t hp.1 z.val z.property).2 hp.2
    change scalarDiffusionGenerator a b (A z t) x = d t x z.val at hEq
    apply (hAt.differentiableAt one_ne_zero).hasDerivAt.congr_deriv
    change deriv (first z t) x = second z t x
    apply (eq_div_iff (R.positive x hp.2).ne').2
    change a x * deriv (first z t) x + b x * first z t x = d t x z.val at hEq
    rw [mul_comm]
    linarith only [hEq]
  let L₀ : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  let L₁ : (ℝ →L[ℝ] ℝ) ≃L[ℝ] (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toSpanSingletonCLE
  have restrict {f : ((ℝ × ℝ) × I) → ℝ} (hf : ContinuousOn f (Dom ×ˢ univ)) (z : I) :
      ContinuousOn (fun w : ℝ × ℝ => f (w,z)) Dom :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hw => ⟨hw, mem_univ _⟩)
  let J (z : I) : C12JetsOn Dom (A z) :=
    { time := fun t x => d t x z.val
      space := fun t x => L₀ (first z t x)
      hessian := fun t x => L₁ (L₀ (second z t x))
      continuous_value := restrict hVal z
      continuous_time := restrict hTimeJ z
      continuous_space := L₀.continuous.comp_continuousOn (restrict hFirstJ z)
      continuous_hessian := L₁.continuous.comp_continuousOn
        (L₀.continuous.comp_continuousOn (restrict hSecondJ z))
      hasDerivAt_time := fun t x hp => hTime t hp.1 x hp.2 z.val z.property
      hasFDerivAt_space := fun t x hp => (hDeriv z t x hp).hasFDerivAt
      hasFDerivAt_hessian := fun t x hp =>
        ((L₀.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt x (hSecond z t x hp)).hasFDerivAt }
  refine ⟨C12JointFamilyOn.of_scalar_evaluations J hVal hTimeJ ?_ ?_,?_⟩
  · change ContinuousOn (fun w : (ℝ × ℝ) × I => L₀ (first w.2 w.1.1 w.1.2) 1) (Dom ×ˢ univ)
    simpa [L₀] using hFirstJ
  · change ContinuousOn (fun w : (ℝ × ℝ) × I =>
      L₁ (L₀ (second w.2 w.1.1 w.1.2)) 1 1) (Dom ×ˢ univ)
    simpa [L₀,L₁] using hSecondJ
  · intro z t x hp
    change d t x z.val = a x * L₁ (L₀ (second z t x)) 1 1 + b x * L₀ (first z t x) 1
    have ev₀ (r : ℝ) : L₀ r 1 = r := by simp [L₀]
    have ev₁ (r : ℝ →L[ℝ] ℝ) : L₁ r 1 = r := by simp [L₁]
    rw [ev₁,ev₀,ev₀]
    simp only [second]
    field_simp [(R.positive x hp.2).ne']
    ring

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
