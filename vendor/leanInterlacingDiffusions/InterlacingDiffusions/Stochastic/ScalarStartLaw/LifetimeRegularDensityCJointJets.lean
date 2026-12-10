module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityJointJets

/-! Joint terminal continuity of the literal scale-flux C row. The
existing C-entry derivative theorem supplies its exact scalar formulas. -/

@[expose] public section
noncomputable section

open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

set_option maxHeartbeats 1100000 in
/-- The actual C row has joint terminal continuity of every backward jet.
It uses the dual generator and the source compatible scale normalization. -/
theorem exists_actualLifetimeRegularDensityReal_CEntry_joint_jets :
    let D := Ioi (0 : ℝ) ×ˢ I
    let p := actualLifetimeRegularDensityReal F R hNull hc hk
    let C (z : I) := scalarBlockCEntry a b c k (fun t x => p t x z.val)
    ∃ J : C12JointFamilyOn D C,
      ∀ (z : I) t x, (t,x) ∈ D →
        (J.jets z).time t x =
          a x * (J.jets z).hessian t x 1 1 + (deriv a x-b x) * (J.jets z).space t x 1 := by
  let D := Ioi (0 : ℝ) ×ˢ I
  let p := actualLifetimeRegularDensityReal F R hNull hc hk
  let pt (t x z : ℝ) := deriv (fun r => p r x z) t
  let W (z : I) (t x : ℝ) := deriv (fun y => pt t y z.val) x
  let C (z : I) := scalarBlockCEntry a b c k (fun t x => p t x z.val)
  let m := scalarScaleDensity a b c k
  let v (x : ℝ) := a x*m x
  let δ (x : ℝ) := deriv a x-b x
  obtain ⟨J,hTime,hPDE⟩ := exists_actualLifetimeRegularDensityReal_joint_backward_jets F R hNull hc hk
  let e (q : (ℝ × ℝ) × I) : (ℝ × ℝ) × ℝ := ((q.1.1,q.2.val),q.1.2)
  have he : Continuous e :=
    ((continuous_fst.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)
  have hw : ContinuousOn (fun q : (ℝ × ℝ) × I => W q.2 q.1.1 q.1.2) (D ×ˢ univ) :=
    (actualLifetimeRegularDensityReal_joint_time_deriv_start_derivs F R hNull hc hk).1.comp
      he.continuousOn (fun q h => ⟨⟨h.1.1,q.2.property⟩,h.1.2⟩)
  have hwSlice (z : I) : ContinuousOn (uncurry (W z)) D :=
    hw.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,mem_univ _⟩)
  have hDW (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt ((J.jets z).time t) (W z t x) x := by
    rw [hTime z]
    have hC2 := (actualLifetimeRegularDensityReal_time_deriv_backward F R hNull hc hk z ht).1
    exact ((hC2.contDiffAt (R.isOpen.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hCj (z : I) :=
    R.exists_scalarBlockCEntry_jets_with_formulas isOpen_Ioi (ordConnected_Ioi (a := (0 : ℝ)))
      hc hk (J.jets z) (fun t ht x hx => hPDE z t x ⟨ht,hx⟩) (hDW z) (hwSlice z)
  let Q (z : I) : C12JetsOn D (C z) := (hCj z).choose
  have hFormula (z : I) (t x : ℝ) (h : (t,x) ∈ D) :
      (Q z).space t x 1 = -(J.jets z).time t x / v x ∧
      (Q z).hessian t x 1 1 =
        (-W z t x * v x - -(J.jets z).time t x * (δ x * m x)) / v x ^ 2 ∧
      (Q z).time t x = -W z t x / m x ∧
      (Q z).time t x = a x * (Q z).hessian t x 1 1 + δ x * (Q z).space t x 1 :=
    (hCj z).choose_spec t h.1 x h.2
  let g (q : (ℝ × ℝ) × I) := q.1.2
  have hg : Continuous g := continuous_snd.comp continuous_fst
  have hm : MapsTo g (D ×ˢ univ) I := fun _ h => h.1.2
  have hM : ContinuousOn (fun q => m (g q)) (D ×ˢ univ) :=
    (R.scaleDensity_continuousOn hc k).comp hg.continuousOn hm
  have hM₀ (q : (ℝ × ℝ) × I) (_h : q ∈ D ×ˢ univ) : m (g q) ≠ 0 :=
    (scalarScaleDensity_pos a b c hk (g q)).ne'
  have hδ : ContinuousOn (fun q => δ (g q)) (D ×ˢ univ) :=
    R.dual.drift.comp hg.continuousOn hm
  have ha : ContinuousOn (fun q => a (g q)) (D ×ˢ univ) :=
    R.diffusion.continuousOn.comp hg.continuousOn hm
  have hV : ContinuousOn (fun q => v (g q)) (D ×ˢ univ) := ha.mul hM
  have hV₀ (q : (ℝ × ℝ) × I) (h : q ∈ D ×ˢ univ) : v (g q) ≠ 0 :=
    mul_ne_zero (R.positive _ h.1.2).ne' (hM₀ q h)
  have hx0 := J.space.clm_apply (continuousOn_const (c := (1 : ℝ)))
  have hValue : ContinuousOn (fun q : (ℝ × ℝ) × I => C q.2 q.1.1 q.1.2) (D ×ˢ univ) := by
    apply ((hM.inv₀ hM₀).neg.mul hx0).congr
    intro q h
    change -(m q.1.2)⁻¹ * deriv (fun x => p q.1.1 x q.2.val) q.1.2 =
      -(m q.1.2)⁻¹ * (J.jets q.2).space q.1.1 q.1.2 1
    rw [((J.jets q.2).scalar_hasDerivAt_space h.1).deriv]
  have hQTime : ContinuousOn (fun q : (ℝ × ℝ) × I => (Q q.2).time q.1.1 q.1.2) (D ×ˢ univ) :=
    (hw.neg.div hM hM₀).congr (fun q h => (hFormula q.2 q.1.1 q.1.2 h.1).2.2.1)
  have hQx : ContinuousOn (fun q : (ℝ × ℝ) × I => (Q q.2).space q.1.1 q.1.2 1) (D ×ˢ univ) :=
    (J.time.neg.div hV hV₀).congr (fun q h => (hFormula q.2 q.1.1 q.1.2 h.1).1)
  have hQxx : ContinuousOn (fun q : (ℝ × ℝ) × I => (Q q.2).hessian q.1.1 q.1.2 1 1) (D ×ˢ univ) :=
    (((hw.neg.mul hV).sub (J.time.neg.mul (hδ.mul hM))).div
      (hV.pow 2) (fun q h => pow_ne_zero 2 (hV₀ q h))).congr
      (fun q h => (hFormula q.2 q.1.1 q.1.2 h.1).2.1)
  exact ⟨C12JointFamilyOn.of_scalar_evaluations Q hValue hQTime hQx hQxx,
    fun z t x hx => (hFormula z t x hx).2.2.2⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
