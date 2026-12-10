module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityJets
public import InterlacingDiffusions.Analysis.C12JointScalarJets

/-! Joint terminal continuity of the genuine backward density jets.
The same theorem applies to the primal A rows and the dual D rows. -/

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

set_option maxHeartbeats 800000 in
/-- The actual killed transition density has genuine backward jets over
the whole interior terminal family. The time jet is the canonical
time derivative on every terminal slice. -/
theorem exists_actualLifetimeRegularDensityReal_joint_backward_jets :
    let D := Ioi (0 : ℝ) ×ˢ I
    let p := actualLifetimeRegularDensityReal F R hNull hc hk
    ∃ J : C12JointFamilyOn D (fun z : I => fun t x => p t x z.val),
      (∀ z : I, (J.jets z).time = fun t x => deriv (fun r => p r x z.val) t) ∧
      (∀ (z : I) t x, (t,x) ∈ D →
        (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1) := by
  let D := Ioi (0 : ℝ) ×ˢ I
  let p := actualLifetimeRegularDensityReal F R hNull hc hk
  let pt (t x z : ℝ) := deriv (fun r => p r x z) t
  let J (z : I) : C12JetsOn D (fun t x => p t x z.val) :=
    (exists_actualLifetimeRegularDensityReal_backward_jets F R hNull hc hk z).choose
  have hTime (z : I) : (J z).time = fun t x => pt t x z.val :=
    (exists_actualLifetimeRegularDensityReal_backward_jets F R hNull hc hk z).choose_spec.1
  have hPDE (z : I) (t x : ℝ) (h : (t,x) ∈ D) :
      (J z).time t x = a x * (J z).hessian t x 1 1 + b x * (J z).space t x 1 :=
    (exists_actualLifetimeRegularDensityReal_backward_jets F R hNull hc hk z).choose_spec.2
      t h.1 x h.2
  let e (q : (ℝ × ℝ) × I) : ℝ × ℝ × ℝ := (q.1.1,q.1.2,q.2.val)
  have he : Continuous e :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hm : MapsTo e (D ×ˢ univ) (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) :=
    fun q h => ⟨h.1.1,h.1.2,q.2.property⟩
  have hp : ContinuousOn (fun q : ℝ × ℝ × ℝ => p q.1 q.2.1 q.2.2)
      (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) := by
    intro q hq
    have h : ContinuousAt (fun v : ℝ × ℝ × ℝ => p v.1 v.2.1 v.2.2) q :=
      actualLifetimeRegularDensityReal_continuousAt F R hNull hc hk (z := q) hq.1 hq.2.1 hq.2.2
    exact h.continuousWithinAt
  have hpt : ContinuousOn (fun q : ℝ × ℝ × ℝ => pt q.1 q.2.1 q.2.2)
      (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) := by
    intro q hq
    have h : ContinuousAt (fun v : ℝ × ℝ × ℝ => pt v.1 v.2.1 v.2.2) q :=
      actualLifetimeRegularDensityReal_time_deriv_continuousAt F R hNull hc hk (z := q)
        hq.1 hq.2.1 hq.2.2
    exact h.continuousWithinAt
  have hv : ContinuousOn (fun q : (ℝ × ℝ) × I => p q.1.1 q.1.2 q.2.val) (D ×ˢ univ) :=
    hp.comp he.continuousOn hm
  have ht : ContinuousOn (fun q : (ℝ × ℝ) × I => (J q.2).time q.1.1 q.1.2) (D ×ˢ univ) :=
    (hpt.comp he.continuousOn hm).congr (fun q _ => congrFun (congrFun (hTime q.2) q.1.1) q.1.2)
  let e' (q : (ℝ × ℝ) × I) : (ℝ × ℝ) × ℝ := ((q.1.1,q.2.val),q.1.2)
  have he' : Continuous e' :=
    ((continuous_fst.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)
  have hm' : MapsTo e' (D ×ˢ univ) (D ×ˢ I) :=
    fun q h => ⟨⟨h.1.1,q.2.property⟩,h.1.2⟩
  have hj := actualLifetimeRegularDensityReal_joint_start_derivs F R hNull hc hk
  have hx : ContinuousOn (fun q : (ℝ × ℝ) × I => (J q.2).space q.1.1 q.1.2 1) (D ×ˢ univ) :=
    (hj.1.comp he'.continuousOn hm').congr (fun q h => ((J q.2).scalar_hasDerivAt_space h.1).deriv.symm)
  have hD : IsOpen D := isOpen_Ioi.prod R.isOpen
  have hxx : ContinuousOn (fun q : (ℝ × ℝ) × I => (J q.2).hessian q.1.1 q.1.2 1 1) (D ×ˢ univ) :=
    (hj.2.comp he'.continuousOn hm').congr (fun q h => ((J q.2).scalar_hasDerivAt_second hD h.1).deriv.symm)
  exact ⟨C12JointFamilyOn.of_scalar_evaluations J hv ht hx hxx,hTime,hPDE⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
