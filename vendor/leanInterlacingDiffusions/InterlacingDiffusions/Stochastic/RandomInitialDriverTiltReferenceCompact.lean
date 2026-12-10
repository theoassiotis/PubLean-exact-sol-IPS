module

public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltReferenceKilling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactKilledKMIdentity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorJointStoppedLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorStoppedParameterLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorSurvival
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity

/-! The earlier-event collision-killed law of the compact global scale
reference follows by applying a closed-prefix survival test to its actual
whole-vector restart. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- For a strictly ordered continuous reference, the closed-prefix
collision and compact physical killings together are exactly open-chamber
membership throughout that prefix. -/
theorem compactKilledEvent_eq_openPathSurvival {Ω : Type*} {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hX : ∀ ω, Continuous (fun t => X t ω))
    (hStart : ∀ ω, StrictMono (X 0 ω)) (l u : ℝ) {V t : ℝ≥0} (ht : t < V) :
    (collisionEvent X t)ᶜ ∩ compactVectorSurvival X l u V (fun _ => t) =
      openPathSurvival (interiorStrictChamber (Ioo l u) n) X t := by
  ext ω
  change ((ω ∉ collisionEvent X t) ∧
    (∀ i, t < scalarInteriorExit (fun r ω => X r ω i) l u V ω)) ↔
    ∀ r ≤ t, StrictMono (X r ω) ∧ ∀ i, X r ω i ∈ Ioo l u
  constructor
  · rintro ⟨hCollision, hSpace⟩ r hr
    refine ⟨strictMono_of_no_collision (fun q => X q ω) (hX ω) (hStart ω) r ?_, fun i => ?_⟩
    · intro q hq
      by_contra h
      exact hCollision ⟨q,hq.trans hr,h⟩
    · exact (scalarInteriorExit_survives_iff _ l u ht ω
        ((continuous_apply i).comp (hX ω))).mp (hSpace i) r hr
  · intro hLive
    constructor
    · rintro ⟨r,hr,he⟩
      exact he (hLive r hr).1.injective
    · intro i
      exact (scalarInteriorExit_survives_iff _ l u ht ω
        ((continuous_apply i).comp (hX ω))).mpr (fun r hr => (hLive r hr).2 i)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin n → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {L C : ℝ≥0} (hσ : LipschitzWith L σ)
  (Z : ∀ i x, GlobalScalarSolution P (B i) (hB i) ℱ (hBa i) (hind i) σ hσ.continuous x)

local notation "K" => globalScalarJointContinuousPathKernel hσ Z

/-- The upper reference on one compact scale chart has the collision-killed
conditional law on the original shared filtration. -/
theorem globalScalarJoint_compactKilled_earlier_event_transition
    (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (x : Fin n → ℝ) (hx : StrictMono x) (l u : ℝ) {s t V : ℝ≥0}
    (hst : s ≤ t) (htV : t < V) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    let X (r : ℝ≥0) (ω : Ω) (i : Fin n) := (Z i (x i)).path r ω
    let eval (r : ℝ≥0) (w : Fin n → ContinuousMap ℝ≥0 ℝ) (i : Fin n) := w i r
    let S := interiorStrictChamber (Ioo l u) n
    compactCollisionKilledLaw (P.restrict A) X l u V t id =
      killedFuturePathKernel K (openPathSurvival S eval (t-s)) (eval (t-s)) ∘ₘ
        compactCollisionKilledLaw (P.restrict A) X l u V s id := by
  intro X eval S
  have hm (r : ℝ≥0) : Measurable[ℱ r] (X r) := by
    let : MeasurableSpace Ω := ℱ r
    exact Measurable.of_eval fun i => ((Z i (x i)).adapted r).measurable
  have hc (ω : Ω) : Continuous (fun r => X r ω) :=
    continuous_pi fun i => (Z i (x i)).continuous_path ω
  have hx0 (ω : Ω) : StrictMono (X 0 ω) := by
    have he : X 0 ω = x := funext fun i => (Z i (x i)).initial ω
    exact he.symm ▸ hx
  have hEval (r : ℝ≥0) : Measurable (eval r) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval r).comp (measurable_pi_apply i)
  have hEvalC (w : Fin n → ContinuousMap ℝ≥0 ℝ) : Continuous (fun r => eval r w) :=
    continuous_pi fun i => (w i).continuous
  let W := continuousVectorFuture X hc (fun _ => s)
  have hW : Measurable W :=
    measurable_continuousVectorFuture X hc (fun r => (hm r).mono (ℱ.le r) le_rfl) _
      measurable_const
  have hevalW (ω : Ω) (r : ℝ≥0) : eval r (W ω) = X (s+r) ω := rfl
  have hR : IsStoppingTime ℱ (fun _ : Ω => (s : WithTop ℝ≥0)) := isStoppingTime_const ℱ s
  have hRestart (E : Set Ω) (hE : MeasurableSet[ℱ s] E) :
      (P.restrict E).map W = K ∘ₘ (P.restrict E).map (X s) := by
    have hE' : MeasurableSet[hR.measurableSpace] E := by
      rw [show hR.measurableSpace = ℱ s from IsStoppingTime.measurableSpace_const ℱ s]
      exact hE
    have he := globalScalarJointContinuousPath_stoppedFuture_law_eq_bind hσ hσb Z hPaths hVector hNull
      x hR s (ae_of_all _ fun _ => le_rfl) hE'
    exact he
  have hS : IsOpen S := isOpen_interiorStrictChamber isOpen_Ioo n
  have hTransition := openPathSurvival_earlier_event_transition P ℱ hS X hm hc eval hEval hEvalC K
    s t hst W hW hevalW hRestart A hA
  simp only [compactCollisionKilledLaw,id_eq,
    compactKilledEvent_eq_openPathSurvival X hc hx0 l u htV,
    compactKilledEvent_eq_openPathSurvival X hc hx0 l u (hst.trans_lt htV)]
  change ((P.restrict A).restrict (openPathSurvival S X t)).map (X t) = _ ∘ₘ
    ((P.restrict A).restrict (openPathSurvival S X s)).map (X s)
  have hM (u : ℝ≥0) : MeasurableSet (openPathSurvival S X u) :=
    measurableSet_openPathSurvival hS X u (fun r _ => (hm r).mono (ℱ.le r) le_rfl) hc
  rw [Measure.restrict_restrict (hM t), Measure.restrict_restrict (hM s)]
  simpa only [inter_comm A] using hTransition

/-- The path-killed compact kernel is the literal compact collision-killed
terminal measure when its input is a strict starting vector. -/
theorem globalScalarJoint_compactKilledKernel_apply
    (x : Fin n → ℝ) (hx : StrictMono x) (l u : ℝ) {t V : ℝ≥0} (htV : t < V) :
    let X (r : ℝ≥0) (ω : Ω) (i : Fin n) := (Z i (x i)).path r ω
    let eval (r : ℝ≥0) (w : Fin n → ContinuousMap ℝ≥0 ℝ) (i : Fin n) := w i r
    let S := interiorStrictChamber (Ioo l u) n
    killedFuturePathKernel K (openPathSurvival S eval t) (eval t) x =
      compactCollisionKilledLaw P X l u V t id := by
  intro X eval S
  let W := globalScalarJointContinuousPath hσ Z x
  let D := openPathSurvival S eval t
  have hEval (r : ℝ≥0) : Measurable (eval r) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval r).comp (measurable_pi_apply i)
  have hEvalC (w : Fin n → ContinuousMap ℝ≥0 ℝ) : Continuous (fun r => eval r w) :=
    continuous_pi fun i => (w i).continuous
  have hS : IsOpen S := isOpen_interiorStrictChamber isOpen_Ioo n
  have hD : MeasurableSet D := measurableSet_openPathSurvival hS eval t (fun r _ => hEval r) hEvalC
  have hc (ω : Ω) : Continuous (fun r => X r ω) :=
    continuous_pi fun i => (Z i (x i)).continuous_path ω
  have hx0 (ω : Ω) : StrictMono (X 0 ω) := by
    have he : X 0 ω = x := funext fun i => (Z i (x i)).initial ω
    exact he.symm ▸ hx
  rw [killedFuturePathKernel_apply _ hD (hEval t), globalScalarJointContinuousPathKernel_apply]
  change ((P.map W).restrict D).map (eval t) = _
  rw [Measure.restrict_map (globalScalarJointContinuousPath_measurable hσ Z x) hD,
    Measure.map_map (hEval t) (globalScalarJointContinuousPath_measurable hσ Z x)]
  change (P.restrict (openPathSurvival S X t)).map (X t) = _
  simp only [compactCollisionKilledLaw, id_eq, compactKilledEvent_eq_openPathSurvival X hc hx0 l u htV]
  rfl

/-- A compact collision-killed transition survives the inverse scale
transport to the original diffusion coefficients on the physical chart. -/
theorem compactKilled_earlier_transition_of_scale_transport {Ξ : Type*}
    [MeasurableSpace Ξ] (P₁ : Measure Ξ) (A : Set Ξ)
    (X : ℝ≥0 → Ξ → Fin n → ℝ) (hX : ∀ r, Measurable (X r))
    (hc : ∀ ω, Continuous (fun r => X r ω)) (hx : ∀ ω, StrictMono (X 0 ω))
    (l u l' u' : ℝ) {s t V : ℝ≥0} (hst : s ≤ t) (htV : t < V)
    (g f : ℝ → ℝ) (hg : Measurable g) (hf : Measurable f)
    (hMono : StrictMonoOn g (Ioo l u)) (hInv : ∀ q ∈ Ioo l u, f (g q) = q)
    (hClock : ∀ ω i, scalarInteriorExit (fun r ω => X r ω i) l u V ω =
      scalarInteriorExit (fun r ω => g (X r ω i)) l' u' V ω)
    (K₀ : Kernel (Fin n → ℝ) (Fin n → ℝ))
    (hStep : compactCollisionKilledLaw (P₁.restrict A) X l u V t id =
      K₀ ∘ₘ compactCollisionKilledLaw (P₁.restrict A) X l u V s id) :
    let Y (r : ℝ≥0) (ω : Ξ) (i : Fin n) := g (X r ω i)
    let G (x : Fin n → ℝ) (i : Fin n) := g (x i)
    let F (y : Fin n → ℝ) (i : Fin n) := f (y i)
    let hF : Measurable F := Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i))
    compactCollisionKilledLaw (P₁.restrict A) Y l' u' V t id =
      (K₀.map G).comap F hF ∘ₘ compactCollisionKilledLaw (P₁.restrict A) Y l' u' V s id := by
  intro Y G F hF
  have hG : Measurable G := Measurable.of_eval fun i => hg.comp (measurable_pi_apply i)
  let D (r : ℝ≥0) := (collisionEvent X r)ᶜ ∩ compactVectorSurvival X l u V (fun _ => r)
  have hD (r : ℝ≥0) (hr : r < V) : MeasurableSet (D r) := by
    dsimp only [D]
    rw [compactKilledEvent_eq_openPathSurvival X hc hx l u hr]
    exact measurableSet_openPathSurvival (isOpen_interiorStrictChamber (I := Ioo l u) isOpen_Ioo n)
      X r (fun q _ => hX q) hc
  have hDomain (r : ℝ≥0) (hr : r < V) (ω : Ξ)
      (hω : ω ∈ compactVectorSurvival X l u V (fun _ => r)) (q : ℝ≥0) (hqr : q ≤ r) (i : Fin n) :
      X q ω i ∈ Ioo l u :=
    (scalarInteriorExit_survives_iff _ l u hr ω ((continuous_apply i).comp (hc ω))).mp (hω i) q hqr
  have hGate (r : ℝ≥0) (hr : r < V) :
      D r = (collisionEvent Y r)ᶜ ∩ compactVectorSurvival Y l' u' V (fun _ => r) := by
    have hSurv : compactVectorSurvival X l u V (fun _ => r) =
        compactVectorSurvival Y l' u' V (fun _ => r) := by
      ext ω
      simp only [compactVectorSurvival, mem_ofPred_eq, hClock, Y]
    dsimp only [D]
    rw [← hSurv]
    ext ω
    apply and_congr_left
    intro hω
    apply not_congr
    constructor
    · rintro ⟨v,hv,hc₀⟩
      refine ⟨v,hv,?_⟩
      intro hi
      apply hc₀
      intro i j hij
      exact hi (congrArg g hij)
    · rintro ⟨v,hv,hc₀⟩
      refine ⟨v,hv,?_⟩
      intro hi
      apply hc₀
      intro i j hij
      exact hi (hMono.injOn (hDomain r hr ω hω v hv i) (hDomain r hr ω hω v hv j) hij)
  have hBeforeInv : (fun ω => F (G (X s ω))) =ᵐ[(P₁.restrict A).restrict (D s)] X s := by
    filter_upwards [ae_restrict_mem (hD s (hst.trans_lt htV))] with ω hω
    exact funext fun i => hInv _ (hDomain s (hst.trans_lt htV) ω hω.2 s le_rfl i)
  have h := killedTransition_map_of_inverse_on_earlier_law
    ((P₁.restrict A).restrict (D s)) ((P₁.restrict A).restrict (D t))
    (X s) (X t) (hX s) (hX t) K₀ hStep G hG F hF hBeforeInv
  simp only [compactCollisionKilledLaw, id_eq, ← hGate t htV, ← hGate s (hst.trans_lt htV)]
  change ((P₁.restrict A).restrict (D t)).map (G ∘ X t) = (K₀.map G).comap F hF ∘ₘ
    ((P₁.restrict A).restrict (D s)).map (G ∘ X s)
  exact h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
