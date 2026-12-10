module

public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltReferenceCompact
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorCompactFreePaths

/-! A regular physical compact chart supplies a measurable reference
Karlin–McGregor transition and its actual earlier-event killed law. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem compactCollisionKilledLaw_zero_of_start {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hC : ∀ ω, Continuous (fun t => X t ω))
    (l u : ℝ) (x : interiorStrictChamber (Ioo l u) n) (hx : ∀ ω, X 0 ω = x.val)
    {V : ℝ≥0} (hV : 0 < V) :
    compactCollisionKilledLaw P X l u V 0 id = Measure.dirac x.val := by
  have hE : openPathSurvival (interiorStrictChamber (Ioo l u) n) X 0 = univ := by
    apply eq_univ_of_forall
    intro ω t ht
    have he : t = 0 := le_antisymm ht bot_le
    rw [he, hx]
    exact x.property
  have h0 : (fun ω i => id (X 0 ω i)) = fun _ => x.val := funext hx
  rw [compactCollisionKilledLaw,
    compactKilledEvent_eq_openPathSurvival X hC (fun ω => hx ω ▸ x.property.1) l u hV,
    hE, Measure.restrict_univ, h0, Measure.map_const, measure_univ, one_smul]

private theorem compactCollisionKilledLaw_ae_mem_chart {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hX : ∀ r, Measurable (X r))
    (hC : ∀ ω, Continuous (fun t => X t ω)) (hx : ∀ ω, StrictMono (X 0 ω))
    (l u : ℝ) {V r : ℝ≥0} (hr : r < V) :
    ∀ᵐ y ∂compactCollisionKilledLaw P X l u V r id, y ∈ interiorStrictChamber (Ioo l u) n := by
  let C := interiorStrictChamber (Ioo l u) n
  have hCopen : IsOpen C := isOpen_interiorStrictChamber isOpen_Ioo n
  have hEvent : MeasurableSet (openPathSurvival C X r) :=
    measurableSet_openPathSurvival hCopen X r (fun q _ => hX q) hC
  rw [compactCollisionKilledLaw, compactKilledEvent_eq_openPathSurvival X hC hx l u hr]
  change ∀ᵐ y ∂(P.restrict (openPathSurvival C X r)).map (X r), y ∈ C
  exact (ae_map_iff (hX r).aemeasurable hCopen.measurableSet).mpr
    ((ae_restrict_mem hEvent).mono fun ω hω => hω r le_rfl)

/-- On one physical compact chart, every strict initial row has actual
independent-coordinate source prefixes. One measurable killed kernel
identifies all their earlier-event and deterministic-start terminal laws. -/
theorem exists_regularCompact_strictReference
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l u C c : ℝ) (hAl : A < l) (hlu : l < u) (huC : u < C) (hc : c ∈ I)
    (hI : Icc A C ⊆ I) (V : ℝ≥0) (hV : 0 < V) :
    let S := interiorStrictChamber (Ioo l u) (n+1)
    ∃ (F : ∀ (x : S) i, ScalarStoppedPrefixSDE P (B i) (hB i) ℱ (hBa i) (hind i)
          (fun z => Real.sqrt (2*a z)) b l u (x.val i) V)
      (D : S → Fin (n+1) → ℝ≥0)
      (K : ℝ≥0 → Kernel (Fin (n+1) → ℝ) (Fin (n+1) → ℝ)),
      (∀ x i, ∀ᵐ ω ∂P, ∀ r, ‖(F x i).noise r ω‖ ≤ (D x i : ℝ)) ∧
      (∀ d z, z ∉ S → K d z = 0) ∧
      (∀ (x : S) t, t < V →
        K t x.val = compactCollisionKilledLaw P (fun r ω i => (F x i).path r ω) l u V t id) ∧
      ∀ (x : S) (s t : ℝ≥0), s ≤ t → t < V → ∀ U, MeasurableSet[ℱ s] U →
        let X (r : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (F x i).path r ω
        compactCollisionKilledLaw (P.restrict U) X l u V t id =
          K (t-s) ∘ₘ compactCollisionKilledLaw (P.restrict U) X l u V s id := by
  classical
  intro S
  obtain ⟨M,Z,hModel⟩ := exists_fixedAnchor_compactFreeScalePaths hB ℱ hBa hind (fun N _ => hNull N) R
    A l u C c hAl hlu huC hc hI V hV
  let toInside (x : S) (i : Fin (n+1)) : Ioo l u := ⟨x.val i,x.property.2 i⟩
  have hModel' (x : S) (i : Fin (n+1)) := hModel (toInside x) i
  choose F hPath hClock D hD using hModel'
  let scale := scalarScalePrimitive a b c 1
  have hScaleMono : StrictMonoOn scale I :=
    R.scalePrimitive_strictMonoOn hc (by norm_num : (0 : ℝ) < 1)
  have hAC := hAl.trans (hlu.trans huC)
  have hA : A ∈ I := hI ⟨le_rfl,hAC.le⟩
  have hC : C ∈ I := hI ⟨hAC.le,le_rfl⟩
  have hl : l ∈ I := hI ⟨hAl.le,(hlu.trans huC).le⟩
  have hu : u ∈ I := hI ⟨(hAl.trans hlu).le,huC.le⟩
  have hSub : Ioo l u ⊆ I := fun y hy =>
    hI ⟨hAl.le.trans hy.1.le,hy.2.le.trans huC.le⟩
  have hSclMeas : Measurable (fun y : Ioo l u => scale y.val) :=
    (continuousOn_iff_continuous_domRestrict.mp
      ((R.scalePrimitive_contDiffOn hc 1).continuousOn.mono hSub)).measurable
  let e : MeasurableEmbedding (Subtype.val : Ioo l u → ℝ) := MeasurableEmbedding.subtype_coe measurableSet_Ioo
  obtain ⟨f, hf, hfEq⟩ := e.exists_measurable_extend hSclMeas (fun _ => ⟨0⟩)
  have hfEq' (y : ℝ) (hy : y ∈ Ioo l u) : f y = scale y :=
    congrFun hfEq ⟨y,hy⟩
  let g := M.inverse
  have hg : Measurable g := M.smooth.continuous.measurable
  let J := Ioo (scale l) (scale u)
  have hInside (q : ℝ) (hq : q ∈ J) : q ∈ Icc (scale A) (scale C) :=
    ⟨(hScaleMono hA hl hAl).le.trans hq.1.le,hq.2.le.trans (hScaleMono hu hC huC).le⟩
  have hIm : Icc (scale A) (scale C) ⊆ scale '' I := by
    change Icc (scalarScalePrimitive a b c 1 A) (scalarScalePrimitive a b c 1 C) ⊆
      scalarScalePrimitive a b c 1 '' I
    rw [← R.scalePrimitive_image_segment hc (by norm_num : (0:ℝ)<1) hAC.le hI]
    exact image_mono hI
  have hgEq (q : ℝ) (hq : q ∈ J) : g q = scalarScaleInverse a b I c 1 q :=
    (M.inverse_eq _ (hInside q hq)).self_of_nhds
  have hgI (q : ℝ) (hq : q ∈ J) : g q ∈ I := by
    rw [hgEq q hq]
    exact ScalarDiffusionRegularOn.scaleInverse_mem (hIm (hInside q hq))
  have hScaleInv (q : ℝ) (hq : q ∈ J) : scale (g q) = q := by
    rw [hgEq q hq]
    exact ScalarDiffusionRegularOn.scale_scaleInverse (hIm (hInside q hq))
  have hgMono : StrictMonoOn g J := by
    intro q hq r hr hqr
    by_contra! hn
    have hs := hScaleMono.monotoneOn (hgI r hr) (hgI q hq) hn
    rw [hScaleInv r hr,hScaleInv q hq] at hs
    exact hqr.not_ge hs
  have hgDom (q : ℝ) (hq : q ∈ J) : g q ∈ Ioo l u := by
    constructor
    · by_contra! hn
      have hs := hScaleMono.monotoneOn (hgI q hq) hl hn
      rw [hScaleInv q hq] at hs
      exact hq.1.not_ge hs
    · by_contra! hn
      have hs := hScaleMono.monotoneOn hu (hgI q hq) hn
      rw [hScaleInv q hq] at hs
      exact hq.2.not_ge hs
  have hInv (q : ℝ) (hq : q ∈ J) : f (g q) = q :=
    (hfEq' _ (hgDom q hq)).trans (hScaleInv q hq)
  let gv (q : Fin (n+1) → ℝ) (i : Fin (n+1)) := g (q i)
  let fv (q : Fin (n+1) → ℝ) (i : Fin (n+1)) := f (q i)
  have hfv : Measurable fv := Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  let ev (r : ℝ≥0) (w : Fin (n+1) → ContinuousMap ℝ≥0 ℝ) (i : Fin (n+1)) := w i r
  let Kraw (r : ℝ≥0) := killedFuturePathKernel (globalScalarJointContinuousPathKernel M.lip Z)
    (openPathSurvival (interiorStrictChamber J (n+1)) ev r) (ev r)
  let Kphysical (r : ℝ≥0) := ((Kraw r).map gv).comap fv hfv
  have hS : MeasurableSet S := (isOpen_interiorStrictChamber (I := Ioo l u) isOpen_Ioo (n+1)).measurableSet
  let K (r : ℝ≥0) := (Kphysical r).piecewise hS 0
  have hK (r : ℝ≥0) (x : Fin (n+1) → ℝ) (hx : x ∈ S) : K r x = Kphysical r x := by
    simp [K,Kernel.piecewise_apply,hx]
  have hh (x : S) (s t : ℝ≥0) (hst : s ≤ t) (htV : t < V)
      (U : Set Ω) (hU : MeasurableSet[ℱ s] U) :
      let Y (r : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (F x i).path r ω
      compactCollisionKilledLaw (P.restrict U) Y l u V t id =
        K (t-s) ∘ₘ compactCollisionKilledLaw (P.restrict U) Y l u V s id := by
    intro Y
    let ξ (i : Fin (n+1)) := scale (x.val i)
    let X (r : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (Z i (ξ i)).path r ω
    have hξ : StrictMono ξ := fun i j hij =>
      hScaleMono (hSub (x.property.2 i)) (hSub (x.property.2 j)) (x.property.1 hij)
    have hX (r : ℝ≥0) : Measurable (X r) :=
      Measurable.of_eval fun i => (((Z i (ξ i)).adapted r).mono (ℱ.le r)).measurable
    have hXC (ω : Ω) : Continuous (fun r => X r ω) :=
      continuous_pi fun i => (Z i (ξ i)).continuous_path ω
    have hX0 (ω : Ω) : StrictMono (X 0 ω) := by
      rw [show X 0 ω = ξ from funext fun i => (Z i (ξ i)).initial ω]
      exact hξ
    have hYX : Y = fun r ω i => g (X r ω i) := by
      funext r ω i
      exact congrFun (congrFun (hPath x i) r) ω
    have hCl (ω : Ω) (i : Fin (n+1)) :
        scalarInteriorExit (fun r ω => X r ω i) (scale l) (scale u) V ω =
          scalarInteriorExit (fun r ω => g (X r ω i)) l u V ω := by
      exact (hClock x i ω).trans (congrArg (fun p => scalarInteriorExit p l u V ω) (hPath x i))
    have hRaw :=
      globalScalarJoint_compactKilled_earlier_event_transition M.lip Z M.bound hPaths hVector hNull
        ξ hξ (scale l) (scale u) hst htV U hU
    have hPhys := compactKilled_earlier_transition_of_scale_transport (n := n+1) P U X hX hXC hX0
      (scale l) (scale u) l u hst htV g f hg hf hgMono hInv hCl (Kraw (t-s)) hRaw
    change compactCollisionKilledLaw (P.restrict U) (fun r ω i => g (X r ω i)) l u V t id =
      Kphysical (t-s) ∘ₘ compactCollisionKilledLaw (P.restrict U) (fun r ω i => g (X r ω i)) l u V s id at hPhys
    rw [← hYX] at hPhys
    have hYm (r : ℝ≥0) : Measurable (Y r) :=
      Measurable.of_eval fun i => (((F x i).adapted r).mono (ℱ.le r)).measurable
    have hYC (ω : Ω) : Continuous (fun r => Y r ω) :=
      continuous_pi fun i => (F x i).continuous_path ω
    have hY0 (ω : Ω) : Y 0 ω = x.val := funext fun i => (F x i).initial ω
    rw [hPhys]
    apply Measure.bind_congr_right
    filter_upwards [compactCollisionKilledLaw_ae_mem_chart (P.restrict U) Y hYm hYC
      (fun ω => hY0 ω ▸ x.property.1) l u (hst.trans_lt htV)] with y hy
    exact (hK (t-s) y hy).symm
  refine ⟨F,D,K,hD,?_,?_,hh⟩
  · intro r z hz
    simp [K,Kernel.piecewise_apply,hz]
  · intro x t ht
    have hStep := hh x 0 t bot_le ht univ MeasurableSet.univ
    let Y (r : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (F x i).path r ω
    have hYC (ω : Ω) : Continuous (fun r => Y r ω) :=
      continuous_pi fun i => (F x i).continuous_path ω
    have hY0 (ω : Ω) : Y 0 ω = x.val := funext fun i => (F x i).initial ω
    simp only [Measure.restrict_univ,tsub_zero] at hStep
    change compactCollisionKilledLaw P Y l u V t id =
      K t ∘ₘ compactCollisionKilledLaw P Y l u V 0 id at hStep
    rw [compactCollisionKilledLaw_zero_of_start P Y hYC l u x hY0 hV,
      Measure.dirac_bind (K t).measurable] at hStep
    exact hStep.symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw
