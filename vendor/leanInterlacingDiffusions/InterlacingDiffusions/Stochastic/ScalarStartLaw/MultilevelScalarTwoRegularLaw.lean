module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelScalarFixedWallScale
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedKernel
public import InterlacingDiffusions.Stochastic.RandomInitialLowerMarkov
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGlueTransport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReflectedScaleAtomlessness

/-! Original-coordinate scalar Markov laws with two finite regular
reflecting endpoints. The restart argument is applied in natural scale. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

include hNull in
set_option maxHeartbeats 1800000 in
/-- The actual physical time law is Borel and restarts from each
supplied original fixed-wall equation with arbitrary initial state. -/
theorem reflectedTimeLaw_measurable_and_supplied_restart_of_regular (t : ℝ≥0) :
    Measurable (F.reflectedTimeLaw hlu t) ∧
      ∀ s : ℝ≥0,
        ∀ S : FixedWallPrefixEquation P B hB ℱ hBa hind (fun x => Real.sqrt (2*a x)) b l u (s+t),
        ∀ A : Set Ω, MeasurableSet[ℱ s] A →
          Measure.map (projIcc l u hlu.le ∘ S.path (s+t)) (P.restrict A) =
          (Measure.map (projIcc l u hlu.le ∘ S.path s) (P.restrict A)).bind
            (F.reflectedTimeLaw hlu t) := by
  let c : ℝ := (l+u)/2
  let A : ℝ := l-1
  let C : ℝ := u+1
  have hAl : A < l := by dsimp [A]; linarith
  have huC : u < C := by dsimp [C]; linarith
  obtain ⟨M⟩ := exists_regular_scale_model E.regular A C c (hAl.trans (hlu.trans huC))
    (subset_univ _) (mem_univ _)
  let p := scalarScalePrimitive E.diffusion E.drift c 1
  have h1 : (0 : ℝ) < 1 := by norm_num
  have hp : Continuous p := (contDiffOn_univ.mp (E.regular.scalePrimitive_contDiffOn (mem_univ c) 1)).continuous
  have hMono : StrictMono p := fun x y h =>
    E.regular.scalePrimitive_strictMonoOn (mem_univ c) h1 (mem_univ x) (mem_univ y) h
  have hpSep : p l < p u := hMono hlu
  let pI (x : Icc l u) : Icc (p l) (p u) :=
    ⟨p x.val,⟨hMono.monotone x.property.1,hMono.monotone x.property.2⟩⟩
  have hpI : Measurable pI := (hp.measurable.comp measurable_subtype_coe).subtype_mk
  have hInv (x : Icc l u) : M.inverse (p x.val) = x.val :=
    M.inverse_scale_on_compact E.regular (mem_univ _) (subset_univ _)
      ⟨hAl.le.trans x.property.1,x.property.2.trans huC.le⟩
  let b₀ : ℝ → ℝ := fun _ => 0
  let Z (x : Icc (p l) (p u)) : FixedWallPicardPrefix P B hB ℱ hBa hind
      M.noise b₀ M.lip.continuous (p l) (p u) t (fun _ => x.val) :=
    (exists_fixedWallPicardPrefix (hB := hB) (hBa := hBa) (hind := hind)
      (fun N _ => hNull N) M.noise b₀ M.L 0 M.D 0 M.lip (LipschitzWith.const 0) M.bound
      (fun _ => by simp [b₀]) (p l) (p u) hpSep t (fun _ => x.val)
      stronglyMeasurable_const (fun _ => x.property)).some
  let read (f : ℝ≥0 → ℝ) := projIcc l u hlu.le (M.inverse (f t))
  have hRead : Measurable read :=
    continuous_projIcc.measurable.comp (M.smooth.continuous.measurable.comp (measurable_pi_apply t))
  let k (x : Icc (p l) (p u)) := Measure.map (fun ω r => (Z x).solution.path (min r t) ω) P
  have hk : Measurable k := measurable_fixedWallPicardPrefix_pathLaw hpSep.le M.lip.lipschitzOnWith
    (LipschitzWith.const (0 : ℝ)).lipschitzOnWith (fun z _ => M.bound z) Z
  let K (x : Icc (p l) (p u)) := (k x).map read
  have hK : Measurable K := (Measure.measurable_map read hRead).comp hk
  have hScale {T : ℝ≥0}
      (S : FixedWallPrefixEquation P B hB ℱ hBa hind (fun x => Real.sqrt (2*a x)) b l u T) :
      ∃ Q : FixedWallPrefixEquation P B hB ℱ hBa hind M.noise b₀ (p l) (p u) T,
        Q.path = fun r ω => p (S.path r ω) := by
    have hDom : ∀ᵐ ω ∂P, ∀ r ≤ T, S.path r ω ∈ Icc l u := by
      filter_upwards [S.lower_bound,S.upper_bound] with ω hl hu r hr
      exact ⟨hl r hr,hu r hr⟩
    let S' := S.congrCoefficients (fun x => Real.sqrt (2*E.diffusion x)) E.drift
      (hDom.mono fun _ h r hr => by rw [E.diffusion_eq (h r hr)])
      (hDom.mono fun _ h r hr => (E.drift_eq (h r hr)).symm)
    exact exists_fixedWall_scalePrefix E.regular M (fun N _ => hNull N) hAl hlu huC S'
  have hLaws (x : Icc l u) : K (pI x) = F.reflectedTimeLaw hlu t x := by
    obtain ⟨S,hS,_,_,_,_⟩ := F.exists_sourceReflectedPrefix hlu (fun N _ => hNull N) x t
    obtain ⟨Q,hQ⟩ := hScale S
    have h0 (ω : Ω) : (F.reflected x).path 0 ω = x.val :=
      (F.reflected x).path_initial E.regular (mem_univ _) (subset_univ _)
        ⟨hAl.le.trans x.property.1,x.property.2.trans huC.le⟩ ω
    have hQ0 : Q.path 0 =ᵐ[P] (Z (pI x)).solution.path 0 :=
      Eventually.of_forall fun ω => by
        rw [hQ,(Z (pI x)).initial ω,hS]
        exact congrArg p (h0 ω)
    have hQdom : ∀ᵐ ω ∂P, ∀ r ≤ t, Q.path r ω ∈ Icc (p l) (p u) := by
      filter_upwards [Q.lower_bound,Q.upper_bound] with ω hl hu r hr
      exact ⟨hl r hr,hu r hr⟩
    have hZdom : ∀ᵐ ω ∂P, ∀ r ≤ t, (Z (pI x)).solution.path r ω ∈ Icc (p l) (p u) :=
      Eventually.of_forall fun ω r _ => (Z (pI x)).path_mem ω r
    have hm := fixedWall_noise_linearModulus hpSep.le M.L M.lip.lipschitzOnWith
    have he := Q.finite_prefix_pathwise_unique_of_modulus (Z (pI x)).solution scalarLinearYWModulus
      (M.L^2*(p u-p l).toNNReal) (fun z hz w hw _ => hm z hz w hw) hQdom hZdom
      0 (LipschitzWith.const (0 : ℝ)).lipschitzOnWith hQ0
    change (k (pI x)).map read = Measure.map (F.reflectedObservation hlu t x) P
    rw [Measure.map_map hRead (Measurable.of_eval fun r =>
      ((((Z (pI x)).solution.adapted (min r t)).mono (ℱ.le _))).measurable)]
    apply Measure.map_congr
    filter_upwards [he,S.lower_bound,S.upper_bound] with ω he hl hu
    have hmem : S.path t ω ∈ Icc l u := ⟨hl t le_rfl,hu t le_rfl⟩
    change projIcc l u hlu.le (M.inverse ((Z (pI x)).solution.path (min t t) ω)) =
      projIcc l u hlu.le ((F.reflected x).path t ω)
    rw [min_self,← he t le_rfl,hQ]
    rw [show M.inverse (p (S.path t ω)) = S.path t ω from hInv ⟨S.path t ω,hmem⟩,hS]
  refine ⟨?_,?_⟩
  · rw [show F.reflectedTimeLaw hlu t = K ∘ pI from funext fun x => (hLaws x).symm]
    exact hK.comp hpI
  intro s S D hD
  obtain ⟨Q,hQ⟩ := hScale S
  let r := fun _ : Ω => s
  have hr := isStoppingTime_const ℱ s
  have hDr : MeasurableSet[hr.measurableSpace] D :=
    (IsStoppingTime.measurableSpace_const ℱ s).symm ▸ hD
  have hRest := fixedWallPrefix_stoppedFuture_pathLaw_eq_bind hNull M.L 0 M.D 0 M.lip
    (LipschitzWith.const 0) M.bound (fun _ => by simp) hpSep Q Z (r := r) hr
    (Eventually.of_forall fun _ => le_rfl) hDr
  have hObs (r : ℝ≥0) : Measurable (fun ω => projIcc l u hlu.le (S.path r ω)) :=
    continuous_projIcc.measurable.comp (((S.adapted r).mono (ℱ.le r)).measurable)
  have hFuture : Measurable (fun ω j => Q.path (s+min j t) ω) := Measurable.of_eval fun j =>
    (((Q.adapted (s+min j t)).mono (ℱ.le _)).measurable)
  have hPush := congrArg (Measure.map read) hRest
  rw [Measure.map_map hRead hFuture,Measure.map_bind hk.aemeasurable hRead.aemeasurable] at hPush
  have hPath (r : ℝ≥0) (hr : r ≤ s+t) : ∀ᵐ ω ∂P, S.path r ω ∈ Icc l u := by
    filter_upwards [S.lower_bound,S.upper_bound] with ω hl hu
    exact ⟨hl r hr,hu r hr⟩
  have hX : (read ∘ fun ω j => Q.path (s+min j t) ω) =ᵐ[P.restrict D]
      projIcc l u hlu.le ∘ S.path (s+t) := by
    apply ae_restrict_of_ae
    filter_upwards [hPath (s+t) le_rfl] with ω hω
    change projIcc l u hlu.le (M.inverse (Q.path (s+min t t) ω)) =
      projIcc l u hlu.le (S.path (s+t) ω)
    rw [min_self,hQ,show M.inverse (p (S.path (s+t) ω)) = S.path (s+t) ω from
      hInv ⟨S.path (s+t) ω,hω⟩]
  have hStart : (fun ω => projIcc (p l) (p u) hpSep.le (Q.path s ω)) =ᵐ[P.restrict D]
      pI ∘ (projIcc l u hlu.le ∘ S.path s) := by
    apply ae_restrict_of_ae
    filter_upwards [hPath s le_self_add] with ω hω
    change projIcc (p l) (p u) hpSep.le (Q.path s ω) = pI (projIcc l u hlu.le (S.path s ω))
    rw [hQ,projIcc_of_mem hlu.le hω,
      projIcc_of_mem hpSep.le (pI ⟨S.path s ω,hω⟩).property]
  rw [Measure.map_congr hX,Measure.map_congr hStart] at hPush
  change _ = (Measure.map (pI ∘ (fun ω => projIcc l u hlu.le (S.path s ω)))
    (P.restrict D)).bind K at hPush
  rw [← Measure.map_map hpI (hObs s),Measure.bind_map hpI.aemeasurable hK.aemeasurable] at hPush
  simpa only [hLaws,Function.comp_def] using hPush

include hNull in
/-- All elapsed kernels on the physical closed interval. -/
def reflectedTimeKernel_of_regular (t : ℝ≥0) : Kernel (Icc l u) (Icc l u) :=
  ⟨F.reflectedTimeLaw hlu t,(F.reflectedTimeLaw_measurable_and_supplied_restart_of_regular hlu hNull t).1⟩

include hNull in
theorem reflectedTimeKernel_of_regular_add (s t : ℝ≥0) :
    F.reflectedTimeKernel_of_regular hlu hNull (s+t) =
      F.reflectedTimeKernel_of_regular hlu hNull t ∘ₖ F.reflectedTimeKernel_of_regular hlu hNull s := by
  ext1 x
  obtain ⟨S,hS,_,_,_,_⟩ := F.exists_sourceReflectedPrefix hlu (fun N _ => hNull N) x (s+t)
  have h := (F.reflectedTimeLaw_measurable_and_supplied_restart_of_regular hlu hNull t).2 s S univ MeasurableSet.univ
  rw [Kernel.comp_apply]
  change F.reflectedTimeLaw hlu (s+t) x =
    (F.reflectedTimeLaw hlu s x).bind (F.reflectedTimeLaw hlu t)
  rw [Measure.restrict_univ,hS] at h
  exact h

include hNull in
/-- The reflected scalar law is a Markov transition family in physical
coordinates, including starts on either regular reflecting wall. -/
def originalTwoRegularScalarTransitions : MarkovTransitionFamily (Icc l u) where
  kernel s t := F.reflectedTimeKernel_of_regular hlu hNull (t-s)
  markov s t := ⟨fun x => by
    change IsProbabilityMeasure (P.map (F.reflectedObservation hlu (t-s) x))
    exact (Measure.isProbabilityMeasure_map_iff (F.reflectedObservation_measurable hlu _ x).aemeasurable).mpr inferInstance⟩
  identity s := by
    rw [tsub_self]
    ext1 x
    rw [Kernel.id_apply]
    exact F.reflectedTimeLaw_zero hlu x
  composition s t r hst htr := by
    rw [← F.reflectedTimeKernel_of_regular_add hlu hNull,add_comm,tsub_add_tsub_cancel htr hst]

include hNull in
/-- Read a supplied scalar equation with two regular reflecting endpoints
in the actual natural Markov law of the scalar diffusion. -/
theorem supplied_naturalMarkov_of_twoRegular
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (hEq : ∀ T : ℝ≥0, ∃ S : FixedWallPrefixEquation P B hB ℱ hBa hind
      (fun x => Real.sqrt (2*a x)) b l u T, ∀ᵐ ω ∂P, ∀ t ≤ T, S.path t ω = X t ω) :
    let Y (t : ℝ≥0) := projIcc l u hlu.le ∘ X t
    ∃ hY : ∀ t, StronglyMeasurable (Y t),
      (∀ᵐ ω ∂P, ∀ t, (Y t ω).val = X t ω) ∧
        HasNaturalMarkovProperty P Y hY (F.originalTwoRegularScalarTransitions hlu hNull) := by
  let Y (t : ℝ≥0) := projIcc l u hlu.le ∘ X t
  have hYm (t : ℝ≥0) : Measurable[ℱ t] (Y t) :=
    continuous_projIcc.measurable.comp (hX t).measurable
  have hY (t : ℝ≥0) : StronglyMeasurable (Y t) :=
    ((hYm t).mono (ℱ.le _) le_rfl).stronglyMeasurable
  have hBound (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ Icc l u := by
    obtain ⟨S,hS⟩ := hEq T
    filter_upwards [hS,S.lower_bound,S.upper_bound] with ω hs hl hu t ht
    exact hs t ht ▸ ⟨hl t ht,hu t ht⟩
  refine ⟨hY,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr (fun n : ℕ => hBound n)] with ω hω t
    obtain ⟨n,hn⟩ := exists_nat_ge t
    change (projIcc l u hlu.le (X t ω)).val = _
    rw [projIcc_of_mem hlu.le (hω n t hn)]
  apply hasNaturalMarkovProperty_of_earlier_event P ℱ Y hY hYm
  intro s t hst A hA
  let d := t-s
  have hst' : s+d = t := add_tsub_cancel_of_le hst
  obtain ⟨S,hS⟩ := hEq (s+d)
  have hRestart := (F.reflectedTimeLaw_measurable_and_supplied_restart_of_regular hlu hNull d).2 s S A hA
  have hObs (r : ℝ≥0) (hr : r ≤ s+d) : projIcc l u hlu.le ∘ S.path r =ᵐ[P.restrict A] Y r :=
    ae_restrict_of_ae (hS.mono fun _ he => congrArg (projIcc l u hlu.le) (he r hr))
  rw [Measure.map_congr (hObs _ le_rfl),Measure.map_congr (hObs _ le_self_add),hst'] at hRestart
  exact hRestart

omit hlu in
/-- At positive times each actual closed two-wall transition places
zero mass on either endpoint. -/
theorem reflectedPhysicalTimeLaw_singleton_zero (t : ℝ≥0) (ht : 0 < t)
    (x : Icc l u) (y : ℝ) (hlu : l < u) : (P.map ((F.reflected x).path t)) {y} = 0 := by
  have hAl : l-1 < l := by linarith
  have huC : u < u+1 := by linarith
  exact (F.reflected x).fixedTime_singleton_zero E.regular (mem_univ _) hAl hlu huC
    (subset_univ _) ht y

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
